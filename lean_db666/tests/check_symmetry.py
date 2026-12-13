#!/usr/bin/env python3
"""Check the final 28 clauses of the archived Θ(2,6,10) rot1 base.

python3 -B tests/check_symmetry.py tests/theta2610 [--lean .lake/d2/full.cnf]

The optional file must match the complete DIMACS, including the header.
The exhaustive check concerns the Boolean projection onto 20 sign bits.
It makes no assumption that a particular sign assignment is drawable.
"""

import argparse
from itertools import product
from pathlib import Path

from check_k13 import EDGES, IDS, PATHS, compare, literal
from check_k_d2_trace import load_encoder
from check_r3 import STOP as START


STOP = (103140, 484781)  # next variable ID and zero-based clause offset
DEPTH = 10
AUX = range(START[0], STOP[0])
SIGNS = {key: v for key, v in IDS.items() if len(key) == 2}


def action():
    """Derive the nonidentity stabilizer of the two opposite pole rotations."""
    tau = {v: w for path in PATHS for v, w in zip(path, reversed(path))}
    vertices = tuple(tau[v] for v in range(17))
    # Swapping poles reverses each path and every oriented edge on it.
    edges = tuple(EDGES.index((tau[v], tau[u])) for u, v in EDGES)
    if any(tau[tau[v]] != v for v in tau) or any(edges[f] != e for e, f in enumerate(edges)):
        raise ValueError("Reversing the three paths is not involutive")
    first = tuple(EDGES.index(path[:2]) for path in PATHS)
    last = tuple(EDGES.index(path[-2:]) for path in PATHS)
    poles = {0: first, 1: (last[0], last[2], last[1])}
    for swap, reflect in product((False, True), repeat=2):
        preserves = True
        for v, cycle in poles.items():
            image = tuple(edges[e] if swap else e for e in cycle)
            if reflect:
                image = image[::-1]
            target = poles[tau[v] if swap else v]
            preserves &= any(image[k:] + image[:k] == target for k in range(3))
        if preserves != (swap == reflect):
            raise ValueError(f"Unexpected stabilizer for swap={swap}, reflect={reflect}")

    # The two changes of edge direction cancel. Reflection contributes −1,
    # then literal accounts for antisymmetry when the image pair is reversed.
    moved = {v: -literal(edges[e], edges[f]) for (e, f), v in SIGNS.items()}
    for x, y in moved.items():
        if y == -x or moved[abs(y)] != (x if y > 0 else -x):
            raise ValueError(f"Self-negation or failure of signed involution at {x}")
    counts = (sum(x == y for x, y in moved.items()), sum(y < 0 for y in moved.values()))
    if len(moved) != 132 or counts != (6, 86):
        raise ValueError(f"Unexpected fixed and negative sign counts: {counts}")
    return vertices, edges, poles, moved


def reconstruct(moved):
    pairs = [(x, moved[x]) for x in sorted(moved) if moved[x] != x][:DEPTH]
    if [x for x, _ in pairs] != list(range(1, DEPTH + 1)) or any(y >= 0 for _, y in pairs):
        raise ValueError(f"Unexpected literal polarities: {pairs}")
    if len({abs(lit) for p in pairs for lit in p}) != 2 * DEPTH:
        raise ValueError("The two word supports must be disjoint")
    rows = []
    guard = ()
    for i, (x, y) in enumerate(pairs):
        rows.append((*guard, -x, y))
        if i + 1 < len(pairs):
            z = START[0] + i
            rows.extend([(*guard, -x, -y, z), (*guard, x, y, z)])
            guard = (-z,)
    if (START[0] + DEPTH - 1, START[1] + len(rows)) != STOP:
        raise ValueError("Wrong symmetry cursor")
    return pairs, rows


def check_local(rows, pairs):
    """The equality gate is forced only under the active guard and a tie."""
    for i, (x, y) in enumerate(pairs):
        for a, b, prev, nxt in product((False, True), repeat=4):
            env = {x: a, -y: not b}
            if i:
                env[AUX[i - 1]] = prev
            if i < len(AUX):
                env[AUX[i]] = nxt
            active = not i or prev
            ok = not active or (a <= b and (a != b or nxt or i == len(AUX)))
            sat = all(any(env[abs(lit)] == (lit > 0) for lit in row)
                      for row in rows[3*i:3*i+3])
            if sat != ok:
                raise ValueError(f"Incorrect guard or equality relation at position {i}")


def variable(bit, size):
    """Packed truth column. Bit n is the given binary digit of n."""
    run = 1 << bit
    column = ((1 << run) - 1) << run
    while 2 * run < size:
        run *= 2
        column |= column << run
    return column


def check_projection(rows, pairs):
    # Assignment index = X * N + Y_raw. Both words use the first position
    # as the most significant bit. The compared word Y is complement(Y_raw).
    n = 1 << DEPTH
    size = n * n
    full = (1 << size) - 1
    prim = {abs(v): variable(2*DEPTH - 1 - i, size)
            for i, v in enumerate([x for x, _ in pairs] + [y for _, y in pairs])}
    choices = 1 << len(AUX)
    aux = {v: variable(i, choices) for i, v in enumerate(AUX)}
    # Separate each disjunction into an auxiliary mask and a primary mask.
    # For each of the 512 auxiliary assignments evaluate all 2^20 inputs
    # in parallel. No functionality of the nine witnesses is assumed.
    blocks = []
    for row in rows:
        p, q = 0, 0
        for lit in row:
            v = abs(lit)
            if v in aux:
                q |= aux[v] if lit > 0 else ~aux[v]
            else:
                p |= prim[v] if lit > 0 else full ^ prim[v]
        blocks.append((p, q))
    found = multiple = 0
    for j in range(choices):
        sat = full
        for p, q in blocks:
            if not (q >> j) & 1:
                sat &= p
        multiple |= found & sat
        found |= sat

    # X <= N-1-Y_raw iff each row X accepts precisely Y_raw = 0,...,N-1-X.
    lex = int.from_bytes(b"".join(((1 << (n-x)) - 1).to_bytes(n // 8, "little")
                                  for x in range(n)), "little")
    if found != lex:
        k = (found ^ lex).bit_length() - 1
        raise ValueError(f"Projection differs from lex order at X={k//n}, Y={n-1-k%n}")
    if not multiple:
        raise ValueError("The one-way gates should allow nonunique witnesses")
    return found.bit_count(), multiple.bit_count()


def mutations(rows, pairs):
    # Every single polarity reversal must be detected without relying on bytes.
    flips = 0
    for i, clause in enumerate(rows):
        for j, lit in enumerate(clause):
            bad = rows.copy()
            bad[i] = (*clause[:j], -lit, *clause[j+1:])
            try:
                check_local(bad, pairs)
            except ValueError:
                flips += 1
            else:
                raise ValueError(f"Undetected literal reversal at ({i}, {j})")
    # A reordered disjunction is semantically equivalent but fails exact replay.
    for bad in [rows[:-1], [rows[0][::-1], *rows[1:]], [rows[0], rows[2], rows[1], *rows[3:]],
                [*rows[:-1], (-(START[0]-1), *rows[-1][1:])]]:
        try:
            compare(bad, rows, "mutated symmetry suffix")
        except ValueError:
            continue
        raise ValueError("Accepted an invalid symmetry layout")
    for bad in [rows[:-1], rows[:1] + rows[2:], [(-1, -pairs[0][1]), *rows[1:]]]:
        try:
            check_projection(bad, pairs)
        except ValueError:
            continue
        raise ValueError("Accepted a corrupted existential projection")
    print(f"Rejected {flips} polarity changes, 4 layout mutations and 3 projection mutations.")


def run(root):
    vertices, edges, poles, moved = action()
    pairs, rows = reconstruct(moved)
    ns, dimacs, archived = load_encoder(root)
    graph = ns["make_theta"](2, 6, 10, "rot1")
    compare(graph.edges, EDGES, "oriented edges")
    if any(tuple(graph.rotations[v]) != rot for v, rot in poles.items()):
        raise ValueError("Unexpected pole rotations")
    enc = ns["K13R3Encoder"](graph)
    enc.encode_full_modular(include_T=False, include_K=True, include_disk2=True,
                            include_d2_chord_leg=False, include_k13=True,
                            include_k13_chord_leg=True, include_r3_sink=True)
    if (enc.cnf.num_vars + 1, len(enc.cnf.clauses)) != START or enc.sgn_var != SIGNS:
        raise ValueError("Wrong R-III cursor or sign variable allocation")
    group = ns["build_theta_distinct_sym_group"](graph, 2, 6, 10)
    sym = ns["analyze_and_build_sgn_symbreak"](graph, enc, group, lex_depth=DEPTH)
    if (sym["group_order"], sym["stab_order"], sym["sym_aux_vars"]) != (4, 2, len(AUX)):
        raise ValueError("Wrong group, stabilizer or auxiliary count")
    chosen = [g for g in group if g.name in sym["stab_names"] and g.eps == -1]
    if len(chosen) != 1 or (chosen[0].v_perm, chosen[0].e_perm, chosen[0].e_flip) != (
            vertices, edges, (-1,) * len(edges)):
        raise ValueError("Unexpected reflected stabilizer element")
    for x, y in moved.items():
        if ns["act_on_lit"](enc, chosen[0], x) != y or ns["act_on_lit"](enc, chosen[0], -x) != -y:
            raise ValueError(f"Encoder disagrees on image of sign {x}")
    actual = sym["sym_clauses"]
    compare(actual, rows, "symmetry suffix")
    if (enc.cnf.num_vars + 1, len(enc.cnf.clauses) + len(actual)) != STOP:
        raise ValueError("Wrong cursor after symmetry")
    rebuilt = (f"p cnf {STOP[0]-1} {STOP[1]}\n".encode("ascii")
               + dimacs(enc.cnf.clauses) + dimacs(rows))
    if rebuilt != archived:
        raise ValueError("Reconstructed DIMACS differs from the authenticated archive")
    print("Verified all 132 signs, the 28 symmetry clauses and IDs 103131-103139.")
    print(f"Lexicographic pairs: {pairs}")
    check_local(actual, pairs)
    count, multiple = check_projection(actual, pairs)
    print(f"Exhausted 2^29 assignments. {count} sign inputs admit witnesses, {multiple} admit several.")
    mutations(actual, pairs)
    return rebuilt


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("bridge", type=Path)
    parser.add_argument("--lean", type=Path, help="Compare the full base DIMACS, including the header")
    args = parser.parse_args()
    expected = run(args.bridge)
    if args.lean is not None:
        other = args.lean.read_bytes()
        if other != expected:
            compare(other.splitlines(keepends=True), expected.splitlines(keepends=True),
                    "supplied DIMACS including header")
        print("Matched all 484781 clauses and header of the supplied DIMACS byte for byte.")


if __name__ == "__main__":
    main()

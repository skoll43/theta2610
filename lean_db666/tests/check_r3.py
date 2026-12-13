#!/usr/bin/env python3
"""Check the Θ(2,6,10) rot1 R-III clauses and synthetic order flips.

python3 -B tests/check_r3.py tests/theta2610 [--cnf /tmp/r3.cnf]
                               [--lean .lake/d2/r3.cnf]

Both optional files contain the full DIMACS prefix through R-III, with
its own header. The synthetic orders need not come from drawings.
"""

import argparse
import ast
from collections import Counter
from itertools import combinations, product
from pathlib import Path
from random import Random
import warnings

from check_k13 import EDGES, IDS, STOP as START, compare, independent, literal
from check_k_d2_trace import load_encoder


STOP = (103131, 484753)  # next ID and zero-based clause offset
CROSS = [[f for f in range(18) if independent(s, f)] for s in range(18)]
TRIPLES = [t for t in combinations(range(18), 3) if len({v for e in t for v in EDGES[e]}) == 6]
GOALS = [literal(*t) for t in TRIPLES]


def sides(triple):
    for s in triple:
        a, b = (e for e in triple if e != s)
        yield s, a, b


def holds(row, values):
    return any(values[abs(x)] == (x > 0) for x in row)


def check_gate(clauses, x, y, z):
    # One direction only. When x != y, either choice of z is legal.
    for p, q, b in product((False, True), repeat=3):
        values = {abs(x): p == (x > 0), abs(y): q == (y > 0), z: b}
        if all(holds(row, values) for row in clauses) != (not b or p != q):
            raise ValueError(f"Blocker {z} violates its one-way truth table")


def reconstruct():
    """Derive triples, order signs and fresh IDs solely from the three paths."""
    rows, calls, gates, sinks = [], [], [], []
    counts = Counter()
    for triple in TRIPLES:
        start = START[0] + len(gates)
        for s, a, b in sides(triple):
            for f in CROSS[s]:
                if f == a or f == b:
                    continue
                calls.extend(((s, a, f), (s, b, f)))
                x, y = literal(s, a, f), literal(s, b, f)
                z = START[0] + len(gates)
                gates.append((x, y, z))
                rows.extend([(-z, -x, -y), (-z, x, y)])
        end = START[0] + len(gates)
        counts[end - start] += 1
        calls.append(triple)
        sinks.append(len(rows))
        rows.append((*range(start, end), literal(*triple)))
    if counts != {37: 84, 38: 296, 39: 128} or len(set(GOALS)) != 508:
        raise ValueError(f"Unexpected triple distribution: {counts}")
    if (START[0] + len(gates), START[1] + len(rows)) != STOP:
        raise ValueError("Unexpected R-III cursor")
    return rows, calls, gates, sinks


def check_block(actual, expected, gates, sinks):
    compare(actual, expected, "R-III clauses")
    used = {abs(x) for row in actual for x in row}
    if used != set(range(133, 1939)) | set(range(START[0], STOP[0])):
        raise ValueError("Gap or foreign variable in R-III")
    start = 0
    for triple, sink in zip(TRIPLES, sinks, strict=True):
        blockers = actual[sink][:-1]
        if len(blockers)*2 != sink - start:
            raise ValueError(f"Inconsistent blocker count for {triple}")
        for z, i in zip(blockers, range(start, sink, 2), strict=True):
            check_gate(actual[i:i+2], *gates[z - START[0]])
        start = sink + 1


def load_checks(root, ns):
    """Only three reviewed helpers from files authenticated by load_encoder."""
    for name, wanted in (("tk_hybrid_probe.py", {"apply_r3_flip", "extract_pattern"}),
                         ("tk_r3_cubes_probe.py", {"verify_r3_sink_directly"})):
        source = root / "encoder" / name
        with warnings.catch_warnings():
            # Backslash-space occurs in two mathematical docstrings in the archive.
            warnings.filterwarnings("ignore", "invalid escape sequence", SyntaxWarning)
            parsed = ast.parse(source.read_bytes(), filename=str(source))
        funcs = [node for node in parsed.body
                 if isinstance(node, ast.FunctionDef) and node.name in wanted]
        if {node.name for node in funcs} != wanted:
            raise ValueError(f"Missing R-III helper in {name}")
        exec(compile(ast.Module(body=funcs, type_ignores=[]), str(source), "exec"), ns)


def pattern(orders, signs):
    rank = [{f: i for i, f in enumerate(row)} for row in orders]
    bits = signs.copy()
    for s, xs in enumerate(CROSS):
        for a, b in combinations(xs, 2):
            bits[literal(s, a, b)] = rank[s][a] < rank[s][b]
    return rank, bits


def check_orders(ns, graph, enc, rows, gates, sinks):
    rng = Random(2610)
    signs = {v: bool(rng.getrandbits(1)) for k, v in IDS.items() if len(k) == 2}
    orders = [row.copy() for row in CROSS]

    def potential(bits):
        # Count every descending target, regardless of whether it is now flippable.
        return sum(not bits[g] for g in GOALS)

    def check_sink():
        rank, bits = pattern(orders, signs)
        # Setting all permitted blockers is the most favorable extension for the sinks.
        for x, y, z in gates:
            bits[z] = (bits[abs(x)] == (x > 0)) != (bits[abs(y)] == (y > 0))
        for t, i in zip(TRIPLES, sinks):
            free = all(abs(rank[s][a] - rank[s][b]) == 1 for s, a, b in sides(t))
            a, b, c = t
            if holds(rows[i], bits) != (not free or rank[a][b] < rank[a][c]):
                raise ValueError(f"Wrong sink for triple {t}")
        direct, _ = ns["verify_r3_sink_directly"](graph, enc, bits)
        if all(holds(row, bits) for row in rows) != direct:
            raise ValueError("R-III extension differs from the direct rank test")
        return direct

    if not check_sink():
        raise ValueError("Ascending orders must satisfy every sink")
    for t in TRIPLES:
        # Plant a free triple at varying positions, descending on its first edge.
        swaps = []
        for s, a, b in sides(t):
            rest = [x for x in CROSS[s] if x != a and x != b]
            rng.shuffle(rest)
            i = rng.randrange(len(rest) + 1)
            pair = [b, a] if s == t[0] or rng.getrandbits(1) else [a, b]
            orders[s] = rest[:i] + pair + rest[i:]
            swaps.append((s, i))
        _, before = pattern(orders, signs)
        if t == TRIPLES[0] and check_sink():
            raise ValueError("Accepted a descending free triple")
        via_source = ns["apply_r3_flip"](graph, enc, before, *t)
        for s, i in swaps:
            orders[s][i], orders[s][i+1] = orders[s][i+1], orders[s][i]
        _, after = pattern(orders, signs)
        changed = {v for v in before if before[v] != after[v]}
        if changed != {literal(*side) for side in sides(t)} or after != via_source:
            raise ValueError(f"Flip changed unexpected primary variables for {t}")
        if potential(after) + 1 != potential(before):
            raise ValueError(f"Incorrect adjacent flip or potential for {t}")
        if ns["apply_r3_flip"](graph, enc, after, *t) != before:
            raise ValueError(f"Non-involutive flip for {t}")
    # Compare rank tests, extended CNF and direct verifier on unrestricted orders.
    outcomes = Counter()
    for _ in range(12):
        for row in orders:
            rng.shuffle(row)
        outcomes[check_sink()] += 1
    print(f"Checked {len(TRIPLES)} synthetic adjacent flips, involution, signs and unit potential drop.")
    print(f"Random order systems: {outcomes[True]} sinks, {outcomes[False]} failures (no realizability claim).")

    # Six edge-disjoint triples can be made simultaneously free. Keep choosing
    # a violated sink by ranks until no further descending step is available.
    used = set()
    for t in TRIPLES:
        if used.isdisjoint(t):
            used.update(t)
            for s, a, b in sides(t):
                orders[s] = [b, a] + [x for x in CROSS[s] if x != a and x != b]
    rank, bits = pattern(orders, signs)
    start = potential(bits)
    steps = 0
    while True:
        bad = next((t for t in TRIPLES if not bits[literal(*t)] and
                    all(abs(rank[s][a] - rank[s][b]) == 1 for s, a, b in sides(t))), None)
        if bad is None:
            break
        for s, a, b in sides(bad):
            i, j = rank[s][a], rank[s][b]
            orders[s][i], orders[s][j] = orders[s][j], orders[s][i]
        rank, bits = pattern(orders, signs)
        steps += 1
        if potential(bits) != start - steps:
            raise ValueError("Descent did not strictly reduce the potential by one")
    if steps < 6 or not check_sink():
        raise ValueError("Failed to reach a verified sink after the planted violations")
    print(f"Synthetic descent reached a sink in {steps} steps, potential {start} -> {potential(bits)}.")


def mutations(rows, gates, sinks):
    first = sinks[0]
    x, y, z = gates[0]
    checks = [
        (0, (-z, x, -y)), (1, (-z, x, -y)), (0, (z, -x, -y)),
        (0, (-z, -y, -x)), (0, (-z+1, -x, -y)),
        (first, (*rows[first][:-1], -rows[first][-1])), (first, rows[first][1:]),
        (first, (*rows[first][:-1], GOALS[1])), (first, (z+1, z, *rows[first][2:])),
        (sinks[-1], (*rows[-1][:-1], -rows[-1][-1])),
    ]
    for i, changed in checks:
        altered = rows.copy()
        altered[i] = changed
        try:
            check_block(altered, rows, gates, sinks)
        except ValueError:
            continue
        raise ValueError(f"Accepted R-III mutation at {i}")
    # Test the semantic check independently of the byte comparison, including
    # the erroneous strengthening of the implication to a full equivalence.
    pair = rows[:2]
    semantic = [pair[:1], pair[1:], [(-z, x, -y), pair[1]], pair + [(z, -x, y)]]
    for changed in semantic:
        try:
            check_gate(changed, x, y, z)
        except ValueError:
            continue
        raise ValueError("Accepted a mutated blocker truth table")
    print(f"Rejected {len(checks)} layout and {len(semantic)} truth-table mutations.")


def run(root):
    ns, dimacs, supplied = load_encoder(root)
    graph = ns["make_theta"](2, 6, 10, "rot1")
    compare(graph.edges, EDGES, "oriented edges")
    compare(ns["get_indep_triples"](graph), TRIPLES, "independent triples")
    expected, calls, gates, sinks = reconstruct()
    enc = ns["K13R3Encoder"](graph)
    original = enc._encode_r3_sink

    def trace():
        if (enc.cnf.num_vars + 1, len(enc.cnf.clauses)) != START:
            raise ValueError("Wrong cursor after K13")
        order = enc.ord_lit
        actual = []

        def ask(s, a, b):
            result = order(s, a, b)
            if result != literal(s, a, b):
                raise ValueError(f"Wrong order literal for {(s,a,b)}")
            actual.append((s, a, b))
            return result

        enc.ord_lit = ask
        try:
            original()
        finally:
            enc.ord_lit = order
        compare(actual, calls, "R-III order calls")

    enc._encode_r3_sink = trace
    enc.encode_full_modular(include_T=False, include_K=True, include_disk2=True,
                            include_d2_chord_leg=False, include_k13=True,
                            include_k13_chord_leg=True, include_r3_sink=True)
    prefix = enc.cnf.clauses
    if (enc.stats["R3_aux_vars"], enc.stats["R3_clauses"]) != (len(gates), len(expected)):
        raise ValueError("Encoder reports inconsistent R-III coverage")
    if (enc.cnf.num_vars + 1, len(prefix)) != STOP:
        raise ValueError("Wrong cursor after R-III")
    rows = prefix[START[1]:]
    check_block(rows, expected, gates, sinks)
    print(f"Matched {len(rows)} clauses, {len(calls)} order calls and {len(gates)} fresh IDs.")
    print("508 triples by number of possible blockers: 37: 84, 38: 296, 39: 128.")
    group = ns["build_theta_distinct_sym_group"](graph, 2, 6, 10)
    sym = ns["analyze_and_build_sgn_symbreak"](graph, enc, group, lex_depth=10)["sym_clauses"]
    if len(sym) != 28 or enc.cnf.num_vars != 103139:
        raise ValueError("Unexpected symmetry suffix")
    body = dimacs(prefix)
    if b"p cnf 103139 484781\n" + body + dimacs(sym) != supplied:
        raise ValueError("Regenerated DIMACS differs from the authenticated archive")
    load_checks(root, ns)
    check_orders(ns, graph, enc, rows, gates, sinks)
    mutations(rows, gates, sinks)
    return f"p cnf {STOP[0]-1} {STOP[1]}\n".encode("ascii") + body


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("bridge", type=Path)
    parser.add_argument("--cnf", type=Path, help="Save the DIMACS prefix through R-III")
    parser.add_argument("--lean", type=Path, help="Check a complete prefix generated by Lean")
    args = parser.parse_args()
    expected = run(args.bridge)
    if args.lean is not None:
        compare(args.lean.read_bytes().splitlines(keepends=True), expected.splitlines(keepends=True),
                "Lean prefix including header")
        print("Matched the supplied DIMACS prefix byte for byte.")
    if args.cnf is not None:
        args.cnf.write_bytes(expected)


if __name__ == "__main__":
    main()

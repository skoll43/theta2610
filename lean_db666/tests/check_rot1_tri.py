#!/usr/bin/env python3
"""Reconstruct the Θ(2,6,10) triangle parity graphs from the three paths.

python3 -B tests/check_rot1_tri.py path/to/rot1.tri

The convention is TKEncoder._encode_triangle in tk_db666_proto.py. Neither
the archived generator nor an SAT solver is imported. The local rank checks
concern combinatorial equations. Existence of a global coloring for a drawing
is a separate mathematical assertion.
"""

import argparse
from collections import Counter
from hashlib import sha256
from itertools import combinations, permutations, product
from pathlib import Path


PATHS = ((0, 2, 1), (0, 3, 4, 5, 6, 7, 1), (0, *range(8, 17), 1))
EDGES = [(a, b) for p in PATHS for a, b in zip(p, p[1:])]
VERTICES = range(17)
INDEP = [[i for i, b in enumerate(EDGES) if set(a).isdisjoint(b)] for a in EDGES]
PAIRS = [(e, f) for e, fs in enumerate(INDEP) for f in fs if e < f]
ORDERS = [(e, f, g) for e, fs in enumerate(INDEP) for f, g in combinations(fs, 2)]
IDS = {key: i for i, key in enumerate(ORDERS, len(PAIRS) + 1)}
N = len(PAIRS) + len(ORDERS)


def before(e, f, g):
    return IDS[e, f, g] if f < g else -IDS[e, g, f]


def local_tables():
    """Pack all local orders of the relevant crossings into 576 bits.

    On each spoke we order (e,r), on r we order (e,e1,e2), and on e we
    order (e1,e2,r,f). Unused positions are ignored for dependent edges
    and for an equation ending at the head. All restrictions still occur.
    """
    orders = list(product(*(permutations(range(n)) for n in (2, 2, 3, 4))))

    def mask(test):
        return sum(1 << i for i, row in enumerate(orders) if test(*row))

    left = mask(lambda a, b, c, d: a[0] < a[1])
    right = mask(lambda a, b, c, d: b[0] < b[1])
    base = mask(lambda a, b, c, d: min(c[1:]) < c[0] < max(c[1:]))
    gates = [mask(lambda a, b, c, d: d[j] < d[3]) for j in range(3)]
    cmp = [mask(lambda a, b, c, d: c[j] < c[0]) for j in (1, 2)]
    return (1 << len(orders)) - 1, (left, right, base), gates, cmp


ALL, HIT, GATES, CMP = local_tables()


def check_local(u, sides, e, f, terms):
    """Compare signed term evaluation with actual open intervals and prefixes."""
    a, b, r = sides
    env = {}

    def assign(axis, x, y, bits):
        lo, hi = sorted((x, y))
        env[IDS[axis, lo, hi]] = bits if x == lo else ALL ^ bits

    expected = 0
    for i, s in enumerate(sides):
        if s not in INDEP[e]:
            continue
        meeting = HIT[i]
        if s == r:
            assign(r, a, e, CMP[0])
            assign(r, b, e, CMP[1])
        else:
            assign(s, e, r, meeting)
            if EDGES[s][1] == u:
                meeting ^= ALL
        if f is not None:
            assign(e, s, f, GATES[i])
            meeting &= GATES[i]
        expected ^= meeting

    actual = 0
    for kind, *args in terms:
        values = [env[abs(x)] ^ (ALL if x < 0 else 0) for x in args]
        if kind == "L":
            value = values[0]
        elif kind == "X":
            value = values[0] ^ values[1]
        elif kind == "A":
            value = values[0] & values[1]
        elif kind == "XA":
            value = (values[0] ^ values[1]) & values[2]
        else:
            raise ValueError(f"Unknown term {kind}")
        actual ^= value
    if actual != expected:
        raise ValueError(f"Local parity mismatch at {(u, sides, e, f)}")


def triangle(u, sides, stats):
    """Number all surviving vertices, shared crossing nodes and free tails."""
    a, b, r = sides
    vertices = {v: i for i, v in enumerate(v for v in VERTICES if v != u)}
    pairs = [(e, f) for e, f in PAIRS if e not in sides and f not in sides]
    crossings = {p: i for i, p in enumerate(pairs, len(vertices))}
    count = len(vertices) + len(pairs)
    rows = []
    for e, (tail, head) in enumerate(EDGES):
        if e in sides:
            continue
        if tail == u:
            # A residual edge leaving the apex has its own free reference color.
            ref = count
            count += 1
            stats["free"] += 1
        else:
            ref = vertices[tail]
        meetings = []
        for s in sides:
            if s not in INDEP[e]:
                continue
            if s == r:
                event = (before(r, a, e), before(r, b, e))
            elif EDGES[s][0] == u:
                event = (before(s, e, r),)
            else:
                event = (before(s, r, e),)
            meetings.append((s, event))

        # No color is assigned to the apex when it is the head.
        targets = [] if head == u else [(None, vertices[head])]
        targets.extend((f, crossings[min(e, f), max(e, f)]) for f in INDEP[e] if f not in sides)
        for f, target in targets:
            terms = []
            for s, event in meetings:
                if f is None:
                    term = ("X" if s == r else "L", *event)
                else:
                    term = ("XA" if s == r else "A", *event, before(e, s, f))
                terms.append(term)
                stats[term[0]] += 1
            check_local(u, sides, e, f, terms)
            stats["head" if f is None else "crossing"] += 1
            stats["empty"] += not terms
            row = ["E", ref, target, len(terms)]
            for term in terms:
                row.extend(term)
            rows.append(" ".join(map(str, row)))
    stats["nodes"] += count
    return count, rows


def reconstruct():
    if (len(PAIRS), len(ORDERS)) != (132, 1806):
        raise ValueError("Unexpected primary partition")
    triangles = [(u, a, b, r) for u in VERTICES
                 for a, b in combinations([e for e, edge in enumerate(EDGES) if u in edge], 2)
                 for r in INDEP[a] if r in INDEP[b]]
    rows = ["# theta2610_cegar triangle parity metadata v1",
            " ".join(map(str, ["PAT_VARS", N, *range(1, N + 1)])),
            f"TRIANGLES {len(triangles)}"]
    stats = Counter(triangles=len(triangles))
    for i, (u, a, b, r) in enumerate(triangles):
        count, block = triangle(u, (a, b, r), stats)
        rows.append(f"TRI {i} {u} {a} {b} {r} {count} {len(block)}")
        rows.extend(block)
    return ("\n".join(rows) + "\n").encode("ascii"), stats


def compare(actual, expected):
    if actual == expected:
        return
    for i, (got, want) in enumerate(zip(actual.splitlines(True), expected.splitlines(True)), 1):
        if got != want:
            raise ValueError(f"Line {i}, expected {want[:120]!r}, got {got[:120]!r}")
    raise ValueError(f"Incorrect length {len(actual)} instead of {len(expected)} bytes")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("tri", type=Path)
    args = parser.parse_args()
    expected, s = reconstruct()
    compare(args.tri.read_bytes(), expected)
    equations = s["head"] + s["crossing"]
    terms = sum(s[k] for k in ("L", "X", "A", "XA"))
    if (s["triangles"], equations, terms) != (282, 55015, 145316):
        raise ValueError("Wrong parity graph counts")
    print(f"Exact .tri match, {len(expected)} bytes, SHA-256 {sha256(expected).hexdigest()}")
    print(f"{s['triangles']} triangles, {s['nodes']} nodes including {s['free']} free tails")
    print(f"{equations} equations, {s['head']} heads, {s['crossing']} crossings, "
          f"{s['empty']} empty right sides")
    print(f"{terms} terms, L={s['L']} X={s['X']} A={s['A']} XA={s['XA']}")
    print(f"All {ALL.bit_length()} local rank combinations per equation agree with interval parity.")
    print("Global geometric realizability and LRAT proofs are outside this test.")


if __name__ == "__main__":
    main()

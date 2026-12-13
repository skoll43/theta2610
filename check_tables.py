#!/usr/bin/env python3
"""Recompute manuscript counts, the worked example and the local inequalities.

Uses the standard library. The checks concern the data and arithmetic.
Use replay.py to regenerate leaf inputs or verify LRAT refutations.
"""
from collections import defaultdict
from fractions import Fraction as Q
import gzip
from hashlib import sha256
from itertools import combinations, permutations
import json
from math import comb
from pathlib import Path

ROOT = Path(__file__).resolve().parent
DATA = ROOT / "lean_db666/tests/theta2610/rot1"
EXAMPLE = (-1882, -1881, -1758, -1548, -1443, -503, -432, -431, 504, 1791, 1792)


def check(actual, expected, name):
    if actual != expected:
        raise ValueError(f"{name}: got {actual}, expected {expected}")


def delta(a, b, t):
    """The signed interval test from equation (1), on three distinct marks."""
    return int(a < t) - int(b < t)


def rebuild_rows(archive):
    """Reconstruct every contour and prefix using the two factors in equation (3).

    Crossings on a given edge are named by the opposite edge. The strings
    'tail' and 'head' denote the constant parameters 0 and 1. Positive and
    negative identifiers represent a comparison and its complement.
    """
    paths = [[0, 2, 1], [0, *range(3, 8), 1], [0, *range(8, 17), 1]]
    edges = [e for path in paths for e in zip(path, path[1:])]
    ids = range(len(edges))
    partners = [[f for f in ids if set(edges[e]).isdisjoint(edges[f])] for e in ids]
    signs = [(e, f) for e in ids for f in partners[e] if e < f]
    rho = [1, 0, *range(7, 1, -1), *range(17, 7, -1)]
    check([1+signs.index((rho[e], rho[f])) for e, f in signs[:10]],
          [19,18,17,16,15,28,27,26,25,24], "pole exchange")
    orders = {}
    var = len(signs)
    for e in ids:
        for f, g in combinations(partners[e], 2):
            var += 1
            orders[e, f, g], orders[e, g, f] = var, -var
    check(var, 1938, "last primary identifier")

    def interval(e, endpoints, mark):
        # Reduce [a<t]-[b<t] modulo 2. Each constant 1 flips a literal.
        constant = 0
        literals = []
        for endpoint in endpoints:
            if endpoint == "tail":
                constant ^= 1
            elif endpoint != "head":
                literals.append(orders[e, endpoint, mark])
        if not literals:
            check(constant, 1, "full interval")
        elif constant:
            literals[0] *= -1
        return literals  # empty list represents the constant 1

    def shapes():
        for u in range(17):
            incident = [e for e in ids if u in edges[e]]
            for a, b in combinations(incident, 2):
                for r in partners[a]:
                    if r in partners[b]:
                        yield u, a, b, r

    lines = iter(archive.decode("ascii").splitlines())
    check(next(lines).startswith("#"), True, "metadata label")
    check(next(lines).split(), ["PAT_VARS", str(var), *map(str, range(1, var+1))],
          "primary variables")
    contours = list(shapes())
    check(next(lines), f"TRIANGLES {len(contours)}", "contour count")
    total = 0
    for idx, (u, a, b, r) in enumerate(contours):
        outside = [e for e in ids if e not in (a, b, r)]
        pairs = [(e, f) for e, f in combinations(outside, 2) if f in partners[e]]
        vertices = [v for v in range(17) if v != u]
        germs = [("germ", e) for e in outside if edges[e][0] == u]
        node = {v: i for i, v in enumerate(vertices + pairs + germs)}
        nrows = sum(edges[e][1] != u for e in outside) + 2*len(pairs)
        check(next(lines), f"TRI {idx} {u} {a} {b} {r} {len(node)} {nrows}", f"graph {idx}")
        pieces = {j: ("tail" if edges[j][0] == u else "head", r) for j in (a, b)}
        pieces[r] = (a, b)
        for e in outside:
            tail, head = edges[e]
            src = node[tail if tail != u else ("germ", e)]
            stops = (["head"] if head != u else []) + [f for f in outside if f in partners[e]]
            for stop in stops:
                dst = node[head if stop == "head" else tuple(sorted((e, stop)))]
                terms = []
                for i, bounds in pieces.items():
                    if i not in partners[e]:
                        continue
                    contour = interval(i, bounds, e)
                    prefix = interval(e, ("tail", stop), i)
                    tag = {(1, 0): "L", (2, 0): "X", (1, 1): "A", (2, 1): "XA"}[
                        len(contour), len(prefix)]
                    terms.append(" ".join(map(str, [tag, *contour, *prefix])))
                line = " ".join([f"E {src} {dst} {len(terms)}", *terms])
                check(next(lines).rstrip(), line, f"graph {idx}, prefix {src} to {dst}")
                total += 1
    check(next(lines, None), None, "end of metadata")
    check(total, 55015, "reconstructed prefixes")
    print("Equation (3): all 55015 rows match, including node indices and signed literals.")


def geometry():
    paths = [[0, 2, 1], [0, *range(3, 8), 1], [0, *range(8, 17), 1]]
    edges = [{a, b} for path in paths for a, b in zip(path, path[1:])]
    degree = [sum(e.isdisjoint(f) for f in edges) for e in edges]
    check((sum(degree)//2, sum(comb(d, 2) for d in degree),
           sum(2*comb(d, 3) for d in degree)), (132, 1806, 15288), "primary bits and transitivity")
    paths2 = [(e, f) for e, f in combinations(edges, 2) if e & f]
    chords = [[g for g in edges if g.isdisjoint(e & f)] for e, f in paths2]
    pairs = sum(comb(len(group), 2) for group in chords)
    adjacent = sum(bool(a & b) for group in chords for a, b in combinations(group, 2))
    check((len(paths2), sum(map(len, chords)), pairs, adjacent, pairs-adjacent),
          (21, 330, 2430, 354, 2076), "two-edge cuts")
    check(sum(g.isdisjoint(e | f) for e, f in paths2 for g in edges), 282, "Jordan contours")
    triples = [t for t in combinations(range(18), 3)
               if len(set.union(*(edges[i] for i in t))) == 6]
    tests = sum(degree[i]-2 for t in triples for i in t)
    check((len(triples), tests, 2*tests+len(triples)), (508, 19348, 39204), "free moves")
    # Ranks 0,1,2 suffice because activation depends only on strict order.
    for times in permutations(range(3)):
        active = [(i, j) for i, j in combinations(range(3), 2)
                  if delta(times[i], times[j], times[3-i-j]) == 0]
        consecutive = [(i, j) for i, j in combinations(range(3), 2)
                       if abs(times[i]-times[j]) == 1]
        check(active, consecutive, "star chord activity")
        check(len(active), 2, "active chords per residual edge")
    for a, b, c in permutations(range(3)):
        inside = (c-a) % 3 < (b-a) % 3
        signed = delta(a, b, c)
        between = min(a, b) < c < max(a, b)
        check(signed, (1 if a < b else -1)*between, "oriented interval")
        check(signed % 2, int(between), "binary interval")
        check(int(b < a)+signed, int(inside), "boundary side")
        check((a < b) ^ (b < c) ^ (c < a), inside, "interval")
        check((a < c) ^ (b < a) ^ (b < c), inside, "pole comparison")
    print("Geometry: 132 signs, 1806 orders, 2430 chord pairs, 508 triples, 19348 blockers.")


def parity():
    raw = gzip.decompress((DATA / "rot1.tri.gz").read_bytes())
    check(sha256(raw).hexdigest(), "9489b71813afac8969833584f543a8b0a8780f6496f589edfe2e3be995d251c1",
          "parity metadata")
    rebuild_rows(raw)
    graphs = nodes = rows = terms = empty = 0
    residual_total = at_p = at_q = 0
    example = {}
    for line in raw.decode().splitlines():
        row = line.split()
        if row[:1] == ["TRI"]:
            _, idx, u, a, b, r, n, m = row
            k = int(n)-16-int(u == "0")
            check(int(m), 15-int(u == "1")+2*k, f"node-row identity for graph {idx}")
            residual_total += k
            at_p += u == "0"
            at_q += u == "1"
            graphs += 1
            nodes += int(n)
            if idx == "271":
                check((u, a, b, r), ("16", "16", "17", "3"), "contour")
        elif row[:1] == ["E"]:
            rows += 1
            terms += int(row[3])
            empty += int(row[3]) == 0
            if idx == "271":
                example[frozenset(map(int, row[1:3]))] = row[4:]
    check((residual_total, at_p, at_q), (25412, 39, 39), "residual crossings and pole counts")
    check((graphs, nodes, rows, terms, empty), (282, 29963, 55015, 145316, 87), "parity graphs")

    # In the worked example a false K fixes every literal in it to false.
    fixed = {abs(lit): int(lit < 0) for lit in EXAMPLE}

    def bit(token):
        lit = int(token)
        value = fixed.get(abs(lit))
        return None if value is None else value ^ int(lit < 0)

    def forced(tokens):
        result = 0
        stream = iter(tokens)
        for tag in stream:
            if tag not in ("L", "X", "A", "XA"):
                raise ValueError(tag)
            value = bit(next(stream))
            if "X" in tag:
                right = bit(next(stream))
                value = None if None in (value, right) else value ^ right
            if "A" in tag:
                gate = bit(next(stream))
                value = 0 if 0 in (value, gate) else (value if gate == 1 else None)
            if value is None:
                raise ValueError("Unforced term in the example")
            result ^= value
        return result

    walk = [2, 37, 13, 12, 36, 2]
    bits = [forced(example[frozenset(edge)]) for edge in zip(walk, walk[1:])]
    check(bits, [0, 0, 1, 0, 0], "closed walk")
    print("Parity: 282 graphs, 55015 rows, 145316 terms. Clause 488264 forces", bits)


def formula():
    limits = {15288: 1938, 249455: 49770, 324141: 63592, 445549: 83782,
              484753: 103130, 484781: 103139, 604230: 103139}
    selected = {26482: (-15, 20, -4204), 26487: (4204,), 488264: EXAMPLE}
    highest = 0
    added = set()
    base = sha256(b"p cnf 103139 484781\n")
    with gzip.open(ROOT / "rot1-with-cuts.cnf.gz") as stream:
        check(next(stream), b"p cnf 103139 604230\n", "DIMACS header")
        for i, raw in enumerate(stream, 1):
            row = tuple(map(int, raw.split()))
            check(row[-1], 0, f"terminator {i}")
            highest = max(highest, max(map(abs, row)))
            if i in limits:
                check(highest, limits[i], f"highest ID through {i}")
            if i in selected:
                check(row[:-1], selected[i], f"clause {i}")
            if i <= 484781:
                base.update(raw)
            else:
                added.add(row[:-1])
    check(base.hexdigest(), "c7a4b13c5db1b4603159ba07ca1bfb73d7e32ee5a1188022a2b93c39e37512f2",
          "base digest")
    check((i, len(added), min(map(len, added)), max(map(len, added))),
          (604230, 119449, 8, 41), "formula")
    check({abs(x) for row in added for x in row}, set(range(133, 1939)), "cut variables")
    print("Table 1: seven block endpoints, base digest, example clauses and cut widths match.")


def cubes():
    manifest = json.loads((DATA / "theta2610_293_cnf_lrat_manifest_v3.json").read_text())
    leaves = manifest["leaves"]
    units = {r["leaf_idx"]: set(r["lits"]) for r in leaves}
    check(sorted(units), list(range(293)), "leaf indices")
    check(sum(any(-x in b for x in a) for a, b in combinations(units.values(), 2)),
          comb(293, 2), "conflicting pairs")
    check(sum({15, -20} <= u for u in units.values()), 26, "single resolution")
    groups = defaultdict(list)
    for row in leaves:
        u = units[row["leaf_idx"]]
        check({19, 87, 1917} <= set(map(abs, u)), True, "octant bits")
        groups["".join("+" if x in u else "-" for x in (19, 87, 1917))].append(row)
    expected = {"+++": (22, 29267483, 1714114464), "++-": (39, 41322207, 2438977660),
                "+-+": (31, 26835340, 1609556312), "+--": (20, 21417707, 1287470241),
                "-++": (89, 77525351, 4963763033), "-+-": (90, 74383309, 5006829242),
                "--+": (1, 472, 13643), "---": (1, 472, 13643)}
    for key, totals in expected.items():
        rows = groups[key]
        check(sum(Q(1, 2**len(units[r["leaf_idx"]])) for r in rows), Q(1, 8), key)
        check((len(rows), sum(r["lrat_steps"] for r in rows), sum(r["lrat_bytes"] for r in rows)),
              totals, key)
    check(tuple(sum(r[col] for r in leaves) for col in
                ("lrat_steps", "lrat_bytes", "lrat_add_steps", "lrat_del_steps")),
          (270752341, 17020738238, 180204052, 90548289), "LRAT totals")
    print("Verification notes, Table 1: exact coverage, 42778 pair conflicts, all eight octants and totals match.")


def inequalities():
    for o in range(5):
        check(min(12-2*o, Q(3, 4)*(12-o)) <= 10-Q(5, 4)*o, True, f"d=12, o={o}")
    # Every comparison below is affine in d. Checking its value at 14 and
    # the exact slope proves nonnegativity throughout d >= 14.
    def affine_margin(label, gap, intercept, slope):
        check(gap(14), intercept, label + " initial margin")
        check((gap(16)-gap(14))/Q(2), slope, label + " slope")
        check(intercept >= 0 and slope >= 0, True, label + " nonnegativity")

    affine_margin("three or more octagons", lambda d: 2*(d-10)-(d-6), 0, 1)
    for x in (0, 1):
        # h = 0 and o <= (1+x)(d-10)
        def octagon_gap(d):
            upper_q = d-4*x
            lower_5u = 5*(d-10-Q(1, 4)*(1+x)*(d-10))
            check(lower_5u, Q(5, 4)*(3-x)*(d-10), "octagon charge")
            return lower_5u-upper_q
        affine_margin(f"x={x}", octagon_gap, 1-x, Q(11-5*x, 4))

    for y in (0, 1):
        # h > 0, h <= d-12, h+o <= d-12+4y
        def hexagon_gap(d):
            upper_q = d-2-4*y
            lower_5u = 5*(d-10-Q(5, 12)*(d-12)-Q(1, 4)*(d-12+4*y))
            check(lower_5u, Q(5, 3)*d-10-5*y, "hexagon charge")
            return lower_5u-upper_q
        affine_margin(f"y={y}", hexagon_gap, Q(4, 3)-y, Q(2, 3))
    print("Local estimates: d=12 and both indicator inequalities for all d>=14.")


if __name__ == "__main__":
    geometry()
    parity()
    formula()
    cubes()
    inequalities()

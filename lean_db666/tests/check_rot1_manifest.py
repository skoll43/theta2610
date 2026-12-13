#!/usr/bin/env python3
"""Reconstruct the 293 Θ(2,6,10) rot1 leaf CNFs from the Lean DIMACS base.

python3 -B tests/check_rot1_manifest.py tests/theta2610/rot1 \
    --lean .lake/d2/rot1.cnf [--out .lake/d2/rot1-with-cuts.cnf]

Checks file identities, the syntax and support of the T cuts, and the actual
indexed decision tree in Lean. Validity of the T cuts and LRAT proofs are
separate questions. No proof files are needed or executed here.
"""

import argparse
from collections import Counter
from fractions import Fraction
import gzip
from hashlib import sha256
from itertools import combinations
import json
from pathlib import Path
import re


TESTS = Path(__file__).resolve().parent
TREE = TESTS.parent / "Db666Verify" / "Theta2610CubeCover293.lean"
MANIFEST = "theta2610_293_cnf_lrat_manifest_v3.json"
MANIFEST_SHA256 = "40c3d423547ad3e3ca0890ea54da13a7041e96698e634c373fb4aefe50e4eff9"
CUT = re.compile(
    rb"CUT tri=(\d+) tau=\((\d+);(\d+),(\d+);(\d+)\)(?: src=partial)? "
    rb"len=(\d+) hops=(\d+) clause=\[([^]]+)\] cycle_nodes=\[([^]]+)\] bits=\[([01]+)\]"
)


def check(ok, message):
    if not ok:
        raise ValueError(message)


def verify(data, record):
    name = record["filename"]
    check(len(data) == record["bytes"], f"{name} byte count differs")
    check(sha256(data).hexdigest() == record["sha256"], f"{name} SHA-256 mismatch")


def header(nvars, nclauses):
    return f"p cnf {nvars} {nclauses}\n".encode()


def order_ids_and_triangles():
    """Recover the sign/order ID boundary and the indexed triples of edges."""
    paths = ((0, 2, 1), (0, 3, 4, 5, 6, 7, 1), (0, *range(8, 17), 1))
    edges = [{a, b} for p in paths for a, b in zip(p, p[1:])]
    signs = sum(a.isdisjoint(b) for a, b in combinations(edges, 2))
    orders = sum(1 for a in edges for _ in combinations([b for b in edges if a.isdisjoint(b)], 2))
    triangles = [(v, e, f, d) for v in range(17)
                 for e, f in combinations([i for i, a in enumerate(edges) if v in a], 2)
                 for d, b in enumerate(edges) if b.isdisjoint(edges[e] | edges[f])]
    check((signs, orders, len(triangles)) == (132, 1806, 282), "Wrong graph")
    return set(range(signs + 1, signs + orders + 1)), triangles


def read_cuts(root, record):
    archive = (root / record["source_archive"]).read_bytes()
    check(sha256(archive).hexdigest() == record["source_archive_sha256"], "Wrong cuts archive")
    data = gzip.decompress(archive)
    verify(data, record)
    expected, triangles = order_ids_and_triangles()
    support, tri_ids, widths = set(), set(), set()
    clauses = []
    for i, line in enumerate(data.splitlines(), 1):
        match = CUT.fullmatch(line)
        check(match, f"Malformed T cut {i}")
        tri, v, e, f, d, length, hops = map(int, match.group(*range(1, 8)))
        text, nodes, bits = match.group(8, 9, 10)
        check(tri < len(triangles) and (v, e, f, d) == triangles[tri], f"Wrong triple at {i}")
        path = nodes.split(b"->")
        check(len(path) == hops + 1 and path[0] == path[-1] and len(bits) == hops
              and bits.count(b"1") % 2 == 1, f"Malformed odd cycle at {i}")
        lits = list(map(int, text.split()))
        variables = set(map(abs, lits))
        check(len(lits) == len(variables) == length and lits == sorted(lits),
              f"Wrong length, repeated variable or noncanonical order at cut {i}")
        check(variables <= expected, f"Non-order variable at cut {i}")
        support.update(variables)
        widths.add(length)
        tri_ids.add(tri)
        clauses.append(text + b" 0\n")
    check(len(set(clauses)) == len(clauses) == record["cuts_count"], "Wrong distinct cut count")
    check(support == expected and len(tri_ids) == len(triangles), "Incomplete T cut support")
    print(f"T cuts {len(clauses)} distinct, widths {min(widths)}–{max(widths)}, "
          f"{len(tri_ids)} triangles, exactly the {len(support)} order IDs {min(support)}–{max(support)}")
    return clauses


def lean_cubes(record):
    """Read the split/leaf expression, retaining the unit order inside each leaf."""
    source = TREE.read_text(encoding="utf-8")
    for key in ("vars", "clauses"):
        name = "theta2610BaseCnf" + key.title()
        check(f"def {name} : Nat := {record[key]}\n" in source, f"Wrong Lean dimension {name}")
    expr = source.split("def theta2610Tree293 : CubeTree :=", 1)[1].split("/--", 1)[0]
    lines = iter(line.strip() for line in expr.splitlines() if line.strip())
    indexed = {}

    def visit(path):
        line = next(lines, "")
        split = re.fullmatch(r"\.split (\d+)", line)
        if split:
            v = int(split[1])
            check(1 <= v <= 1938 and v not in path and -v not in path, f"Invalid split {v}")
            for lit in (v, -v):
                check(next(lines, "") == "(", "Missing subtree")
                visit(path + [lit])
                check(next(lines, "") == ")", "Unclosed subtree")
            return
        leaf = re.fullmatch(r"\.leaf (\d+) \[(.+)\]", line)
        check(leaf, f"Unexpected Lean tree node {line!r}")
        index = int(leaf[1])
        check(index not in indexed, f"Repeated leaf index {index}")
        lits = []
        for item in leaf[2].split(", "):
            match = re.fullmatch(r"(pos|neg)Lit (\d+)", item)
            check(match, f"Malformed Lean literal at leaf {index}")
            lits.append(int(match[2]) * (1 if match[1] == "pos" else -1))
        check(sorted(lits) == sorted(path), f"Wrong Lean path at leaf {index}")
        indexed[index] = lits

    visit([])
    check(next(lines, None) is None, "Unexpected text after Lean tree")
    return indexed


def check_leaves(manifest, body, record):
    leaves, totals = manifest["leaves"], manifest["totals"]
    cubes = lean_cubes(record)
    indices = set(range(293))
    check(len(leaves) == totals["total_leaves"] == len(indices)
          and set(cubes) == {leaf["leaf_idx"] for leaf in leaves} == indices, "Wrong leaf indices")
    # A shared SHA-256 state per distinct header avoids hashing several GiB of repeated data.
    prefixes = {}
    counts, measures = Counter(), Counter()
    for leaf in leaves:
        i = leaf["leaf_idx"]
        lits = cubes[i]
        check(lits == leaf["lits"] and len(lits) == leaf["depth"], f"Cube mismatch at leaf {i}")
        check([abs(x) for x in lits[:3]] == [19, 87, 1917], f"Wrong octant at leaf {i}")
        octant = "".join("+" if x > 0 else "-" for x in lits[:3])
        measure = Fraction(1, 2**len(lits))
        check(measure == Fraction(leaf["measure_exact"]), f"Wrong measure at leaf {i}")
        counts[octant] += 1
        measures[octant] += measure
        n = record["clauses"] + len(lits)
        check(n == leaf["cnf_clauses"], f"Clause count mismatch at leaf {i}")
        head = header(record["vars"], n)
        if head not in prefixes:
            prefixes[head] = sha256(head)
            prefixes[head].update(body)
        units = b"".join(f"{lit} 0\n".encode() for lit in lits)
        check(len(head) + len(body) + len(units) == leaf["cnf_bytes"], f"Size mismatch at leaf {i}")
        digest = prefixes[head].copy()
        digest.update(units)
        check(digest.hexdigest() == leaf["cnf_sha256"], f"CNF SHA-256 mismatch at leaf {i}")
    check(len(counts) == len(manifest["octants"]) == 8, "Incomplete octants")
    for label, octant in manifest["octants"].items():
        check(counts[label] == octant["leaves"]
              and measures[label] == Fraction(octant["measure"]) == Fraction(1, 8),
              f"Wrong octant {label}")
    check(sum(measures.values()) == Fraction(totals["exact_measure_sum"]) == 1, "Wrong coverage")
    pairs = 0
    for a, b in combinations(cubes, 2):
        check(any(-lit in cubes[b] for lit in cubes[a]), f"Overlapping cubes {a} and {b}")
        pairs += 1
    check(pairs == totals["pairwise_disjoint_pairs_checked"], "Wrong number of cube pairs")
    print(f"Lean tree and manifest agree at all {len(cubes)} indices, {pairs} disjoint pairs, "
          "each octant has measure 1/8")
    print(f"Leaf CNFs {len(cubes)}/{len(cubes)} match clause counts, byte counts and SHA-256")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("root", type=Path, nargs="?", default=TESTS / "theta2610" / "rot1")
    parser.add_argument("--lean", required=True, type=Path, help="Lean DIMACS base")
    parser.add_argument("--out", type=Path, help="write the verified combined DIMACS")
    args = parser.parse_args()
    root = args.root / "rot1" if (args.root / "rot1").is_dir() else args.root
    data = (root / MANIFEST).read_bytes()
    check(sha256(data).hexdigest() == MANIFEST_SHA256, "Unexpected rot1 manifest")
    manifest = json.loads(data)
    check(manifest["schema_version"] == "theta2610_cnf_lrat_manifest_v3", "Wrong schema")
    files = manifest["artifacts"]
    base, combined = files["base_cnf"], files["combined_cnf"]
    cnf = args.lean.read_bytes()
    verify(cnf, base)
    check(cnf.startswith(header(base["vars"], base["clauses"])) and cnf.endswith(b" 0\n")
          and cnf.count(b" 0\n") == base["clauses"] == cnf.count(b"\n") - 1, "Bad base DIMACS")
    print(f"Lean base {base['vars']} variables, {base['clauses']} clauses, "
          f"{len(cnf)} bytes, SHA-256 {base['sha256']}")
    cuts = read_cuts(root, files["universal_T_cuts"])
    check(base["vars"] == combined["vars"] and base["clauses"] + len(cuts) == combined["clauses"],
          "Wrong combined dimensions")
    body = cnf.split(b"\n", 1)[1] + b"".join(cuts)
    result = header(combined["vars"], combined["clauses"]) + body
    verify(result, combined)
    print(f"Combined {combined['vars']} variables, {combined['clauses']} clauses, "
          f"{len(result)} bytes, SHA-256 {combined['sha256']}")
    check_leaves(manifest, body, combined)
    if args.out:
        check(args.out.resolve() != args.lean.resolve(), "Refusing to replace the input DIMACS")
        args.out.write_bytes(result)
        print(f"Wrote {args.out}")
    print("T cut validity and LRAT certificates are outside this file-identity check.")


if __name__ == "__main__":
    main()

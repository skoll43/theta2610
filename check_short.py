#!/usr/bin/env python3
"""Verify the 83 alternative one-line LRAT refutations in records/one-step.tsv.

Only the input formulas are compared with the v3 manifest. These new proofs
use positive hints for a single empty-clause addition in each leaf.
"""

from collections import Counter, defaultdict
from fractions import Fraction
import gzip
from hashlib import sha256
from itertools import combinations
import json
from pathlib import Path


ROOT = Path(__file__).resolve().parent
MANIFEST = "lean_db666/tests/theta2610/rot1/theta2610_293_cnf_lrat_manifest_v3.json"
BASE, COMBINED = 484_781, 604_230


def require(ok, message):
    if not ok:
        raise ValueError(message)


def read(name, digest):
    data = (ROOT / name).read_bytes()
    require(sha256(data).hexdigest() == digest, f"Wrong SHA-256 for {name}")
    return data


def propagate(i, proof, cube, clauses):
    new, empty, *hints, end = map(int, proof.split())
    size = COMBINED + len(cube)
    require(new == size + 1 and empty == end == 0 and hints, f"Bad addition at leaf {i}")
    true, units, base = set(), set(), {}
    for step, j in enumerate(hints, 1):
        require(1 <= j <= BASE or COMBINED < j <= size, f"Invalid ID or parity cut {j}")
        if j > COMBINED:
            clause = {cube[j - COMBINED - 1]}
            units.update(clause)
        else:
            *lits, zero = map(int, clauses[j].split())
            require(zero == 0 and 0 not in lits, f"Malformed input clause {j}")
            base[j] = clause = set(lits)
        # Exactly one unassigned literal until the last hint, which must be false.
        remaining = {x for x in clause if -x not in true}
        require(true.isdisjoint(clause) and len(remaining) == int(step < len(hints)),
                f"Invalid propagation at leaf {i}, hint {step}, clause {j}")
        true.update(remaining)
    require(len(base) + len(units) == len(hints), f"Repeated hint at leaf {i}")
    return base, units


def resolvent(a, b):
    pivot, = a.intersection(-x for x in b)
    return (a - {pivot}) | (b - {-pivot})


def main():
    manifest = read(MANIFEST, "40c3d423547ad3e3ca0890ea54da13a7041e96698e634c373fb4aefe50e4eff9")
    archive = read("rot1-with-cuts.cnf.gz",
                   "b40431c3f03368077d01f43b91ea87dda1e0ad480713952b9c330a0f5a18f5c9")
    data = read("records/one-step.tsv",
                "2834684e6cb339c54cdd245b6b7513e24f5f54828be4c7fca11c65d90c0bda3e")
    leaves = {row["leaf_idx"]: row for row in json.loads(manifest)["leaves"]}
    cubes = {i: set(row["lits"]) for i, row in leaves.items()}
    header, body = gzip.decompress(archive).split(b"\n", 1)
    clauses = [None] + body.splitlines()  # DIMACS clause IDs start at one.
    require(header == b"p cnf 103139 604230" and len(clauses) == COMBINED + 1, "Bad CNF")
    title, *rows = data.splitlines(keepends=True)
    require(title == b"leaf\tlrat\n", "Bad TSV header")

    proofs, prefixes, longer = {}, {}, {}
    pairs, refs, lengths = defaultdict(set), Counter(), Counter()
    mass, unit_count = Fraction(0), 0
    for line in rows:
        index, proof = line.split(b"\t")
        i = int(index)
        require(i in leaves and i not in proofs, f"Invalid or repeated leaf {i}")
        proofs[i] = proof
        row = leaves[i]
        cube = row["lits"]
        require(len({abs(x) for x in cube}) == len(cube), f"Repeated variable at leaf {i}")
        mass += Fraction(1, 2 ** len(cube))

        # Preserve the manifest order of the appended units and update the header.
        n = COMBINED + len(cube)
        if n not in prefixes:
            prefixes[n] = sha256(f"p cnf 103139 {n}\n".encode())
            prefixes[n].update(body)
        digest = prefixes[n].copy()
        digest.update(b"".join(f"{x} 0\n".encode() for x in cube))
        require(digest.hexdigest() == row["cnf_sha256"], f"Wrong formula at leaf {i}")

        base, units = propagate(i, proof, cube, clauses)
        refs.update(base.keys())
        unit_count += len(units)
        lengths[len(base) + len(units)] += 1
        if len(base) == 2:
            require(resolvent(*base.values()) == {-x for x in units}, f"Bad pair at leaf {i}")
            pairs[tuple(base)].add(i)
        else:
            longer[i] = len(base) + len(units)

    for a, b in combinations(proofs, 2):
        require(any(-x in cubes[b] for x in cubes[a]), f"Overlapping leaves {a}, {b}")
    require(len(proofs) == 83 and mass == Fraction(919, 2048), "Unexpected coverage")
    require((unit_count, sum(refs.values()), len(refs)) == (212, 220, 75), "Wrong hint totals")
    require(len(pairs) == 10 and longer == {17: 19, 227: 52}, "Wrong proof groups")
    print(f"{len(proofs)} disjoint leaves, measure {mass}, {sum(map(len, proofs.values()))} LRAT bytes")
    print(f"{sum(lengths.values())} proofs by hint count {dict(sorted(lengths.items()))}")
    print(f"{unit_count + sum(refs.values())} hints, {unit_count} units, {sum(refs.values())} base "
          f"({len(refs)} distinct), 0 parity cuts")
    print(f"{len(pairs)} clause pairs cover {sum(map(len, pairs.values()))} leaves")
    print("Base IDs | falsifying units | count | leaf indices")
    for pair, group in sorted(pairs.items(), key=lambda item: -len(item[1])):
        a, b = (set(map(int, clauses[j].split()[:-1])) for j in pair)
        units = {-x for x in resolvent(a, b)}
        require(group == {i for i, cube in cubes.items() if units <= cube}, f"Wrong group {pair}")
        print(pair, sorted(units, key=abs), len(group), sorted(group), sep=" | ")
    print(f"Other leaves and hint counts {longer}")
    print(f"one-step.tsv SHA-256 {sha256(data).hexdigest()}")


if __name__ == "__main__":
    main()

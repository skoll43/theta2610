#!/usr/bin/env python3
"""Find one-step empty-clause RUP proofs by pure unit propagation on rot1.

python3 -B tests/rot1_unit.py .lake/d2/rot1-with-cuts.cnf /tmp/rot1-units \
    --checker .lake/build/bin/lrat_check_fast

The checker argument is optional. These are new proofs, distinct from the
archived solver traces. Their input formulas must match the manifest exactly.
"""

import argparse
from collections import deque
from hashlib import sha256
import json
import os
from pathlib import Path
import subprocess
import tempfile

from check_rot1_manifest import MANIFEST, MANIFEST_SHA256, TESTS, check, header, verify


class UnitDB:
    """Clause numbers start at one. Negative literal indices use Python's wraparound."""

    def __init__(self, body, nvars):
        self.nvars = nvars
        self.rows = [()]
        self.lengths = bytearray([0])
        self.units = []
        self.occurs = [[] for _ in range(2 * nvars + 1)]
        for i, line in enumerate(body.splitlines(), 1):
            # Multiple copies of a literal count once in Lean's scanClauseAux.
            row = tuple(dict.fromkeys(map(int, line.split()[:-1])))
            self.rows.append(row)
            self.lengths.append(len(row))
            if len(row) == 1:
                self.units.append(i)
            for x in row:
                self.occurs[x].append(i)

    def propagate(self, lits):
        """Queue clauses when only one distinct literal remains unfalsified."""
        rows = self.rows
        base = len(rows)
        rows.extend((v,) for v in lits)
        try:
            assigned = [0] * (self.nvars + 1)
            left = self.lengths.copy()
            queue = deque(range(base, len(rows)))
            queue.extend(self.units)
            trail = []
            while queue:
                i = queue.popleft()
                for x in rows[i]:
                    if assigned[abs(x)] != -x:
                        break
                else:
                    return self.proof(trail, i)
                if assigned[abs(x)] == x:
                    continue
                assigned[abs(x)] = x
                trail.append((abs(x), i))
                # Cube units are already queued and are scanned directly.
                for j in self.occurs[-x]:
                    left[j] -= 1
                    if left[j] == 0:
                        return self.proof(trail, j)
                    if left[j] == 1:
                        queue.append(j)
            return None
        finally:
            del rows[base:]

    def proof(self, trail, conflict):
        """Retain the conflict's antecedents in their original propagation order."""
        needed = set(map(abs, self.rows[conflict]))
        ids = [conflict]
        for v, i in reversed(trail):
            if v in needed:
                ids.append(i)
                needed.update(map(abs, self.rows[i]))
        ids.reverse()

        # Replay from scratch. Every hint must force a new unit, except the
        # very last one, which must have no remaining literal.
        true = set()
        for i in ids[:-1]:
            remaining = [l for l in self.rows[i] if -l not in true]
            check(len(remaining) == 1 and remaining[0] not in true, f"Bad unit hint {i}")
            true.add(remaining[0])
        check(all(-l in true for l in self.rows[conflict]), f"Bad conflict {conflict}")
        return f"{len(self.rows)} 0 {' '.join(map(str, ids))} 0\n".encode("ascii")


def leaf_parts(record, base, body, prefixes):
    i, lits = record["leaf_idx"], record["lits"]
    n = base["clauses"] + len(lits)
    head = header(base["vars"], n)
    units = b"".join(f"{lit} 0\n".encode() for lit in lits)
    check(n == record["cnf_clauses"] and len(lits) == record["depth"], f"Wrong leaf {i} depth")
    check(len(head) + len(body) + len(units) == record["cnf_bytes"], f"Wrong leaf {i} size")
    if head not in prefixes:
        prefixes[head] = sha256(head)
        prefixes[head].update(body)
    digest = prefixes[head].copy()
    digest.update(units)
    check(digest.hexdigest() == record["cnf_sha256"], f"Wrong leaf {i} SHA-256")
    return head, units


def replay(checker, files, proofs, body, out):
    """Check one CNF at a time, with one worker and no persistent leaf CNF."""
    env = dict(os.environ, LEAN_NUM_THREADS="1")
    for i, proof in proofs.items():
        head, units, record = files[i]
        with tempfile.NamedTemporaryFile(dir=out, suffix=".cnf") as tmp:
            tmp.write(head)
            tmp.write(body)
            tmp.write(units)
            tmp.flush()
            check(sha256(Path(tmp.name).read_bytes()).hexdigest() == record["cnf_sha256"],
                  f"Wrong temporary CNF for leaf {i}")
            result = subprocess.run([checker, tmp.name, proof], env=env, text=True,
                                    stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        expected = f"VERIFIED UNSAT: {record['cnf_clauses']} clauses, 1 LRAT steps (1 add, 0 del)"
        check(result.returncode == 0 and result.stdout.strip() == expected,
              f"Leaf {i} rejected: {result.stdout}")
        print(f"leaf_{i} {expected}", flush=True)
    print(f"Lean CLI verified {len(proofs)} new one-step empty-clause RUP proofs.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("base", type=Path)
    parser.add_argument("out", type=Path)
    parser.add_argument("--manifest", type=Path, default=TESTS / "theta2610" / "rot1" / MANIFEST)
    parser.add_argument("--checker", type=Path, help="path to the native Lean lrat_check_fast")
    args = parser.parse_args()
    data = args.manifest.read_bytes()
    check(sha256(data).hexdigest() == MANIFEST_SHA256, "Wrong manifest")
    manifest = json.loads(data)
    base = manifest["artifacts"]["combined_cnf"]
    cnf = args.base.read_bytes()
    verify(cnf, base)
    body = cnf.split(b"\n", 1)[1]
    files, prefixes = {}, {}
    for record in sorted(manifest["leaves"], key=lambda r: r["leaf_idx"]):
        head, units = leaf_parts(record, base, body, prefixes)
        files[record["leaf_idx"]] = (head, units, record)
    check(list(files) == list(range(293)), "Unexpected leaf IDs")
    print("Verified the combined CNF and all 293 leaf formulas against the manifest.", flush=True)
    db = UnitDB(body, base["vars"])
    check(len(db.rows) == 1 + base["clauses"], "Bad base clause count")
    args.out.mkdir(parents=True, exist_ok=True)
    found = {}
    for i, (_, _, record) in files.items():
        data = db.propagate(record["lits"])
        if data is not None:
            found[i] = data
    proofs = {i: args.out / f"leaf_{i}.lrat" for i in found}
    # Permit deterministic reruns but never replace a different proof.
    for path in args.out.glob("leaf_*.lrat"):
        check(path in proofs.values(), f"Unrelated proof in output directory: {path}")
    for i, path in proofs.items():
        if path.exists():
            check(path.read_bytes() == found[i], f"Different existing proof at {path}")
        else:
            with path.open("xb") as out:
                out.write(found[i])
    print(f"Unit conflicts {len(found)}/293, unresolved {293 - len(found)}.")
    print("Indices", *found)
    print(f"{sum(len(d) for d in found.values())} proof bytes, "
          f"{sum(len(d.split()) - 3 for d in found.values())} hints.", flush=True)
    if args.checker:
        replay(args.checker, files, proofs, body, args.out)


if __name__ == "__main__":
    main()

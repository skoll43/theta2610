#!/usr/bin/env python3
"""Check the T witnesses and replay LRAT on authenticated leaf files.

By default replay the two indexed leaves with the same short certificate.
With --lrat-dir DIR require every remaining leaf_N.lrat in DIR.
--rediscover also asks the checker to find its own witnesses using only
the bare DIMACS cut clauses. This second pass can take several minutes.
"""
import argparse
from hashlib import sha256
import gzip
import json
from pathlib import Path
from subprocess import run
import sys
from tempfile import TemporaryDirectory

from check_rot1_manifest import MANIFEST, MANIFEST_SHA256, TESTS, check, header, verify


ROOT = TESTS.parent
BIN = ROOT / ".lake/build/bin"
DATA = TESTS / "theta2610/rot1"
TRI_SHA = "9489b71813afac8969833584f543a8b0a8780f6496f589edfe2e3be995d251c1"


def triangles(work, meta, lines, rediscover):
    tri = work / "rot1.tri"
    data = gzip.decompress((DATA / "rot1.tri.gz").read_bytes())
    check(sha256(data).hexdigest() == TRI_SHA, "Wrong triangle metadata")
    tri.write_bytes(data)
    run([sys.executable, "-B", TESTS / "check_rot1_tri.py", tri], check=True)
    raw = gzip.decompress((DATA / meta["source_archive"]).read_bytes())
    verify(raw, meta)
    count = meta["cuts_count"]
    cuts = work / "cuts.txt"
    cmd = [BIN / "tcut_check_fast", "--tri", tri, "--cuts", cuts, "--progress", "0"]
    for mode, source in [("archive", raw)] + ([("DIMACS", lines)] if rediscover else []):
        cuts.write_bytes(source)
        result = run(cmd, capture_output=True, text=True)
        check(result.returncode == 0 and result.stdout.startswith(f"VERIFIED: {count}/{count} "),
              f"Failed {mode} cut verification {result.stderr} {result.stdout}")
        print(mode, result.stdout.strip(), flush=True)
    # A single new, out-of-range variable leaves all term values unknown.
    cuts.write_bytes(b"103139 0\n")
    bad = run(cmd, capture_output=True, text=True)
    check(bad.returncode != 0 and "FAILED at cut #1" in bad.stderr,
          "Unrelated unit was not rejected by the witness checker")
    print("Rejected a cut containing only variable 103139.", flush=True)


def leaves(work, manifest, body, proofs):
    rows = sorted(manifest["leaves"], key=lambda row: row["leaf_idx"])
    check([row["leaf_idx"] for row in rows] == list(range(293)), "Wrong indices")
    nvars = manifest["artifacts"]["combined_cnf"]["vars"]
    chosen = rows[:2] if proofs is None else rows
    for leaf in chosen:
        i = leaf["leaf_idx"]
        units = b"".join(f"{lit} 0\n".encode() for lit in leaf["lits"])
        leaf_data = header(nvars, leaf["cnf_clauses"]) + body + units
        check(len(leaf_data) == leaf["cnf_bytes"] and sha256(leaf_data).hexdigest() == leaf["cnf_sha256"],
              f"CNF mismatch for leaf {i}")
        cnf = work / "leaf.cnf"
        cnf.write_bytes(leaf_data)
        proof = DATA / "leaf_0.lrat" if i < 2 else proofs / f"leaf_{i}.lrat"
        check(proof.stat().st_size == leaf["lrat_bytes"], f"Wrong proof size at leaf {i}")
        digest = sha256()
        with proof.open("rb") as f:
            for chunk in iter(lambda: f.read(1 << 20), b""):
                digest.update(chunk)
        check(digest.hexdigest() == leaf["lrat_sha256"], f"Wrong LRAT digest at leaf {i}")
        result = run([BIN / "lrat_check_fast", cnf, proof], capture_output=True, text=True)
        expected = (f"VERIFIED UNSAT: {leaf['cnf_clauses']} clauses, {leaf['lrat_steps']} LRAT steps "
                    f"({leaf['lrat_add_steps']} add, {leaf['lrat_del_steps']} del)")
        check(result.returncode == 0 and result.stdout.strip() == expected,
              f"Failed replay of leaf {i} {result.stderr} {result.stdout}")
        print(f"Leaf {i}", expected, flush=True)
    print(f"LRAT replayed for {len(chosen)}/293 indexed leaves.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("combined", type=Path)
    parser.add_argument("--lrat-dir", type=Path)
    parser.add_argument("--rediscover", action="store_true")
    args = parser.parse_args()
    raw = (DATA / MANIFEST).read_bytes()
    check(sha256(raw).hexdigest() == MANIFEST_SHA256, "Wrong manifest")
    manifest = json.loads(raw)
    artifacts = manifest["artifacts"]
    data = args.combined.read_bytes()
    verify(data, artifacts["combined_cnf"])
    body = data.split(b"\n", 1)[1]
    base = artifacts["base_cnf"]
    offset = base["bytes"] - len(header(base["vars"], base["clauses"]))
    verify(header(base["vars"], base["clauses"]) + body[:offset], base)
    with TemporaryDirectory(prefix="rot1-") as tmp:
        work = Path(tmp)
        triangles(work, artifacts["universal_T_cuts"], body[offset:], args.rediscover)
        leaves(work, manifest, body, args.lrat_dir)


if __name__ == "__main__":
    main()

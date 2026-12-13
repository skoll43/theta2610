#!/usr/bin/env python3
"""Reconstruct the 293 rot1 leaf formulas and optionally check LRAT proofs.

No mode selected means help only. See REPLAY.md for the evidence boundary.
"""

import argparse
import gzip
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import shlex
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory


ROOT = Path(__file__).resolve().parent
PROJECT = ROOT / "lean_db666"
DATA = PROJECT / "tests/theta2610/rot1"
MANIFEST = DATA / "theta2610_293_cnf_lrat_manifest_v3.json"
MANIFEST_HASH = "40c3d423547ad3e3ca0890ea54da13a7041e96698e634c373fb4aefe50e4eff9"
BASE_HASH = "9083f84a8328f9a6ba12f09a074533967b3ae567e82a50b69eae233fa6cfb521"
SAMPLE = DATA / "leaf_0.lrat"
FLAGS = ["--lrat", "--no-binary", "--no-factor"]
CHECKED = re.compile(
    r"VERIFIED UNSAT: (\d+) clauses, (\d+) LRAT steps \((\d+) add, (\d+) del\)"
)


def require(ok, message):
    if not ok:
        raise ValueError(message)


def file_hash(path):
    digest = sha256()
    with path.open("rb") as stream:
        for chunk in iter(lambda: stream.read(1 << 20), b""):
            digest.update(chunk)
    return digest.hexdigest()


def executable(name):
    path = shutil.which(str(name))
    require(path is not None, f"Executable not found or not executable: {name}")
    return Path(path).resolve()


def header(variables, count):
    return f"p cnf {variables} {count}\n".encode("ascii")


def inputs(path):
    raw = MANIFEST.read_bytes()
    require(sha256(raw).hexdigest() == MANIFEST_HASH, "Unexpected v3 manifest SHA-256")
    manifest = json.loads(raw)
    artifacts = manifest["artifacts"]
    require(artifacts["solver"]["flags"] == FLAGS, "Unexpected historical flags")
    rows = {r["leaf_idx"]: r for r in manifest["leaves"]}
    require(len(manifest["leaves"]) == 293 and sorted(rows) == list(range(293)),
            "Expected precisely one record per leaf from 0 through 292")
    base = artifacts["combined_cnf"]
    with gzip.open(path, "rb") as stream:
        data = stream.read(base["bytes"] + 1)
    require(len(data) == base["bytes"] and sha256(data).hexdigest() == base["sha256"] == BASE_HASH,
            "Combined DIMACS size or uncompressed SHA-256 mismatch")
    start = header(base["vars"], base["clauses"])
    require(data.startswith(start) and data.count(b"\n") == base["clauses"] + 1,
            "Unexpected combined DIMACS header or clause count")
    print(f"manifest sha256={MANIFEST_HASH}\ncombined sha256={BASE_HASH}", flush=True)
    return data[len(start):], base, rows, artifacts["verifier"]["lrat_check_fast_sha256"]


def leaf_parts(row, body, base, prefixes):
    """Hash the exact formula without writing it. Share the header/body hash by depth."""
    i, lits = row["leaf_idx"], row["lits"]
    require(len(lits) == row["depth"] and all(0 < abs(x) <= 1938 for x in lits)
            and len(set(map(abs, lits))) == len(lits), f"Leaf {i} has invalid units")
    count = base["clauses"] + len(lits)
    start = header(base["vars"], count)
    tail = b"".join(f"{x} 0\n".encode("ascii") for x in lits)
    require(row["cnf_clauses"] == count and len(start)+len(body)+len(tail) == row["cnf_bytes"],
            f"Leaf {i} CNF dimensions differ")
    if start not in prefixes:
        prefixes[start] = sha256(start)
        prefixes[start].update(body)
    digest = prefixes[start].copy()
    digest.update(tail)
    require(digest.hexdigest() == row["cnf_sha256"], f"Leaf {i} CNF SHA-256 mismatch")
    return start, tail


def run(cmd, work):
    return subprocess.run(cmd, cwd=work, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                          text=True, errors="replace", env=dict(os.environ, LEAN_NUM_THREADS="1"))


def replay(row, parts, body, solver, checker, work):
    i = row["leaf_idx"]
    cnf, proof = work / f"leaf_{i}.cnf", work / f"leaf_{i}.lrat"
    with cnf.open("xb") as stream:
        stream.write(parts[0])
        stream.write(body)
        stream.write(parts[1])
    if solver is None:
        shutil.copyfile(SAMPLE, proof)
    else:
        print(f"leaf={i} generating LRAT", flush=True)
        result = run([solver, *FLAGS, cnf, proof], work)
        require(result.returncode == 20 and "s UNSATISFIABLE" in result.stdout.splitlines(),
                f"Leaf {i} solver did not report UNSAT (exit {result.returncode})\n"
                + result.stdout[-1500:])
    # The solver received a file path. Authenticate the bytes again before checking.
    require(file_hash(cnf) == row["cnf_sha256"], f"Leaf {i} on-disk CNF SHA-256 mismatch")
    size, digest = proof.stat().st_size, file_hash(proof)
    same = (size, digest) == (row["lrat_bytes"], row["lrat_sha256"])
    if solver is None:
        require(same, f"Leaf {i} archived sample size or SHA-256 mismatch")
    result = run([checker, cnf, proof], work)
    match = CHECKED.fullmatch(result.stdout.strip())
    require(result.returncode == 0 and match is not None,
            f"Leaf {i} checker failed or returned unexpected output (exit {result.returncode})\n"
            + result.stdout[-1500:])
    clauses, steps, adds, dels = map(int, match.groups())
    require(clauses == row["cnf_clauses"] and steps == adds + dels and adds > 0,
            f"Leaf {i} checker counts inconsistent with input")
    if same:
        require((steps, adds, dels) == (row["lrat_steps"], row["lrat_add_steps"],
                                         row["lrat_del_steps"]),
                f"Leaf {i} historical proof has unexpected checker counts")
    print(f"leaf={i} VERIFIED_UNSAT cnf_sha256={row['cnf_sha256']} "
          f"lrat_sha256={digest} bytes={size} steps={steps} add={adds} del={dels} "
          f"historical_proof={'match' if same else 'different'}", flush=True)
    return same


def arguments():
    parser = argparse.ArgumentParser(description=__doc__, allow_abbrev=False)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--check-inputs", action="store_true", help="Check all 293 CNF identities only")
    mode.add_argument("--sample", action="store_true", help="Check the shared historical proof for leaves 0 and 1")
    mode.add_argument("--leaf", type=int, action="append", metavar="ID", help="Regenerate one leaf, repeatable")
    mode.add_argument("--all", action="store_true", help="Regenerate and check all 293 proofs sequentially")
    parser.add_argument("--solver", help="CaDiCaL executable, required for --all or --leaf")
    parser.add_argument("--checker", default=str(PROJECT / ".lake/build/bin/lrat_check_fast"),
                        help="Native lrat_check_fast executable, default from the bundled Lean project")
    parser.add_argument("--combined", type=Path, default=ROOT / "rot1-with-cuts.cnf.gz",
                        help="Gzipped combined DIMACS file")
    parser.add_argument("--work-dir", type=Path, help="Existing parent for temporary directories")
    parser.add_argument("--strict", action="store_true",
                        help="Require regenerated proofs to match the historical bytes and counts")
    parser.add_argument("--dry-run", action="store_true",
                        help="Show the selected plan without reading inputs or running binaries")
    args = parser.parse_args()
    if not (args.check_inputs or args.sample or args.leaf or args.all):
        parser.print_help()
        return None
    if args.leaf and (any(i not in range(293) for i in args.leaf) or len(set(args.leaf)) != len(args.leaf)):
        parser.error("Leaf IDs must be distinct integers from 0 through 292")
    if args.all or args.leaf:
        if not args.solver and not args.dry_run:
            parser.error("--solver is required for regeneration")
    elif args.solver or args.strict:
        parser.error("--solver and --strict apply only to regeneration")
    return args


def main():
    args = arguments()
    if args is None:
        return
    selected = [0, 1] if args.sample else (args.leaf or list(range(293)))
    if args.dry_run:
        print("Dry run only. No inputs read, no programs run, no certificates checked.")
        print(f"manifest={MANIFEST}\ncombined={args.combined}")
        print("indices=" + ("0..292" if len(selected) == 293 else ",".join(map(str, selected))))
        if not args.check_inputs:
            if args.sample:
                print(f"shared_proof={SAMPLE}")
            else:
                print("solver=" + shlex.join([args.solver or "cadical", *FLAGS, "LEAF.cnf", "LEAF.lrat"]))
                print(f"strict={args.strict}")
            print("checker=" + shlex.join([args.checker, "LEAF.cnf", "LEAF.lrat"]))
        return
    body, base, rows, historical_checker = inputs(args.combined)
    prefixes = {}
    formulas = {i: leaf_parts(rows[i], body, base, prefixes) for i in selected}
    print(f"CNF identities matched for {len(selected)} selected leaves.", flush=True)
    if args.check_inputs:
        print("No solver or LRAT checker was run.")
        return
    checker = executable(args.checker)
    digest = file_hash(checker)
    print(f"checker={checker} sha256={digest} historical_binary_match={digest == historical_checker}")
    solver = None if args.sample else executable(args.solver)
    if solver:
        print(f"solver={solver} sha256={file_hash(solver)} flags={shlex.join(FLAGS)}", flush=True)
    matches = 0
    for i in selected:
        with TemporaryDirectory(prefix=f"theta2610-{i}-", dir=args.work_dir) as name:
            same = replay(rows[i], formulas[i], body, solver, checker, Path(name).resolve())
        require(same or not args.strict, f"Leaf {i} verified but differs from the historical LRAT")
        matches += int(same)
    print(f"Checked {len(selected)} leaf refutations. Historical LRAT matches: {matches}/{len(selected)}.")


if __name__ == "__main__":
    try:
        main()
    except (ValueError, OSError, EOFError) as exc:
        sys.exit(f"Replay failed: {exc}")

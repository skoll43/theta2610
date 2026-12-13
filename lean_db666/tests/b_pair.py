#!/usr/bin/env python3
"""Reproject the five-sign block proof onto block 26 and rot1 leaves 97 and 117.

Run from the project root. Requires Python 3.10+ and lrat_check_fast.
python3 -B tests/b_pair.py --out /tmp/projected
"""
import argparse
from hashlib import sha256
import json
import os
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

MANIFEST = Path("tests/theta2610/rot1/theta2610_293_cnf_lrat_manifest_v3.json")
MANIFEST_HASH = "40c3d423547ad3e3ca0890ea54da13a7041e96698e634c373fb4aefe50e4eff9"
PROOF_HASH = "1671db8d7edfd35b6f20cdd3876241e0a65fa35a13340671e1e15209dcc4efa7"
BLOCK_HASH = "1125932fb20e8cef75565121964514de1b760f373751b68d5cf1e8caea8f65d8"
SOURCE = [-19, 96, -28, 5, -14]
LEAVES = (97, 117)


def require(ok, detail):
    if not ok:
        raise ValueError(detail)


def checked(path, digest):
    data = path.read_bytes()
    require(sha256(data).hexdigest() == digest, f"Unexpected SHA-256 at {path}")
    return data


def parse(proof, n):
    steps = []
    for i, line in enumerate(proof.splitlines(), n+1):
        words = list(map(int, line.split()))
        split = words.index(0)
        clause, hints = words[1:split], words[split+1:-1]
        require(words[0] == i and words[-1] == 0 and all(0 < h < i for h in hints),
                f"Expected consecutive RUP additions with positive hints at {i}")
        steps.append((i, clause, hints))
    require(steps and not steps[-1][1] and all(c for _, c, _ in steps[:-1]), "Bad empty clause")
    return steps


def remap(steps, base_count, target):
    """Map unit positions by signed literal, leaving original base IDs unchanged."""
    require(len(set(target)) == len(target) and set(SOURCE) <= set(target), "Cube does not extend block")
    units = [base_count + 1 + target.index(x) for x in SOURCE]

    def ref(i):
        if i <= base_count:
            return i
        if i <= base_count + len(SOURCE):
            return units[i - base_count - 1]
        return i + len(target) - len(SOURCE)

    return "".join(" ".join(map(str, [ref(i), *c, 0, *map(ref, h), 0])) + "\n"
                   for i, c, h in steps).encode("ascii")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--combined", type=Path, default=Path(".lake/d2/rot1-with-cuts.cnf"))
    parser.add_argument("--proof", type=Path, default=Path(__file__).resolve().parent/"blocks-64/pair.lrat")
    parser.add_argument("--checker", type=Path, default=Path(".lake/build/bin/lrat_check_fast"))
    parser.add_argument("--out", type=Path, required=True)
    args = parser.parse_args()
    manifest = json.loads(checked(MANIFEST, MANIFEST_HASH))
    pair = json.loads((Path(__file__).parent/"blocks-64/picked.json").read_text())[0][25]
    require(pair == [5, -14, -19, -28, -86, 87, 96], "Block 26")
    base = manifest["artifacts"]["combined_cnf"]
    leaf = {r["leaf_idx"]: r for r in manifest["leaves"]}
    n = base["clauses"]
    _, body = checked(args.combined, base["sha256"]).split(b"\n", 1)
    proof = checked(args.proof, PROOF_HASH)
    steps = parse(proof, n + len(SOURCE))
    args.out.mkdir(parents=True, exist_ok=True)
    with TemporaryDirectory(dir=args.out) as temp:
        for j in (None, "block_26", *LEAVES):
            tag = f"leaf_{j}" if j in LEAVES else (j or "shared")
            target = leaf[j]["lits"] if j in LEAVES else (pair if j else SOURCE)
            count = n + len(target)
            raw = f"p cnf {base['vars']} {count}\n".encode() + body
            raw += b"".join(f"{x} 0\n".encode() for x in target)
            if j in LEAVES:
                require(len(raw) == leaf[j]["cnf_bytes"] and count == leaf[j]["cnf_clauses"], tag)
            cnf = Path(temp)/f"{tag}.cnf"
            cnf.write_bytes(raw)
            digest = leaf[j]["cnf_sha256"] if j in LEAVES else (
                "8a01e47db0e1846f4fdeb231323bd62d557b5af5a9d21fd6db49496d122977f2" if j else BLOCK_HASH)
            checked(cnf, digest)
            result = remap(steps, n, target)
            require(j is not None or proof == result, "Source replay differs")
            tmp = Path(temp)/f"{tag}.lrat"
            tmp.write_bytes(result)
            proc = subprocess.run([args.checker, cnf, tmp], capture_output=True, text=True,
                                  env={**os.environ, "LEAN_NUM_THREADS": "1"})
            want = f"VERIFIED UNSAT: {count} clauses, {len(steps)} LRAT steps ({len(steps)} add, 0 del)"
            require(proc.returncode == 0 and proc.stdout.strip() == want, proc.stdout + proc.stderr)
            dest = args.out/tmp.name
            if dest.exists():
                require(dest.read_bytes() == result, f"Different existing proof at {dest}")
            else:
                with dest.open("xb") as f:
                    f.write(result)
            print(tag, proc.stdout.strip(), "CNF", digest, "LRAT", sha256(result).hexdigest(), flush=True)


if __name__ == "__main__":
    main()

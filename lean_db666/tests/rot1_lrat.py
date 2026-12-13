#!/usr/bin/env python3
"""Regenerate rot1 LRAT proofs and keep only ancestors of the final conflict.

CaDiCaL is used only to obtain candidates. Every retained proof is checked
against the original leaf CNF, including its full archived SHA-256.
"""
import argparse
from hashlib import sha256
import json
import os
from pathlib import Path
import random
import subprocess
import tempfile

from check_rot1_manifest import MANIFEST, MANIFEST_SHA256, TESTS, check, verify
from rot1_unit import leaf_parts

SOURCE = TESTS / 'theta2610/rot1'
CHECKER = TESTS.parent / '.lake/build/bin/lrat_check_fast'


def read_core(file, n):
    """Ignore deletion records, walk the positive-hint DAG backwards.
    Reject RAT additions, reused IDs, missing dependencies and forward edges.
    """
    steps = {}
    prev = n
    with file.open('rb') as stream:
        for row in stream:
            if row.split(None, 2)[1] == b'd':
                continue
            data = list(map(int, row.split()))
            k = data.index(0)
            idx, clause, hints = data[0], data[1:k], data[k+1:-1]
            check(idx > prev and data[-1] == 0 and all(0 < h < idx for h in hints),
                  f'Invalid or unsupported proof line {idx}')
            steps[idx] = (clause, hints)
            prev = idx
            if not clause:
                break
    check(prev > n and not steps[prev][0], 'No final contradiction')
    needed = {prev}
    kept = []
    for idx in reversed(steps):
        if idx in needed:
            needed.remove(idx)
            clause, hints = steps[idx]
            kept.append((idx, clause, hints))
            needed.update(hints)
    check(all(i <= n for i in needed), 'Missing derived clause')
    return sorted(needed), kept[::-1]


def project(proof, source, n):
    """Embed a proof on a subset into the original clause numbering."""
    used, steps = proof
    ids = {i: source[i-1] for i in used}
    out = []
    for i, clause, hints in steps:
        new = n + 1 + len(out)
        out.append((new, clause, [ids[h] for h in hints]))
        ids[i] = new
    return sorted(source[i-1] for i in used), out


def render(steps):
    return ''.join(' '.join(map(str, [i, *clause, 0, *hints, 0])) + '\n'
                   for i, clause, hints in steps).encode('ascii')


def candidate(solver, cnf, proof, n):
    proc = subprocess.run([solver, '--lrat', '--no-binary', '-q', cnf, proof],
                          text=True, capture_output=True)
    check(proc.returncode == 20 and 's UNSATISFIABLE' in proc.stdout,
          f'CaDiCaL did not return UNSAT {proc.returncode} {proc.stderr}')
    return read_core(proof, n)


def score(pair):
    inputs, steps = pair
    return len(inputs) + len(steps) + sum(len(c) + len(h) for _, c, h in steps)


def reduce_core(solver, root, lines, n, original, idx, rounds):
    best = original
    small, proof = root / 'small.cnf', root / 'small.lrat'
    for k in range(rounds):
        subset = best[0].copy()
        if k:
            random.Random(10000*idx + k).shuffle(subset)
        small.write_bytes(f'p cnf 103139 {len(subset)}\n'.encode() +
                          b''.join(lines[j] for j in subset))
        cur = project(candidate(solver, small, proof, len(subset)), subset, n)
        if score(cur) < score(best):
            best = cur
    return best


def check_file(cnf, path, clauses, adds):
    result = subprocess.run([CHECKER, cnf, path], env=dict(os.environ, LEAN_NUM_THREADS='1'),
                            text=True, capture_output=True)
    expected = f'VERIFIED UNSAT: {clauses} clauses, {adds} LRAT steps ({adds} add, 0 del)'
    check(result.returncode == 0 and result.stdout.strip() == expected,
          f'Checker rejected {path}: {result.stdout} {result.stderr}')


def write_preserving(path, data):
    if path.exists():
        check(path.read_bytes() == data, f'Different existing file {path}')
    else:
        with path.open('xb') as f:
            f.write(data)


def inputs(combined):
    raw = (SOURCE / MANIFEST).read_bytes()
    check(sha256(raw).hexdigest() == MANIFEST_SHA256, 'Manifest mismatch')
    manifest = json.loads(raw)
    base = manifest['artifacts']['combined_cnf']
    data = combined.read_bytes()
    verify(data, base)
    rows = {r['leaf_idx']: r for r in manifest['leaves']}
    check(sorted(rows) == list(range(293)), 'Missing or repeated leaf')
    return data.split(b'\n', 1)[1], base, rows


def solve(args):
    body, base, rows = inputs(args.combined)
    lines = [b''] + body.splitlines(keepends=True)
    prefixes = {}
    args.out.mkdir(parents=True, exist_ok=True)
    for i in args.ids:
        row = rows[i]
        head, units = leaf_parts(row, base, body, prefixes)
        count = row['cnf_clauses']
        with tempfile.TemporaryDirectory(prefix=f'rot1-{i}-') as tmp:
            root = Path(tmp)
            cnf, raw, proof = root / 'leaf.cnf', root / 'raw.lrat', root / 'leaf.lrat'
            cnf.write_bytes(head + body + units)
            check(sha256(cnf.read_bytes()).hexdigest() == row['cnf_sha256'], 'CNF changed')
            first = candidate(args.solver, cnf, raw, count)
            best = reduce_core(args.solver, root, lines + units.splitlines(keepends=True),
                               count, first, i, args.rounds)
            data = render(best[1])
            proof.write_bytes(data)
            check_file(cnf, proof, count, len(best[1]))
            write_preserving(args.out / f'leaf_{i}.lrat', data)
            print(i, raw.stat().st_size, len(first[0]), len(first[1]), len(best[0]),
                  len(best[1]), sum(len(h) for _, _, h in best[1]), len(data),
                  sha256(data).hexdigest(), flush=True)


if __name__ == '__main__':
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('combined', type=Path)
    ap.add_argument('out', type=Path)
    ap.add_argument('ids', nargs='+', type=int)
    ap.add_argument('--solver', default='cadical')
    ap.add_argument('--rounds', type=int, default=4)
    solve(ap.parse_args())

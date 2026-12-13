#!/usr/bin/env python3
"""Compress and check the 37 rot1-lrat traces, writing deterministic CSV to stdout.

Run with Python 3.10 or later after building lrat_check_fast.
    python3 -B tests/q_regression.py .lake/d2/rot1-with-cuts.cnf /tmp/q-regression

Each output is checked against its full leaf formula. Cost counts the hints
and learned literals plus four units per addition.
"""
import argparse
import csv
from hashlib import sha256
from pathlib import Path
import sys
from tempfile import TemporaryDirectory

import q_share
import rot1_lrat
from check_rot1_manifest import TESTS, check


def compress(n, inputs, steps):
    """Use q_share's default passes. Stop only at a fixed point of each pass."""
    steps = q_share.reslice(n, inputs, steps)
    stable = 0
    for rnd in range(9):
        old = steps
        steps = q_share.inline(n, inputs, steps, reverse=rnd % 2 == 0)
        steps = q_share.factor(n, inputs, steps)
        # The pass alternates direction, so both directions must be stable.
        stable = stable + 1 if steps == old else 0
        if stable == 2:
            break
    for _ in range(3):
        old = steps
        steps = q_share.shortcuts(n, inputs, steps)
        steps = q_share.inline(n, inputs, steps)
        if steps == old:
            break
    return steps


def metrics(steps, size):
    count = len(steps)
    hints = sum(len(h) for _, _, h in steps)
    literals = sum(len(c) for _, c, _ in steps)
    return count, hints, literals, 4 * count + hints + literals, size


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('combined', type=Path)
    parser.add_argument('out', type=Path, help='directory for checked LRAT outputs')
    args = parser.parse_args()
    body, base, records = rot1_lrat.inputs(args.combined)
    with (TESTS / 'audit-triangulos/pendientes.csv').open(newline='') as f:
        order = [int(r['hoja']) for r in csv.DictReader(f)]
    leaves = sorted(set(order[:37]))
    check(len(leaves) == 37, 'Expected 37 distinct leaves')
    args.out.mkdir(parents=True, exist_ok=True)
    prefixes = {}
    writer = csv.writer(sys.stdout, lineterminator='\n')
    fields = ('steps', 'hints', 'literals', 'cost', 'bytes')
    writer.writerow(['leaf', *(f'{p}_{f}' for p in ('before', 'after') for f in fields),
                     'after_sha256'])
    with TemporaryDirectory(dir=args.out) as tmp:
        cnf = Path(tmp) / 'leaf.cnf'
        proof = Path(tmp) / 'reduced.lrat'
        for idx in leaves:
            row = records[idx]
            head, units = rot1_lrat.leaf_parts(row, base, body, prefixes)
            cnf.write_bytes(head + body + units)
            check(sha256(cnf.read_bytes()).hexdigest() == row['cnf_sha256'],
                  f'Leaf {idx} CNF changed')
            source = TESTS / 'rot1-lrat' / f'leaf_{idx}.lrat'
            n, inputs, original = q_share.read(cnf, source)
            raw = source.read_bytes()
            check(n == row['cnf_clauses'] and raw == rot1_lrat.render(original),
                  f'Unexpected input trace for leaf {idx}')
            reduced = compress(n, inputs, original)
            q_share.write(proof, cnf, n, inputs, reduced)
            rot1_lrat.check_file(cnf, proof, n, len(reduced))
            data = proof.read_bytes()
            rot1_lrat.write_preserving(args.out / source.name, data)
            writer.writerow([idx, *metrics(original, len(raw)), *metrics(reduced, len(data)),
                             sha256(data).hexdigest()])
            sys.stdout.flush()


if __name__ == '__main__':
    main()

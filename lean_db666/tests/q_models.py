#!/usr/bin/env python3
"""Check every remaining cube on the source rows of 39 proofs and leaf 277.

The models concern this partial formula only. Checking them needs neither a
SAT solver nor a precomputed table. Bit j is the value of variable j in the
sorted list of all variable IDs appearing in the rows or the remaining cubes.
"""
import argparse
import csv
import gzip
from pathlib import Path

from rot1_lrat import TESTS, check, inputs, read_core, render
from rot1_rows import extract


def instance(combined):
    used, clauses = extract(combined)
    body, base, leaves = inputs(combined)
    proof = TESTS / 'rot1-277/leaf_277.lrat'
    ids, steps = read_core(proof, leaves[277]['cnf_clauses'])
    check(proof.read_bytes() == render(steps), 'Expected trimmed LRAT for leaf 277')
    # The remaining proof inputs are assumptions of cube 277, not shared rows.
    shared = {k for k in ids if k <= base['clauses']}
    check(len(shared) == 7460 and len(shared & clauses.keys()) == 1445,
          'Unexpected source rows for leaf 277')
    for k, line in enumerate(body.splitlines(), 1):
        if k in shared:
            lits = list(map(int, line.split()[:-1]))
            check(k not in clauses or clauses[k] == lits, f'Row mismatch at {k}')
            clauses[k] = lits
    check(len(clauses) == 20922, 'Wrong size of the partial formula')

    earlier = {int(p.stem[5:]) for p in (TESTS / 'audit-triangulos/units').glob('leaf_*.lrat')}
    remaining = set(leaves) - earlier - set(used) - {277}
    cubes = {}
    with (TESTS / 'audit-277/pendientes.csv').open(newline='') as f:
        for row in csv.DictReader(f):
            i = int(row['hoja'])
            check(i in remaining and i not in cubes, f'Unexpected pending leaf {i}')
            cube = list(map(int, row['unidades'].split()))
            check(cube == leaves[i]['lits'] and row['sha256_cnf'] == leaves[i]['cnf_sha256'],
                  f'Cube mismatch at leaf {i}')
            cubes[i] = cube
    check(len(cubes) == 172 and cubes.keys() == remaining, 'Wrong pending leaf set')
    return clauses, cubes


def verify(combined, models):
    clauses, cubes = instance(combined)
    variables = sorted({abs(x) for c in (*clauses.values(), *cubes.values()) for x in c})
    check(len(variables) == 9925 and variables[0] > 0, 'Wrong variable set')
    seen = set()
    with gzip.open(models, 'rt', encoding='ascii') as f:
        for line in f:
            ident, word = line.split()
            i, bits = int(ident), int(word, 16)
            check(i in cubes and i not in seen, f'Unexpected model for leaf {i}')
            check(0 <= bits < 1 << len(variables), f'Bad bit vector for leaf {i}')
            model = {v if (bits >> j) & 1 else -v for j, v in enumerate(variables)}
            check(all(x in model for x in cubes[i]), f'Bad cube at leaf {i}')
            for k, clause in clauses.items():
                if model.isdisjoint(clause):
                    raise ValueError(f'Bad clause {k} at leaf {i}')
            seen.add(i)
    check(seen == cubes.keys(), 'Missing model')
    print(len(seen), 'modelos sobre', len(clauses), 'cláusulas parciales,',
          len(variables), 'variables y', sum(map(len, cubes.values())), 'unidades comprobadas')


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('combined', type=Path)
    parser.add_argument('models', type=Path, nargs='?', default=TESTS / 'audit-277/modelos.txt.gz')
    args = parser.parse_args()
    verify(args.combined, args.models)

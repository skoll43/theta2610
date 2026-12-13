#!/usr/bin/env python3
"""Verify the 173 small-model witnesses against the exact union of source rows.
These witnesses are unrelated to satisfiability of the full formula.
"""
import csv
import gzip
from pathlib import Path
import sys


def check(ok, message):
    if not ok:
        raise ValueError(message)


def main(rows_file):
    tests = Path(__file__).resolve().parent
    clauses = {}
    for row in rows_file.read_text().splitlines():
        k, *lits = map(int, row.split())
        check(k not in clauses and k > 0, 'bad row ID')
        clauses[k] = lits
    check(len(clauses) == 14907, 'wrong number of clauses')
    with (tests / 'audit-lrat/pendientes.csv').open(newline='') as f:
        pending = list(csv.DictReader(f))
    cubes = {int(p['hoja']): list(map(int, p['unidades'].split())) for p in pending}
    check(len(pending) == len(cubes) == 173, 'bad leaf list')
    variables = sorted({abs(x) for r in (*clauses.values(), *cubes.values()) for x in r})
    check(variables[0] > 0 and len(variables) == 6437, 'wrong variable set')
    seen = set()
    with gzip.open(tests / 'audit-reduccion/modelos.txt.gz', 'rt') as f:
        for line in f:
            ident, word = line.split()
            i, bits = int(ident), int(word, 16)
            check(i in cubes and i not in seen, 'unknown or duplicate leaf')
            check(0 <= bits < 1 << len(variables), 'bad bit vector')
            model = {v if (bits >> j) & 1 else -v for j,v in enumerate(variables)}
            check(all(x in model for x in cubes[i]), f'bad cube at {i}')
            for k, c in clauses.items():
                if model.isdisjoint(c):
                    raise ValueError(f'bad clause {k} at leaf {i}')
            seen.add(i)
    check(seen == cubes.keys(), 'missing model')
    print(len(seen), 'modelos sobre', len(clauses), 'cláusulas parciales y',
          sum(map(len,cubes.values())), 'unidades comprobadas')


if __name__ == '__main__':
    main(Path(sys.argv[1]))

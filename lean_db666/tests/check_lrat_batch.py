#!/usr/bin/env python3
"""Regenerate the Lean inputs and replay the 39 selected LRAT files.

Uses only the packaged certificates. The two older unit proofs and the
37 new traces are checked on their original full leaf formulas.
"""
import argparse
import csv
from hashlib import sha256
from pathlib import Path
from tempfile import TemporaryDirectory

from rot1_emit import source
from rot1_lrat import inputs, check_file, leaf_parts, read_core, render
from check_rot1_manifest import check, TESTS

OLD = TESTS / 'audit-triangulos/units'
NEW = TESTS / 'rot1-lrat'
PAIR = [17, 227]
SHORT = [230, 216, 225, 74, 75, 65]


def names(folder):
    return {int(p.stem[5:]) for p in folder.glob('leaf_*.lrat')}


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('combined', type=Path)
    ap.add_argument('--pending', type=Path, help='write remaining historical manifest records')
    args = ap.parse_args()
    body, base, rows = inputs(args.combined)
    lines = [b''] + body.splitlines()
    previous = names(OLD)
    with (TESTS / 'audit-triangulos/pendientes.csv').open() as f:
        order = [int(r['hoja']) for r in csv.DictReader(f)]
    selected = set(order[:37])
    check(set(order) == set(rows) - previous and len(order) == 210, 'Previous partition mismatch')
    check(names(NEW) == selected and len(selected) == 37, 'Unexpected new certificates')
    check(set(PAIR) <= previous and set(SHORT) <= selected, 'Bad grouping')
    groups = [('LPair', OLD, PAIR), ('LShort', NEW, SHORT)]
    groups += [(f'L{i}', NEW, [i]) for i in sorted(selected-set(SHORT))]
    used, prefixes, totals = set(), {}, [0]*4
    for module, folder, ids in groups:
        data = source(ids, folder, rows, base, lines)
        actual = (TESTS.parent / 'Continuous' / f'{module}.lean').read_text()
        check(data == actual, f'Lean input mismatch in {module}')
        for i in ids:
            row = rows[i]
            head, units = leaf_parts(row, base, body, prefixes)
            proof = folder / f'leaf_{i}.lrat'
            needed, steps = read_core(proof, row['cnf_clauses'])
            check(render(steps) == proof.read_bytes(), f'Unexpected changes on projection for {i}')
            table = [j for j in needed if j <= base['clauses']]
            used.update(table)
            count = len(steps)
            hints = sum(len(h) for _, _, h in steps)
            if i in selected:
                for k, amount in enumerate([len(table), count, hints, proof.stat().st_size]):
                    totals[k] += amount
            with TemporaryDirectory(prefix='rot1-leaf-') as tmp:
                cnf = Path(tmp) / 'leaf.cnf'
                cnf.write_bytes(head + body + units)
                check(sha256(cnf.read_bytes()).hexdigest() == row['cnf_sha256'], 'CNF changed')
                check_file(cnf, proof, row['cnf_clauses'], count)
            print(f'{i:3} VERIFIED UNSAT · {len(table)} input clauses · {count} RUP · '
                  f'{hints} hints · {sha256(proof.read_bytes()).hexdigest()}', flush=True)
    left = [i for i in order if i not in selected]
    check(len(left) == 173, 'Wrong remainder')
    print(f'Checked {len(groups)} generated modules, 37 new proofs and 2 earlier proofs.')
    print('New references, steps, hints, bytes', *totals)
    print(f'Unique source positions across 39 proofs {len(used)}, '
          f'including {sum(j > 484781 for j in used)} T clauses.')
    print('Remaining historical steps and bytes',
          sum(rows[i]['lrat_steps'] for i in left), sum(rows[i]['lrat_bytes'] for i in left))
    if args.pending:
        with args.pending.open('w', newline='') as f:
            writer = csv.writer(f)
            writer.writerow(['hoja','profundidad','unidades','bytes_lrat_historico',
                             'pasos_lrat_historico','sha256_cnf','sha256_lrat_historico'])
            for i in left:
                r = rows[i]
                writer.writerow([i,r['depth'],' '.join(map(str, r['lits'])),r['lrat_bytes'],
                                 r['lrat_steps'],r['cnf_sha256'],r['lrat_sha256']])


if __name__ == '__main__':
    main()

#!/usr/bin/env python3
"""Export the 64 cubes, their overlap and a routing of the 171 original leaves."""
import argparse
import csv
from hashlib import sha256
import json
from pathlib import Path

from rot1_lrat import check, inputs, TESTS

SPLITS = {84: 67, 246: 4}


def join(values):
    return ' '.join(map(str, values))


def write_csv(path, header, rows):
    with path.open('w', newline='') as f:
        w = csv.writer(f, lineterminator='\n')
        w.writerow(header)
        w.writerows(rows)


def catalogue(dest, terms, leaves):
    variables = sorted({abs(l) for c in leaves.values() for l in c})
    check(len(variables) == 23 and len(terms) == 64 and len(leaves) == 171, 'Size')
    full = (1 << (1 << len(variables))) - 1
    lit = {}
    for i, v in enumerate(variables):
        lit[-v] = full // ((1 << (1 << i)) + 1)
        lit[v] = full ^ lit[-v]

    def bits(c):
        mask = full
        for x in c:
            mask &= lit[x]
        return mask

    region = 0
    for c in leaves.values():
        part = bits(c)
        check(part and not part & region, 'Original cubes must be disjoint')
        region |= part
    union = multiple = 0
    for c in terms:
        part = bits(c)
        multiple |= union & part
        union |= part
    check(region == union, 'The truth tables differ')
    print('variables', len(variables), 'assignments', full.bit_count(),
          'inside', union.bit_count(), 'multiple', multiple.bit_count())

    cubes = {i: set(c) for i, c in enumerate(terms, 1)}
    rows, routing = [], []
    for i, c in cubes.items():
        whole = [j for j, d in leaves.items() if c <= d]
        other = [j for j, d in leaves.items() if not c <= d and not c & {-x for x in d}]
        rows.append([i, join(terms[i-1]), len(whole), join(whole), join(other)])
    for j, d in leaves.items():
        whole = [i for i, c in cubes.items() if c <= d]
        check(bool(whole) == (j not in SPLITS), f'Unexpected split for {j}')
        if whole:
            routing.append([j, '', whole[0]])
        else:
            v = SPLITS[j]
            check(v not in d and -v not in d, 'Repeated variable')
            for l in (v, -v):
                i = next(i for i, c in cubes.items() if c <= d | {l})
                routing.append([j, l, i])
                print('split', j, 'literal', l, 'block', i)
    check({r[2] for r in routing} == set(cubes), 'Unused block')
    write_csv(dest/'bloques.csv',
              ['bloque', 'unidades', 'cantidad_enteras', 'hojas_enteras', 'hojas_parciales'], rows)
    write_csv(dest/'asignacion.csv', ['hoja', 'literal_adicional', 'bloque'], routing)
    (dest/'bloques.cubes').write_text(''.join(f'a {join(c)} 0\n' for c in terms))
    print('blocks', len(cubes), 'whole', len(leaves)-len(SPLITS), 'split', len(SPLITS),
          'branches', len(routing))


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('dest', type=Path)
    p.add_argument('--combined', type=Path, default=Path('.lake/d2/rot1-with-cuts.cnf'))
    p.add_argument('--block', type=int, help='Also emit the DIMACS file for this block, from 1 to 64')
    p.add_argument('--incremental', action='store_true', help='Include the verified base in a full INCCNF file')
    args = p.parse_args()
    args.dest.mkdir(parents=True, exist_ok=True)
    body, base, rows = inputs(args.combined)
    terms, _ = json.loads((TESTS/'blocks-64/picked.json').read_text())
    with (TESTS/'audit-23/pendientes.csv').open(newline='') as f:
        leaves = {}
        for r in csv.DictReader(f):
            j = int(r['hoja'])
            units = list(map(int, r['unidades'].split()))
            check(units == rows[j]['lits'] and j not in leaves, 'Unexpected leaf')
            leaves[j] = set(units)
    catalogue(args.dest, terms, dict(sorted(leaves.items())))
    if args.incremental:
        cubes = (args.dest/'bloques.cubes').read_bytes()
        (args.dest/'rot1-64.icnf').write_bytes(b'p inccnf\n' + body + cubes)
    if args.block is not None:
        check(1 <= args.block <= len(terms), 'Block number out of range')
        c = terms[args.block-1]
        raw = f"p cnf {base['vars']} {base['clauses']+len(c)}\n".encode() + body
        raw += b''.join(f'{x} 0\n'.encode() for x in c)
        (args.dest/f'block_{args.block}.cnf').write_bytes(raw)
        print('block', args.block, 'CNF', sha256(raw).hexdigest())


if __name__ == '__main__':
    main()

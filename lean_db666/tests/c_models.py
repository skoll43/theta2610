#!/usr/bin/env python3
"""Check partial models for the 169 leaves and 63 blocks left after block 26.

Run python3 -B tests/c_models.py .lake/d2/rot1-with-cuts.cnf to verify with
the standard library. Add --solver cadical to regenerate the gzip archive.
Each line stores a leaf ID and a hexadecimal word. Bit zero corresponds to
the smallest variable ID in the union of shared rows and remaining cubes.
A witness covers only this subformula, never the full 604230-row instance.
"""
import argparse
import csv
import gzip
from hashlib import sha256
from pathlib import Path
import subprocess
import sys

from b_pair import LEAVES, PROOF_HASH, SOURCE
from rot1_emit import remap
from rot1_lrat import TESTS, check, inputs
import w_models


DIRECTORY = TESTS / 'audit-26'
PREVIOUS = TESTS / 'audit-23/pendientes.csv'
BLOCKS = TESTS / 'blocks-64/bloques.csv'
BLOCKS_HASH = '73d25ab0ccf238d1238185b866ef17999821dc5a487fe8d9e2677c2e63ea8be9'


def instance(combined, pending=DIRECTORY / 'pendientes.csv'):
    clauses, cubes = w_models.instance(combined, PREVIOUS)
    body, base, leaves = inputs(combined)
    proof = TESTS / 'blocks-64/pair.lrat'
    check(sha256(proof.read_bytes()).hexdigest() == PROOF_HASH, 'Unexpected block LRAT')
    check(SOURCE == [-19, 96, -28, 5, -14] and base['clauses'] == 604230,
          'Unexpected block assumptions or base size')
    # remap returns only base rows. None of the five assumptions is shared.
    record = {'cnf_clauses': base['clauses'] + len(SOURCE), 'lits': SOURCE}
    table, _ = remap(record, proof, base['clauses'], [b''] + body.splitlines())
    common = set(clauses) & dict(table).keys()
    check(len(table) == 17330 and len(common) == 6787, 'Unexpected premise counts')
    for k, clause in table:
        check(k not in clauses or clauses[k] == clause, f'Row mismatch at {k}')
        clauses[k] = clause
    check(len(clauses) == 41689, 'Wrong number of shared rows')
    # Match the published CSV byte for byte, including its original row order.
    previous = PREVIOUS.read_bytes().splitlines(keepends=True)
    expected = b''.join(row for row in previous if not row.startswith((b'97,', b'117,')))
    check(LEAVES == (97, 117) and pending.read_bytes() == expected,
          'Pending CSV differs from the previous list minus leaves 97 and 117')
    for i in LEAVES:
        check(cubes.pop(i) == leaves[i]['lits'] and set(SOURCE) <= set(leaves[i]['lits']),
              f'Wrong block leaf {i}')
    check(len(cubes) == 169 and sum(map(len, cubes.values())) == 1886,
          'Unexpected remaining cubes')
    return clauses, cubes


def blocks():
    check(sha256(BLOCKS.read_bytes()).hexdigest() == BLOCKS_HASH, 'Unexpected block list')
    with BLOCKS.open(newline='') as f:
        result = {int(r['bloque']): set(map(int, r['unidades'].split()))
                  for r in csv.DictReader(f)}
    check(set(result) == set(range(1, 65)) and set(SOURCE) <= result.pop(26),
          'Wrong set of blocks')
    return result


def generate(solver, clauses, cubes, variables):
    """Run one single-threaded solver process per leaf, sequentially."""
    index = {v: j for j, v in enumerate(variables, 1)}

    def encode(c):
        return (' '.join(str(index[x] if x > 0 else -index[-x]) for x in c) + ' 0\n').encode()

    rows = b''.join(encode(clauses[k]) for k in sorted(clauses))
    lines = []
    for n, (i, cube) in enumerate(sorted(cubes.items()), 1):
        header = f'p cnf {len(index)} {len(clauses) + len(cube)}\n'.encode()
        data = header + rows + b''.join(encode([x]) for x in cube)
        run = subprocess.run([solver, '-q'], input=data, stdout=subprocess.PIPE)
        check(run.returncode != 20, f'Solver reported UNSAT at leaf {i}')
        check(run.returncode == 10 and b's SATISFIABLE' in run.stdout.splitlines(),
              f'No model returned at leaf {i}')
        word = bytearray((len(index) + 7) // 8)
        for line in run.stdout.splitlines():
            if line.startswith(b'v '):
                for x in map(int, line.split()[1:]):
                    check(abs(x) <= len(index), f'Unknown variable at leaf {i}')
                    if x > 0:
                        word[(x-1) // 8] |= 1 << ((x-1) % 8)
        bits = int.from_bytes(word, 'little')
        lines.append(f'{i} {bits:x}\n')
        if n % 25 == 0 or n == len(cubes):
            print(f'{n}/{len(cubes)} candidatos', file=sys.stderr, flush=True)
    return gzip.compress(''.join(lines).encode('ascii'), compresslevel=9, mtime=0)


def verify(archive, clauses, cubes, variables):
    remaining = blocks()
    seen = set()
    witnessed = set()
    for line in gzip.decompress(archive).decode('ascii').splitlines():
        ident, word = line.split()
        i, bits = int(ident), int(word, 16)
        check(i in cubes and i not in seen, f'Unexpected model for leaf {i}')
        check(0 <= bits < 1 << len(variables), f'Bad bit vector for leaf {i}')
        model = {v if (bits >> j) & 1 else -v for j, v in enumerate(variables)}
        check(all(x in model for x in cubes[i]), f'Bad cube at leaf {i}')
        for k, clause in clauses.items():
            if model.isdisjoint(clause):
                raise ValueError(f'Bad clause {k} at leaf {i}')
        # Witness the block by a complete leaf that entails the block units.
        units = set(cubes[i])
        witnessed.update(j for j, block in remaining.items() if block <= units and block <= model)
        seen.add(i)
    check(seen == cubes.keys(), 'Missing leaf model')
    check(witnessed == remaining.keys(), 'Missing block model')
    print('Unión de premisas por índice. 31 146 + 17 330 − 6 787 = 41 689.')
    print(f'{len(seen)} hojas con modelo parcial sobre {len(clauses)} cláusulas, '
          f'{len(variables)} variables y {sum(map(len, cubes.values()))} unidades comprobadas.')
    print(f'{len(witnessed)} bloques con modelo parcial tomado de una hoja íntegra. Se excluye el 26.')
    print('El cotejo solo cubre esta subfórmula. No decide la satisfacibilidad de las '
          'fórmulas completas ni la existencia del dibujo.')


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('combined', type=Path)
    parser.add_argument('directory', type=Path, nargs='?', default=DIRECTORY)
    parser.add_argument('--solver', help='regenerate witnesses with this CaDiCaL executable')
    args = parser.parse_args()
    clauses, cubes = instance(args.combined, args.directory / 'pendientes.csv')
    variables = sorted({abs(x) for c in (*clauses.values(), *cubes.values()) for x in c})
    check(len(variables) == 20550 and variables[0] > 0, 'Wrong variable set')
    filename = args.directory / 'modelos.txt.gz'
    archive = generate(args.solver, clauses, cubes, variables) if args.solver else filename.read_bytes()
    verify(archive, clauses, cubes, variables)
    if args.solver:
        filename.write_bytes(archive)


if __name__ == '__main__':
    main()

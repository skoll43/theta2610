#!/usr/bin/env python3
"""Check the 171 cubes on the union of source rows of 41 local refutations.

Each bit vector assigns the sorted variable IDs of the partial formula and all
remaining cube units, starting at bit zero. The witnesses do not establish
satisfiability of any full leaf formula. Verification needs no SAT solver.
"""
import argparse
import gzip
from pathlib import Path

import q_models
from rot1_lrat import TESTS, check, inputs, read_core, render


def instance(combined, pending):
    clauses, cubes = q_models.instance(combined)
    body, base, leaves = inputs(combined)
    proof = TESTS / 'piloto-23/leaf_23.lrat'
    ids, steps = read_core(proof, leaves[23]['cnf_clauses'])
    check(proof.read_bytes() == render(steps), 'Expected trimmed LRAT for leaf 23')
    # Exclude the seven local assumptions of leaf 23 from the shared formula.
    shared = {k for k in ids if k <= base['clauses']}
    check(len(shared) == 14202 and len(shared & clauses.keys()) == 3978,
          'Unexpected source rows for leaf 23')
    for k, line in enumerate(body.splitlines(), 1):
        if k in shared:
            lits = list(map(int, line.split()[:-1]))
            check(k not in clauses or clauses[k] == lits, f'Row mismatch at {k}')
            clauses[k] = lits
    check(len(clauses) == 31146, 'Wrong size of the partial formula')

    # q_models has checked the older list against the manifest. Require the
    # same CSV after removing exactly the record for leaf 23, including CRLF.
    previous = (TESTS / 'audit-277/pendientes.csv').read_bytes().splitlines(keepends=True)
    expected = [row for row in previous if not row.startswith(b'23,')]
    check(len(expected) == 172 and pending.read_bytes() == b''.join(expected),
          'Pending CSV differs from the previous list minus leaf 23')
    check(cubes.pop(23) == leaves[23]['lits'] and len(cubes) == 171, 'Wrong pending leaf set')
    return clauses, cubes


def verify(combined, directory):
    clauses, cubes = instance(combined, directory / 'pendientes.csv')
    variables = sorted({abs(x) for c in (*clauses.values(), *cubes.values()) for x in c})
    check(len(variables) == 15841 and variables[0] > 0, 'Wrong variable set')
    seen = set()
    with gzip.open(directory / 'modelos.txt.gz', 'rt', encoding='ascii') as f:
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
    parser.add_argument('directory', type=Path, nargs='?', default=TESTS / 'audit-23')
    args = parser.parse_args()
    verify(args.combined, args.directory)

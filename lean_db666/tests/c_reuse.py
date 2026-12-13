#!/usr/bin/env python3
"""Reuse positive-hint LRAT certificates for Θ(2,6,10) rot1. See Reuse.md."""

import argparse
from dataclasses import dataclass
from hashlib import sha256
import io
import json
import os
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

from b_pair import BLOCK_HASH, PROOF_HASH, SOURCE
from check_rot1_manifest import TESTS, check, header
from q_share import ordered
from rot1_lrat import CHECKER, inputs, render, write_preserving


# SHA-256 of the concatenated binary SHA-256 digests of the 64 DIMACS
# formulas, in block order. Computed independently from bloques.csv.
BLOCK_DIGESTS = '5e456a8fb3ae0293d98739bd329efb2399083db75c03377fd7c5b4289d3ece49'
PAIR = TESTS / 'blocks-64/pair.lrat'
COMBINED = TESTS.parent / '.lake/d2/rot1-with-cuts.cnf'


def units(lits):
    return b''.join(f'{x} 0\n'.encode() for x in lits)


@dataclass(frozen=True)
class Cube:
    name: str
    lits: tuple
    digest: str


class Catalogue:
    """Authenticate the base and each ordered tuple of assumptions."""
    def __init__(self, combined):
        self.body, base, leaves = inputs(combined)
        self.n, self.variables = base['clauses'], base['vars']
        self.prefix = {}
        self.leaves = {i: self.cube(f'leaf_{i}', row['lits'], row['cnf_sha256'])
                       for i, row in sorted(leaves.items())}
        terms, _ = json.loads((TESTS / 'blocks-64/picked.json').read_bytes())
        self.blocks = {i: self.cube(f'block_{i}', term) for i, term in enumerate(terms, 1)}
        packed = b''.join(bytes.fromhex(c.digest) for c in self.blocks.values())
        check(len(terms) == 64 and sha256(packed).hexdigest() == BLOCK_DIGESTS,
              'Las huellas de las 64 fórmulas difieren')
        self.pair = self.cube('pair', SOURCE, BLOCK_HASH)

    def cube(self, name, lits, expected=None):
        check(all(type(x) is int and 0 < abs(x) <= 1938 for x in lits),
              f'Literal primario inválido en {name}')
        check(len(set(map(abs, lits))) == len(lits), f'Variable repetida en {name}')
        count = self.n + len(lits)
        if count not in self.prefix:
            pre = sha256(header(self.variables, count))
            pre.update(self.body)
            self.prefix[count] = pre
        digest = self.prefix[count].copy()
        digest.update(units(lits))
        value = digest.hexdigest()
        check(expected is None or expected == value, f'CNF incorrecta para {name}')
        return Cube(name, tuple(lits), value)

    def named(self, name):
        if name == 'pair':
            return self.pair
        for table in (self.blocks, self.leaves):
            for c in table.values():
                if c.name == name:
                    return c
        raise ValueError(f'Cubo desconocido {name}')

    def verify(self, folder, cube, proof, adds, dels=0):
        """Check exactly the bytes whose hashes we report, one CNF at a time."""
        count = self.n + len(cube.lits)
        cnf = folder / 'check.cnf'
        with cnf.open('wb') as stream:
            stream.write(header(self.variables, count))
            stream.write(self.body)
            stream.write(units(cube.lits))
        check(sha256(cnf.read_bytes()).hexdigest() == cube.digest, f'CNF alterada en {cube.name}')
        path = folder / 'check.lrat'
        path.write_bytes(proof)
        proc = subprocess.run([CHECKER, cnf, path], capture_output=True, text=True,
                              env=dict(os.environ, LEAN_NUM_THREADS='1'))
        expected = (f'VERIFIED UNSAT: {count} clauses, {adds+dels} LRAT steps '
                    f'({adds} add, {dels} del)')
        check(proc.returncode == 0 and proc.stdout.strip() == expected,
              f'{cube.name} rechazado por lrat_check_fast · {proc.stdout} {proc.stderr}')
        digest = sha256(proof).hexdigest()
        print(cube.name, 'OK', f'adiciones={adds}', f'borrados={dels}', 'CNF', cube.digest,
              'LRAT', digest, flush=True)
        return digest


def trace(data, n):
    """Slice backwards from the final empty clause. Refuse RAT and ID reuse."""
    needed, steps = set(), []
    adds = dels = 0
    previous = None
    for row in reversed(data.splitlines()):
        fields = row.split()
        if not fields or fields[0] == b'c':
            continue
        check(len(fields) >= 3 and fields[-1] == b'0', 'Fila LRAT incompleta')
        if fields[1] == b'd':
            dels += 1
            continue
        values = list(map(int, fields))
        i = values[0]
        k = values.index(0, 1)
        check(k < len(values)-1 and i > n and (previous is None or i < previous),
              f'Identificador o separadores LRAT incorrectos en {i}')
        check((k == 1) == (previous is None), 'Se requiere una única cláusula vacía final')
        previous = i
        adds += 1
        hints = values[k+1:-1]
        check(all(0 < h < i for h in hints), f'Pista no positiva o adelantada en {i}')
        if k == 1 or i in needed:
            needed.discard(i)
            needed.update(hints)
            steps.append((i, values[1:k], hints))
    check(steps and all(i <= n for i in needed), 'Falta la refutación o una referencia')
    return adds, dels, needed, steps[::-1]


def slice_hints(body, n, source, used, steps):
    """Remove redundant propagations within a step, then drop dead steps again."""
    db = {}
    for i, row in enumerate(io.BytesIO(body), 1):
        if i in used:
            db[i] = tuple(dict.fromkeys(map(int, row.split()[:-1])))
    db.update((n+i, (lit,)) for i, lit in enumerate(source.lits, 1))
    shortened = []
    for i, clause, hints in steps:
        db[i] = tuple(dict.fromkeys(clause))
        if any(-x in db[i] for x in clause):
            reasons = []  # The negated clause alone gives a conflict.
        else:
            result = ordered(db, clause, hints)
            check(result is not None and result[1] <= set(clause), f'Propagación inválida en {i}')
            reasons = [j for j, _ in result[0]]
        shortened.append((i, clause, reasons))
    live = {shortened[-1][0]}
    core = []
    for i, clause, hints in reversed(shortened):
        if i in live:
            live.remove(i)
            live.update(hints)
            core.append((i, clause, hints))
    support = tuple(l for i, l in enumerate(source.lits, n+1) if i in live)
    return support, core[::-1]


def remap(n, source, dest, steps):
    """Keep base IDs. Translate units by signed literal and renumber all additions."""
    positions = {l: n+i for i, l in enumerate(dest.lits, 1)}
    mapping = {n+i: positions[l] for i, l in enumerate(source.lits, 1) if l in positions}
    for j, (i, clause, hints) in enumerate(steps, n + len(dest.lits) + 1):
        new = [h if h <= n else mapping[h] for h in hints]
        mapping[i] = j
        yield j, clause, new


def require_support(support, cube):
    missing = [x for x in support if x not in cube.lits]
    check(not missing, f'{cube.name} no contiene los literales requeridos {missing}')


def reuse(db, proof, source, targets, out, all_matches=False):
    adds, dels, used, steps = trace(proof, db.n + len(source.lits))
    with TemporaryDirectory(prefix='rot1-reuse-') as temp:
        tmp = Path(temp)
        db.verify(tmp, source, proof, adds, dels)
        support, core = slice_hints(db.body, db.n, source, used, steps)
        shared = db.cube('shared', support)
        matches = [c for group in (db.blocks, db.leaves) for c in group.values()
                   if set(support).issubset(c.lits)]
        print('Unidades usadas', list(support), 'de', len(source.lits), '·',
              f'adiciones={len(core)}', f'pistas={sum(len(h) for _, _, h in core)}')
        print('Destinos compatibles', *(c.name for c in matches))
        selected = [shared] + list(dict.fromkeys(matches if all_matches else targets))
        for cube in selected:
            require_support(support, cube)
        results = {}
        for cube in selected:
            data = render(remap(db.n, source, cube, core))
            digest = db.verify(tmp, cube, data, len(core))
            results[cube.name] = digest
            (tmp / (cube.name + '.lrat')).write_bytes(data)
        # No destination proof is published unless every replay succeeded.
        out.mkdir(parents=True, exist_ok=True)
        for name in results:
            path = name + '.lrat'
            write_preserving(out / path, (tmp / path).read_bytes())
        write_preserving(out / 'shared.lits', (' '.join(map(str, support)) + '\n').encode())
        return support, results


def regressions(db):
    with TemporaryDirectory(prefix='rot1-tests-') as directory:
        root = Path(directory)
        proof = PAIR.read_bytes()
        check(sha256(proof).hexdigest() == PROOF_HASH, 'pair.lrat ha cambiado')
        targets = [db.blocks[26], db.leaves[97], db.leaves[117]]
        support, results = reuse(db, proof, db.pair, targets, root / 'pair')
        check(support == tuple(SOURCE) and results == {
            'shared': PROOF_HASH,
            'block_26': 'c461ee67b8fad9f79392b3c9287033a27a556cb0ff6f07f234dc9557f816095a',
            'leaf_97': 'd8c3b288b8be5c914a77ccf6abc1b1dd70dae04a47f720bb4cf7d1389dd5e021',
            'leaf_117': 'f76667d13f5f142e5e1b206a8a11837933aa3265135615abec09311ca6866c3a',
        }, 'Diferencia frente a la referencia de b_pair.py')
        # Start again at the larger block. Its unit order differs from the
        # original five-sign cube, yet both projected leaves must be identical.
        block = (root / 'pair/block_26.lrat').read_bytes()
        support, again = reuse(db, block, targets[0], targets[1:], root / 'again')
        check(set(support) == set(SOURCE) and all(again[c.name] == results[c.name]
              for c in targets[1:]), 'La normalización del bloque cambió las hojas')
        source = db.leaves[290]
        proof = (TESTS / 'audit-triangulos/units/leaf_290.lrat').read_bytes()
        support, results = reuse(db, proof, source, [], root / 'units', True)
        check(support == (15, -20) and len(results) == 27 and 'leaf_139' in results,
              'Cobertura incorrecta de la hoja 290')
        # Add a dead step, its deletion and a redundant propagation of +87.
        # The reduced proof must stay unchanged, even with a reordered target.
        padded = (b'604242 19 0 604231 0\n604242 d 604242 0\n'
                  b'604243 0 604232 604239 604241 26487 26482 0\n')
        _, reduced = reuse(db, padded, source, [db.cube('target', [-20, 15])], root / 'pad')
        check(reduced['shared'] == results['shared'], 'Quedaron hipótesis redundantes')
        for lits in ((15,), (15, 20)):
            try:
                reuse(db, proof, source, [db.cube('destino', lits)], root / 'rejected')
            except ValueError as exc:
                check(str(exc).endswith('requeridos [-20]') and not (root / 'rejected').exists(),
                      f'Rechazo inesperado · {exc}')
                print('Rechazo esperado', list(lits), '·', exc)
            else:
                raise ValueError('Se aceptó un destino sin −20')
        print('OK · pareja, 26 hojas por propagación y dos rechazos')


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('proof', type=Path, nargs='?')
    parser.add_argument('--combined', type=Path, default=COMBINED)
    parser.add_argument('--out', type=Path)
    parser.add_argument('--self-test', action='store_true')
    group = parser.add_mutually_exclusive_group()
    group.add_argument('--source', help='pair, block_N o leaf_N')
    group.add_argument('--source-lits', nargs='*', type=int, help='Unidades ordenadas del origen')
    parser.add_argument('--blocks', nargs='+', type=int, default=[])
    parser.add_argument('--leaves', nargs='+', type=int, default=[])
    parser.add_argument('--target-lits', nargs='*', type=int, help='Un destino adicional')
    parser.add_argument('--all', action='store_true', help='Todos los bloques y hojas compatibles')
    args = parser.parse_args()
    explicit = args.blocks or args.leaves or args.target_lits is not None
    if args.self_test:
        if (args.proof or args.out or args.source or args.source_lits is not None
                or explicit or args.all):
            parser.error('--self-test solo admite --combined')
        return regressions(Catalogue(args.combined))
    if not (args.proof and args.out and (args.source or args.source_lits is not None)):
        parser.error('Indica prueba, --out y --source o --source-lits')
    if explicit and args.all:
        parser.error('--all no permite destinos explícitos')
    db = Catalogue(args.combined)
    src = db.named(args.source) if args.source else db.cube('source', args.source_lits)
    targets = [db.named(f'block_{i}') for i in args.blocks]
    targets += [db.named(f'leaf_{i}') for i in args.leaves]
    if args.target_lits is not None:
        targets.append(db.cube('target', args.target_lits))
    reuse(db, args.proof.read_bytes(), src, targets, args.out, args.all)


if __name__ == '__main__':
    try:
        main()
    except (ValueError, OSError) as error:
        raise SystemExit(f'Error · {error}') from error

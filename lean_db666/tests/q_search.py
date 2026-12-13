#!/usr/bin/env python3
"""Replay the CaDiCaL 2.1.2 core search for Θ(2,6,10) rot1, leaf 277.

From the Lean project root:
python3 -B tests/q_search.py .lake/d2/rot1-with-cuts.cnf OUTPUT_DIR --solver PATH_TO_CADICAL
Requires the tests/rot1_lrat.py helpers and the native lrat_check_fast.
"""
import argparse
from collections import Counter
from hashlib import sha256
import os
from pathlib import Path
import random
import subprocess
import sys
import tempfile

sys.path.insert(0,str(Path.cwd()/'tests'))
from rot1_lrat import inputs, leaf_parts, check_file, check, render, project, score

R = [0, 1, 2, 3, 4, 7, 8, 10, 12, 23]
S = ['-P1','-P3','--unsat','--plain','--no-elim','--no-stabilize',
     '--no-minimize','--chrono=0 --no-otfs','--no-vivify','--no-probe',
     '-P2 --no-elim','-P3 --no-compact','--elimint=10 --elimrounds=6',
     '-P2 --elimrounds=6 --elimboundmax=2','--no-stabilize --no-elim',
     '--stabilizeonly','--no-restart','','--no-probe --no-stabilize --no-shrink',
     '-P4 --unsat','--no-compact --no-stabilize']
W = ['--no-stabilize --no-elim', '--no-stabilize --no-elim --chrono=0',
     '--no-stabilize --no-elim --no-shrink', '--plain --no-stabilize',
     '--no-stabilize --no-elim --phase=false', '--no-stabilize --no-elim --no-vivify',
     '--no-stabilize --no-elim --no-probe','--no-stabilize --no-elim --no-compact']
HASH = {
    'first':'e44702dfa1e9f1ff59e6ae06d90254b6d82615c9a3855a2efc2ca5c84c929c97',
    'r23':'9ab522711f7810b8f753cc279b216954ee6b2f97918023f5827f84dcf35223d4',
    's98':'34cd9a8516069998c823d1e37c88d171112aab8f263dc08d6f09de89aa89f9db',
    'w7':'6b3a75a3ca1e40650e63fb02db37cf5987a63c5b19462f31983ffab70c00c7f7',
}


def trim(file, limit):
    """Scan in reverse to retain only the ancestors of the final empty clause."""
    need, kept = set(), []
    for line in reversed(file.read_bytes().splitlines()):
        first, rest = line.split(b' ', 1)
        if rest.startswith(b'd '):
            continue
        i = int(first)
        if not kept:
            if not rest.startswith(b'0 '):
                continue
        elif i not in need:
            continue
        need.discard(i)
        row = list(map(int,rest.split()))
        k = row.index(0)
        hints = row[k+1:-1]
        check(row[-1] == 0 and all(0 < h < i for h in hints), 'Not an ordered RUP proof')
        kept.append((i,row[:k],hints))
        need.update(hints)
    check(kept and all(i <= limit for i in need),'Broken hint chain')
    return sorted(need),kept[::-1]


def cost(pair):
    ids, steps = pair
    return score(pair) + len(ids) + 3*len(steps)


def replay(args, tmp):
    body, base, rows = inputs(args.combined)
    row = rows[277]
    head, units = leaf_parts(row, base, body, {})
    n = row['cnf_clauses']
    original = tmp/'leaf_277.cnf'
    original.write_bytes(head + body + units)
    check(sha256(original.read_bytes()).hexdigest() == row['cnf_sha256'], 'Wrong leaf CNF')
    lines = [b''] + body.splitlines(keepends=True) + units.splitlines(keepends=True)
    args.out.mkdir(parents=True,exist_ok=True)

    def solve(label, subset=None, opts=''):
        if subset is None:
            cnf, subset = original, range(1,n+1)
            flags = ['-q','-n','--lrat','--no-binary']
        else:
            cnf = tmp/'subset.cnf'
            flags = ['--lrat','--no-binary','-n','-q',*opts.split()]
            cnf.write_bytes(f'p cnf 103139 {len(subset)}\n'.encode()+
                            b''.join(lines[i] for i in subset))
        raw = tmp/'raw.lrat'
        proc = subprocess.run([args.solver,*flags,cnf,raw],capture_output=True)
        check(proc.returncode == 20 and b's UNSATISFIABLE' in proc.stdout, f'CaDiCaL failure at {label}')
        pair = project(trim(raw,len(subset)),subset,n)
        print(label, len(pair[0]), len(pair[1]), score(pair), cost(pair), opts, flush=True)
        if label in HASH:
            data = render(pair[1])
            ident = sha256(data).hexdigest()
            check(HASH[label] == ident, f'Unexpected hash at {label}: {ident}')
            out = args.out/label
            out.mkdir(exist_ok=True)
            proof = out/'leaf_277.lrat'
            proof.write_bytes(data)
            (out/'ids.txt').write_text('\n'.join(map(str,pair[0]))+'\n')
            check_file(original,proof,n,len(pair[1]))
            print('VERIFIED', label, ident, flush=True)
        return pair

    best = solve('first')
    # Failed r-series trials never update the input to another round.
    for k in R:
        sub = best[0].copy()
        if k % 5:
            random.Random(2770000+k).shuffle(sub)
        candidate = solve(f'r{k}',sub)
        check(score(candidate)<score(best),'Unexpected score')
        best = candidate
    # S always feeds the smaller or equal set of original premises forward.
    for i in range(99):
        sub = best[0].copy()
        if i:
            random.Random(73000+i).shuffle(sub)
        best = solve(f's{i}',sub,S[i%len(S)])
    if args.stop == 's98':
        return
    pool = best
    for i, opts in enumerate(W):
        sub = pool[0].copy()
        random.Random(132120+i).shuffle(sub)
        if i % 4 == 1:
            freq = Counter(j for _,_,h in best[1] for j in h)
            sub.sort(key=lambda j:-freq[j])
        if i % 4 == 2:
            sub.sort(key=lambda j:len(lines[j].split()))
        if i % 4 == 3:
            sub.sort(key=lambda j:j<=604230)
        pool = solve(f'w{i}',sub,opts)
        if cost(pool)<cost(best):
            best = pool


if __name__=='__main__':
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('combined',type=Path)
    ap.add_argument('out',type=Path)
    ap.add_argument('--solver',default='cadical')
    ap.add_argument('--stop',choices=['s98','w7'],default='w7')
    args=ap.parse_args()
    os.environ['LEAN_NUM_THREADS']='1'
    args.out.mkdir(parents=True,exist_ok=True)
    with tempfile.TemporaryDirectory(dir=args.out) as tmp:
        replay(args,Path(tmp))

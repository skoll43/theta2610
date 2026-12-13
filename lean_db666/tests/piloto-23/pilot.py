"""Pilot for rot1 leaf 23. Run from the project root with Python 3.12."""
import argparse
import os
import random
import subprocess
import sys
from pathlib import Path
from hashlib import sha256
sys.path.insert(0,str(Path.cwd()/'tests'))
from rot1_lrat import inputs, leaf_parts, check_file, check, render, project, score
from q_search import S, trim, cost


def main(args):
    args.out.mkdir(parents=True, exist_ok=True)
    body,base,rows=inputs(args.combined)
    row=rows[23]
    n=row['cnf_clauses']
    head,units=leaf_parts(row,base,body,{})
    original=args.out/'23.cnf'
    original.write_bytes(head+body+units)
    check(sha256(original.read_bytes()).hexdigest()==row['cnf_sha256'],'wrong original leaf')
    print('Leaf',n, row['cnf_sha256'],flush=True)
    lines=original.read_bytes().splitlines(keepends=True)
    def solve(tag,subset=None,opts=''):
        if subset is None:
            subset=range(1,n+1)
            flags=['-q','-n','--lrat','--no-binary']
            inp=original
            raw=args.out/'raw.lrat'
        else:
            flags=['--lrat','--no-binary','-n','-q',*opts.split()]
            inp=args.out/'small.cnf'; raw=args.out/'small.lrat'
            inp.write_bytes(f'p cnf 103139 {len(subset)}\n'.encode()+b''.join(lines[i] for i in subset))
        if tag!='first' or not args.reuse:
            run=subprocess.run([args.solver,*flags,inp,raw],capture_output=True)
            check(run.returncode==20 and b's UNSATISFIABLE' in run.stdout, f'bad solver at {tag}')
        pair=project(trim(raw,len(subset)),subset,n)
        ids,steps=pair
        ts=sum(484781<i<=604230 for i in ids)
        print(tag,len(ids),len(steps),sum(len(c) for _,c,h in steps),sum(len(h) for _,c,h in steps),score(pair),cost(pair),ts,opts,flush=True)
        return pair
    def verify(tag,pair):
        ids,steps=pair
        raw=render(steps)
        p=args.out/tag;p.mkdir(exist_ok=True)
        proof=p/'leaf_23.lrat'
        proof.write_bytes(raw)
        (p/'ids.txt').write_text(''.join(f'{v}\n' for v in ids))
        check_file(original,proof,n,len(steps))
        print('VERIFIED',tag,len(raw),sha256(raw).hexdigest(),flush=True)
    best=solve('first')
    verify('first',best)
    for k in range(40):
        sub=best[0].copy()
        if k%5:random.Random(230000+k).shuffle(sub)
        cur=solve(f'r{k}',sub)
        if score(cur)<score(best):
            best=cur
    verify('rbest',best)
    pool=best
    for i in range(99):
        sub=pool[0].copy()
        if i:random.Random(73000+i).shuffle(sub)
        pool=solve(f's{i}',sub,S[i%len(S)])
        if cost(pool)<cost(best):
            best=pool
        if i in [14,56,98]:
            verify(f's{i}',pool)
    verify('best',best)


if __name__=='__main__':
    ap=argparse.ArgumentParser()
    ap.add_argument('combined',type=Path)
    ap.add_argument('out',type=Path)
    ap.add_argument('--solver',default='cadical')
    ap.add_argument('--reuse',action='store_true')
    os.environ['LEAN_NUM_THREADS']='1'
    main(ap.parse_args())

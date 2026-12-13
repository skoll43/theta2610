"""Bounded transforms using the project's q_share with independent native checks.

Run from the project root after pilot.py.
"""
import sys
from pathlib import Path
from hashlib import sha256
import argparse
import time
sys.path.insert(0, str(Path.cwd()/'tests'))
import q_share as q
from rot1_lrat import CHECKER

def run(root,tag,rounds):
    cnf=root/'23.cnf'
    assert sha256(cnf.read_bytes()).hexdigest()=='cf9c961a3c280fe0beb39e2ae0cbacaa4b3328fae024c2f1407e999bd7c28631'
    source=root/tag/'leaf_23.lrat'
    n,db,steps=q.read(cnf,source)
    assert n==604237
    q.stats('original',db,steps)
    # q_share.read treats copies of a literal as one, mirroring scanClauseAux.
    # Never change the DIMACS fed to lrat_check_fast.
    assert all(len(set(c))==len(c) for c in db.values())
    steps=q.reslice(n,db,steps)
    q.stats('reslice',db,steps)
    for i in range(rounds):
        steps=q.inline(n,db,steps,reverse=i%2==0,limit=640)
        q.stats('inline',db,steps)
        steps=q.factor(n,db,steps)
        q.stats('factor',db,steps)
        print('elapsed CPU',time.process_time(),flush=True)
        if i==0 or i+1==rounds:
            q.write(root/tag/f'round{i+1}.lrat',cnf,n,db,steps,CHECKER)
    steps=q.shortcuts(n,db,steps)
    q.stats('shortcut',db,steps)
    steps=q.inline(n,db,steps,limit=640)
    q.stats('inline',db,steps)
    q.write(root/tag/'shared.lrat',cnf,n,db,steps,CHECKER)
    print('elapsed CPU',time.process_time(),flush=True)

if __name__=='__main__':
    ap=argparse.ArgumentParser()
    ap.add_argument('root',type=Path)
    ap.add_argument('--tag',default='s98')
    ap.add_argument('--rounds',default=2,type=int)
    args=ap.parse_args()
    run(args.root,args.tag,args.rounds)

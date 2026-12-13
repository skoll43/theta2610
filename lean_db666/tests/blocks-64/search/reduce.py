from base import *
def solve(a,b,rounds):
    d=Path(f'{a}-{b}')
    n,lits,cnf=formula((a,b),d)
    lines=cnf.read_bytes().splitlines(keepends=True)
    cur=best=trim(d/'first.lrat',n)
    inp=d/'small.cnf'
    raw=d/'small.lrat'
    top=None
    for k in range(rounds):
        sub=cur[0].copy()
        if k%5 or k>9:random.Random(9701170+k).shuffle(sub)
        inp.write_bytes(f'p cnf 103139 {len(sub)}\n'.encode()+b''.join(lines[i] for i in sub))
        flags=[] if k<5 else ['--no-stabilize','--no-elim'] if k%3==2 else ['--plain'] if k%3==1 else []
        p=subprocess.run([solver,'--lrat','--no-binary','-n','-q',*flags,inp,raw],capture_output=True)
        if p.returncode!=20:raise RuntimeError(p.stderr)
        cur=project(trim(raw,len(sub)),sub,n)
        stat(k,cur)
        if len(cur[0])<len(best[0]) and (cost(cur)<cost(best) or k<6):
            best=cur
            if k in (1,4) or k>=5:
                save(best,cnf,n,d/f'r{k}')
                top=k
    save(best,cnf,n,d/'best')
    print('best round',top,flush=True)
if __name__=='__main__': solve(*map(int,sys.argv[1:]))

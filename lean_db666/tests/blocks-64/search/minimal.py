from base import *
def minimal(path):
    source=path.parent/'block.cnf'
    n=int(source.open().readline().split()[-1])
    origin,steps=trim(path,n)
    assert render(steps)==path.read_bytes()
    unitIDs=[i for i in origin if i>604230]
    lines=source.read_bytes().splitlines(keepends=True)
    unit=[int(lines[i].split()[0]) for i in unitIDs]
    ids=covers(set(unit))
    m=604230+len(unitIDs)
    loc=path.parent/'minimal';loc.mkdir(exist_ok=True)
    cnf=loc/'block.cnf'
    cnf.write_bytes(f'p cnf 103139 {m}\n'.encode()+body+b''.join(lines[i] for i in unitIDs))
    print('support',unit,'covers',ids,'sha256',hashlib.sha256(cnf.read_bytes()).hexdigest(),flush=True)
    def f(i):
        if i<=604230:return i
        if i<=n:return 604231+unitIDs.index(i)
        return m+(i-n)
    pair=([f(i) for i in origin],[(f(i),c,[f(h) for h in hs]) for i,c,hs in steps])
    stat('minimal',pair);save(pair,cnf,m,loc/'final')
    db={k:list(map(int,lines[k].split()[:-1])) for k in origin}
    bad=[]
    for i,c,hs in steps:
        marks=set(-x for x in c)
        for j in hs:
            rem=[x for x in db[j] if -x not in marks]
            if not rem:break
            if len(rem)!=1:
                bad.append((i,j,rem))
                assert len(set(rem))==1
            marks.add(rem[0])
        else:raise AssertionError(i)
        db[i]=c
    print('strict filter failures',len(bad),bad[:8])
if __name__=='__main__':minimal(Path(sys.argv[1]))

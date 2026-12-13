"""Count and classify RUP premises of a leaf-23 LRAT trace."""
import sys
from pathlib import Path
from hashlib import sha256
from collections import Counter
from itertools import chain
from bisect import bisect_left

def stat(path):
    rows=[list(map(int,line.split())) for line in path.read_bytes().splitlines()]
    steps=[]
    for i,row in enumerate(rows,604238):
        k=row.index(0)
        assert i==row[0] and row[-1]==0 and all(0<v<i for v in row[k+1:-1])
        steps.append((row[1:k],row[k+1:-1]))
    assert len(steps[-1][0])==0
    ids={h for clause,hints in steps for h in hints if h<=604237}
    groups=['order','K','D2','K13','RIII','sym','T','cube']
    bounds=[15288,249455,324141,445549,484753,484781,604230,604237]
    tally=Counter(groups[bisect_left(bounds,h)] for h in ids)
    stats=(len(ids),len(steps),sum(len(c) for c,h in steps),sum(len(h) for c,h in steps))
    i,s,l,h=stats
    print(path,'inputs,steps,literals,hints',*stats,'cost',4*s+l+h,'weighted total',4*s+l+h+2*i)
    print('groups',dict(tally),'max hints',max(len(h) for c,h in steps),'max width',max(len(c) for c,h in steps))
    print('bytes',path.stat().st_size,'sha256',sha256(path.read_bytes()).hexdigest())
    return ids
if __name__=='__main__':
    base=stat(Path(sys.argv[1]))
    for p in sys.argv[2:]:
        ids=stat(Path(p))
        assert ids<=base
        print('removed premises',len(base-ids))

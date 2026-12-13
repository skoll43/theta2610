#!/usr/bin/env python3
"""Contract and refactor positive LRAT traces. All generated steps are replayed.
No assumptions on variables or graph. Read only the input rows used by the trace.
Run external lrat_check_fast in addition to this independent replay for integration.
"""
from argparse import ArgumentParser
from collections import defaultdict
from pathlib import Path
import subprocess
import os

def read_core(proof,n):
    prev=n
    trace=[]
    with proof.open('rb') as f:
        for line in f:
            if line.split(None,2)[1]==b'd': continue
            row=list(map(int,line.split()))
            k=row.index(0)
            i,c,h=row[0],row[1:k],row[k+1:-1]
            assert i>prev and row[-1]==0 and all(0<j<i for j in h)
            trace.append((i,c,h))
            prev=i
            if not c: break
    assert trace and not trace[-1][1]
    ids={prev}
    keep=[]
    for i,c,h in reversed(trace):
        if i in ids:
            keep.append((i,c,h))
            ids.remove(i)
            ids.update(h)
    assert all(i<=n for i in ids)
    return ids,keep[::-1]

def read(cnf,proof):
    with cnf.open('rb') as f:
        head=f.readline().split()
        assert head[:2]==[b'p',b'cnf']
        n=int(head[3])
        needed,steps=read_core(proof,n)
        idx=set(needed)
        db={i:tuple(dict.fromkeys(map(int,l.split()[:-1]))) for i,l in enumerate(f,1) if i in idx}
    assert set(db)==idx
    return n,db,steps

def ordered(db,clause,hints,reorder=False):
    """Find a valid, irredundant unit trace and the implied subclause."""
    false=set(clause)
    trail=[]
    while hints:
        delayed=[]
        for k in hints:
            u=0
            for v in db[k]:
                if v in false: continue
                if u: break
                u=v
            else:
                if u:
                    if -u not in false:
                        false.add(-u)
                        trail.append((k,u))
                    continue
                # Starting at the conflict, resolve only the necessary units.
                need=set(db[k])
                kept=[(k,0)]
                for i,l in reversed(trail):
                    if -l in need:
                        need.remove(-l)
                        need.update(db[i])
                        need.remove(l)
                        kept.append((i,l))
                return kept[::-1],need
            if not reorder: return None
            delayed.append(k)
        if len(delayed)==len(hints): break
        hints=delayed
    return None

def replay(db,c,h):
    r=ordered(db,c,h)
    assert r is not None,(c,h)
    return r

def stats(name,db,st):
    used={i for _,_,h in st for i in h if i in db}
    l=sum(len(c) for _,c,_ in st)
    a=len(st)
    hints=sum(len(h) for _,_,h in st)
    maxh=max(len(h) for _,_,h in st)
    maxw=max(len(c) for _,c,_ in st)
    print(f'{name:18s} inputs={len(used)} steps={a} lits={l} hints={hints} maxh={maxh} maxw={maxw} cost={4*a+l+hints}',flush=True)

def reslice(n,inputs,st,shrink=True):
    """Renumber and keep only the final cone. Strengthening on the way is legal:
    if a previous unit reason becomes strictly stronger, it forces a conflict."""
    alias={i:i for i in inputs}
    db=inputs.copy()
    first={frozenset(c):i for i,c in db.items()}
    out=[]
    for i,c,h in st:
        tr,need=replay(db,c,[alias[k] for k in h])
        assert need<=set(c)
        c=tuple(x for x in c if x in need or not shrink)
        j=first.get(frozenset(c))
        if j is None:
            j=i
            first[frozenset(c)]=i
            db[i]=c
            out.append((i,c,[k for k,_ in tr]))
        alias[i]=j
        if not c:break
    assert not out[-1][1]
    needed={out[-1][0]}
    keep=[]
    for i,c,h in reversed(out):
        if i in needed:
            keep.append((i,c,h))
            needed.remove(i)
            needed.update(h)
    assert needed<=inputs.keys()
    alias={i:i for i in inputs}
    result=[]
    for i,c,h in reversed(keep):
        alias[i]=j=n+1+len(result)
        result.append((j,c,[alias[k] for k in h]))
    return result

def inline(n,inputs,st,reverse=True,maxfan=20,limit=10000,weight=4):
    """Try to inline each learned clause into every user. Literal order can
    reverse, so local unit propagation is re-run before accepting each change."""
    db={**inputs,**{i:c for i,c,_ in st}}
    proof={i:h for i,_,h in st}
    users=defaultdict(set)
    for i,c,h in st:
        for k in h:
            if k>n:users[k].add(i)
    def change(i,h):
        for k in proof[i]:
            if k>n:users[k].discard(i)
        proof[i]=h
        for k in h:
            if k>n:users[k].add(i)
    seq=st[::-1] if reverse else st
    for i,c,_ in seq:
        if not c: continue
        hi=proof[i]
        if len(users[i])>maxfan:continue
        credit=weight+len(c)+len(hi)
        if (len(hi)-1)*len(users[i]) > 4*credit:continue
        changes=[]
        for j in sorted(users[i]):
            hj=proof[j]
            if len(hi)+len(hj)-1 > limit: break
            a=hj.index(i)
            r=ordered(db,db[j],hj[:a]+hi+hj[a+1:],True)
            if not r:break
            tr,_=r
            credit+=len(hj)-len(tr)
            changes.append((j,[k for k,_ in tr]))
        else:
            if credit>=0:
                for j,h in changes: change(j,h)
                change(i,[])
                del proof[i]
    return reslice(n,inputs,[(i,db[i],h) for i,h in proof.items()])

def factor(n,inputs,st,weight=4):
    """Collect connected pairs with single consumer, even non-consecutive ones.
    Replace repetitions by a shared binary resolvent if the net cost decreases."""
    db=inputs.copy()
    candidates=defaultdict(list)
    for i,c,h in st:
        tr,_=replay(db,c,h)
        consumer={}
        for k,l in tr:
            for v in db[k]:
                if v!=l:
                    consumer[v]=k if v not in consumer else 0
        for k,l in tr[:-1]:
            j=consumer[-l]
            if j:
                candidates[min(j,k),max(j,k)].append((i,k,j,l))
        db[i]=c
    groups=[]
    for _,uses in candidates.items():
        if len(uses)<=weight+2:continue
        _,k,j,l=uses[0]
        c=tuple(dict.fromkeys([v for v in db[k] if v!=l]+[v for v in db[j] if v!=-l]))
        if len(uses)>weight+2+len(c):groups.append((len(uses)-weight-2-len(c),k,j,c,uses))
    proof={i:h for i,_,h in st}
    before=defaultdict(list)
    nxt=st[-1][0]
    for _,k,j,c,uses in sorted(groups,reverse=True):
        changed={}
        nxt+=1
        db[nxt]=c
        for i,u,v,_ in uses:
            h=proof[i]
            if u not in h or v not in h: continue
            hh=[nxt if a==v else a for a in h if a!=u]
            cr=ordered(db,db[i],hh)
            if cr: changed[i]=[a for a,b in cr[0]]
        if len(changed)>weight+2+len(c):
            proof.update(changed)
            before[min(changed)].append((nxt,c,[k,j]))
    out=[]
    for i,c,h in st:
        out.extend(before.get(i,[]))
        out.append((i,c,proof[i]))
    return reslice(n,inputs,out)

def split(n,inputs,st,cap):
    """Factor long RUP hints into strict backward resolution chunks.
    A cut exports the clause of still-needed falsified literals. Pick a low-width cut."""
    assert cap>=3
    db=inputs.copy()
    out=[]
    nxt=st[-1][0]
    for i,c,h in st:
        tr,need=replay(db,c,h)
        while len(tr)>cap:
            final=tr[-1][0]
            boundary=set(db[final])
            best=None
            for size in range(2,cap+1):
                k,l=tr[-size]
                boundary.remove(-l)
                boundary.update(v for v in db[k] if v!=l)
                if size<max(2,cap//2): continue
                penalty=(len(boundary)+5)/(size-1)
                if best is None or penalty<=best[0]:
                    best=(penalty,size,tuple(sorted(boundary)))
            _,size,res=best
            nxt+=1
            out.append((nxt,res,[k for k,l in tr[-size:]]))
            db[nxt]=res
            tr=tr[:-size]+[(nxt,0)]
        out.append((i,c,[k for k,l in tr]))
        db[i]=c
    return reslice(n,inputs,out)

def write(out,cnf,n,inputs,steps,checker=None):
    db=inputs.copy()
    for i,c,h in steps:
        tr,need=replay(db,c,h)
        assert [k for k,l in tr]==h and set(c)==need
        db[i]=c
    assert not steps[-1][1]
    with out.open('w') as f:
        for i,c,h in steps:
            print(i,*c,0,*h,0,file=f)
    if checker:
        a=len(steps)
        proc=subprocess.run([checker,cnf,out],env=dict(os.environ,LEAN_NUM_THREADS='1'),text=True,capture_output=True,check=True)
        assert proc.stdout.strip()==f'VERIFIED UNSAT: {n} clauses, {a} LRAT steps ({a} add, 0 del)'
        print('VERIFIED',out,flush=True)
    ids={i for _,_,h in steps for i in h if i<=n}
    assert ids<=inputs.keys()
    out.with_suffix('.ids').write_text(''.join(str(i)+'\n' for i in sorted(ids)))

def cones(db,c,h):
    """Immediate postdominators in the RUP implication DAG. owned[j] is
    exactly the exclusive subderivation rendered redundant by a shortcut at j."""
    tr,_=replay(db,c,h)
    reasons,anc,dominance,cons={},{},{},defaultdict(list)
    for i,(k,l) in enumerate(tr):
        mask=1<<i
        for v in db[k]:
            if v==l:continue
            if -v in reasons:
                j=reasons[-v]
                mask|=anc[j]
                cons[j].append(i)
        anc[i]=mask
        reasons[l]=i
    owned=[1<<i for i in range(len(tr))]
    parent={}
    for i in reversed(range(len(tr))):
        mask=-1
        for j in cons[i]:
            mask&=dominance[j]
        if cons[i]:
            parent[i]=(mask&-mask).bit_length()-1
            dominance[i]=mask|(1<<i)
        else:dominance[i]=1<<i
    for i,j in sorted(parent.items()):
        owned[j]|=owned[i]
    return tr,anc,owned

def bits(mask):
    while mask:
        bit=mask&-mask
        yield bit.bit_length()-1
        mask-=bit

def resolve(db,tr,mask):
    lits=set()
    cut=set()
    for i in bits(mask):
        k,l=tr[i]
        lits.update(db[k])
        if l:cut.add(l)
    return tuple(sorted(x for x in lits if -x not in cut and (x==l or x not in cut)))

def shortcuts(n,inputs,st,weight=4):
    """Share repeating subproofs and their resolution frontiers."""
    db=inputs.copy()
    groups=defaultdict(list)
    proof={i:h for i,c,h in st}
    for i,c,h in st:
        tr,anc,owned=cones(db,c,h)
        for j,(k,l) in enumerate(tr[:-1]):
            if owned[j].bit_count()<=1:continue
            for mask in dict.fromkeys((owned[j],anc[j])):
                g=resolve(db,tr,mask)
                groups[g].append((i,k,mask,owned[j].bit_count()))
        db[i]=c
    cand=[]
    for g,us in groups.items():
        gain=sum(sz-1 for i,k,mask,sz in us)-us[0][2].bit_count()-weight-len(g)
        if gain>0:cand.append((gain,g,us))
    before=defaultdict(list)
    nxt=st[-1][0]
    orig={i:h for i,c,h in st}
    for _,g,us in sorted(cand,reverse=True):
        i,_,mask,_=us[0]
        deriv=[orig[i][j] for j in bits(mask)]
        check=ordered(db,g,deriv)
        if check is None:continue
        nxt+=1
        db[nxt]=g
        changes={}
        for j,k,_,_ in us:
            h=proof[j]
            if k not in h:continue
            r=ordered(db,db[j],[nxt if l==k else l for l in h])
            if r is None:continue
            tr,_=r
            if len(tr)<len(changes.get(j,h)):
                changes[j]=[x for x,l in tr]
        gain=sum(len(proof[j])-len(h) for j,h in changes.items())
        if gain>weight+len(g)+len(deriv):
            proof.update(changes)
            before[i].append((nxt,g,deriv))
    out=[]
    for i,c,h in st:
        out.extend(before.get(i,[]))
        out.append((i,c,proof[i]))
    return reslice(n,inputs,out)

def main():
    p=ArgumentParser()
    p.add_argument('cnf',type=Path)
    p.add_argument('proof',type=Path)
    p.add_argument('out',type=Path)
    p.add_argument('--cap',type=int,default=0)
    p.add_argument('--rounds',type=int,default=9)
    p.add_argument('--weight',type=int,default=4)
    p.add_argument('--checker',type=Path,help='optional lrat_check_fast executable')
    a=p.parse_args()
    n,inputs,st=read(a.cnf,a.proof)
    stats('original',inputs,st)
    st=reslice(n,inputs,st)
    stats('slice',inputs,st)
    for rnd in range(a.rounds):
        st=inline(n,inputs,st,reverse=rnd%2==0,weight=a.weight)
        stats('inline',inputs,st)
        st=factor(n,inputs,st,weight=a.weight)
        stats('factor',inputs,st)
    for _ in range(3):
        st=shortcuts(n,inputs,st,a.weight)
        stats('shortcut',inputs,st)
        st=inline(n,inputs,st,weight=a.weight)
        stats('inline',inputs,st)
    if a.cap:
        st=split(n,inputs,st,a.cap)
        stats('split',inputs,st)
    write(a.out,a.cnf,n,inputs,st,a.checker)

if __name__=='__main__': main()

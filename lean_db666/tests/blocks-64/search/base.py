from choose import *
import os,sys,hashlib,subprocess,time,random
sys.path.insert(0,str(root/'tests'))
from rot1_lrat import inputs,check_file,project,render,score,check
from q_search import trim,cost,S
solver=os.environ.get('THETA_CADICAL','cadical')
body,base,manifest=inputs(root/'.lake/d2/rot1-with-cuts.cnf')
os.environ['LEAN_NUM_THREADS']='1'
def formula(pair,dir):
 a,b=pair
 assert all(tuple(manifest[i]['lits'])==units[i] for i in units)
 lits=[x for x in units[a] if x in cubes[b]]
 ids=covers(frozenset(lits));n=604230+len(lits)
 cnf=dir/'block.cnf'
 cnf.write_bytes(f"p cnf 103139 {n}\n".encode()+body+b''.join(f'{x} 0\n'.encode() for x in lits))
 print('block',lits,'covers',ids,hashlib.sha256(cnf.read_bytes()).hexdigest(),flush=True)
 return n,lits,cnf
def save(pair,cnf,n,dir):
 data=render(pair[1]);file=dir.with_suffix('.lrat')
 file.write_bytes(data);check_file(cnf,file,n,len(pair[1]))
 dir.with_suffix('.ids').write_text(''.join(f'{v}\n' for v in pair[0]))
 print('verified',file,len(data),hashlib.sha256(data).hexdigest(),flush=True)
def stat(tag,pair):
 ids,steps=pair
 print(tag,len(ids),len(steps),sum(len(c) for _,c,h in steps),sum(len(h) for _,c,h in steps),cost(pair),'T',sum(484781<i<=604230 for i in ids),flush=True)
def initial(a,b):
 dir=Path(f'{a}-{b}');dir.mkdir(exist_ok=True)
 n,lits,cnf=formula((a,b),dir);raw=dir/'raw.lrat'
 p=subprocess.run([solver,'-q','-n','--lrat','--no-binary',cnf,raw])
 if p.returncode!=20:raise RuntimeError(p.returncode)
 pair=project(trim(raw,n),range(1,n+1),n)
 stat('first',pair); save(pair,cnf,n,dir/'first')
if __name__=='__main__': initial(*map(int,sys.argv[1:]))

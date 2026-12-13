from pathlib import Path
import csv, os
from itertools import combinations
from fractions import Fraction as Q
root=Path(os.environ.get("THETA_ROOT", "." )).resolve()
source=root/'tests/audit-23/pendientes.csv'
dataset=list(csv.DictReader(source.open()))
assert len(dataset)==171
units={int(row["hoja"]):tuple(map(int,row["unidades"].split())) for row in dataset}
weights={int(row['hoja']):int(row['bytes_lrat_historico'])/1e6 for row in dataset}
cubes={i:frozenset(row) for i,row in units.items()}
def covers(s):
 return tuple(i for i,c in cubes.items() if s<=c)
if __name__=='__main__':
 candidates={x&y for x,y in combinations(cubes.values(),2)}
 seen=set()
 res=[]
 for s in candidates:
  ids=covers(s)
  if len(s)<5 or ids in seen:continue
  seen.add(ids)
  mass=sum(2**(len(s)-len(units[i])) for i in ids)
  cost=sum(weights[i] for i in ids)
  res.append((cost/len(ids)/mass**.53,cost,mass,ids,tuple(x for x in units[ids[0]] if x in s)))
 for n,c,m,ids,s in sorted(res)[:40]:print('%.1f %.1f %.3f'%(n,c,m),ids,s)

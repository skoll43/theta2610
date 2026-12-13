from base import *
import q_share as q
from rot1_lrat import CHECKER
def pack(d,name):
    cnf=d/'block.cnf'
    n,db,s=q.read(cnf,d/f'{name}.lrat')
    q.stats('original',db,s)
    s=q.reslice(n,db,s)
    for r in range(2):
        s=q.inline(n,db,s,reverse=not r,limit=640);q.stats('inline',db,s)
        s=q.factor(n,db,s);q.stats('factor',db,s)
    q.write(d/'partial.lrat',cnf,n,db,s,CHECKER)
    for r in range(2):
        s=q.shortcuts(n,db,s);q.stats('shortcut',db,s)
        s=q.inline(n,db,s,limit=640);q.stats('inline',db,s)
        q.write(d/f'shared{r}.lrat',cnf,n,db,s,CHECKER)
if __name__=='__main__':pack(Path(sys.argv[1]),sys.argv[2])

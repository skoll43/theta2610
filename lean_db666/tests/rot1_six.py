#!/usr/bin/env python3
"""Extract just the T witnesses referenced by the local LRAT certificates."""
import gzip
from pathlib import Path
from rot1_emit import array, clause, lit
from rot1_lrat import SOURCE, check
from check_rot1_manifest import CUT

TARGET = [490451, 504692, 516302, 519908, 539039, 552292]


def load_graphs():
    graphs = {}
    with gzip.open(SOURCE/'rot1.tri.gz','rt') as f:
        for line in f:
            p = line.split()
            if p[0] == 'TRI':
                tri = int(p[1])
            if p[0] != 'E':
                continue
            a,b,n = map(int,p[1:4])
            terms = []
            pos = 4
            for _ in range(n):
                tag = p[pos]
                kind,k = {'L':('lit',1),'X':('xor2',2),'A':('and2',2),'XA':('xorAnd',3)}[tag]
                terms.append('.'+kind+' '+' '.join('('+lit(int(x))+')' for x in p[pos+1:pos+1+k]))
                pos += 1+k
            check(pos == len(p), 'Bad terms')
            key = tri,min(a,b),max(a,b)
            graphs.setdefault(key,[]).append(array(terms))
    return graphs


def generate():
    graphs = load_graphs()
    entries = []
    with gzip.open(SOURCE/'theta2610_master_cuts_FINAL_119449.txt.gz','rb') as f:
        for j,line in enumerate(f,484782):
            if j not in TARGET:
                continue
            match = CUT.fullmatch(line.strip())
            check(match is not None,'Unreadable T cut')
            tri = int(match[1])
            c = clause(map(int,match[8].split()))
            nodes = [int(x) for x in match[9].split(b'->')]
            steps=[]
            for a,b,bit in zip(nodes,nodes[1:],match[10].decode()):
                [terms] = graphs[tri,min(a,b),max(a,b)]
                steps.append(f'⟨{a}, {b}, {terms}, {str(bit=="1").lower()}⟩')
            entries.append(f'  ({j}, ⟨{tri}, {c},\n    ['+',\n     '.join(steps)+']⟩)')
    check(len(entries)==6,'Missing T witness')
    return '''import TDatabase

/-! The six T witnesses used by the local proofs, with original clause numbers. -/

namespace Db666.ThetaT.LBatch

def selected : List (Nat × TCutWitness) :=
  [\n'''+',\n'.join(entries)+'''
  ]

def six := selected.map Prod.snd

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
theorem six_valid : verifyAllTCuts graphs six = true := by decide +kernel

end Db666.ThetaT.LBatch
'''


if __name__ == '__main__':
    print(generate(), end='')

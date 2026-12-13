#!/usr/bin/env python3
"""Emit the D2 kernel checks from the sorted sparse LRAT input rows.

Run from the Lean project root with "python3 tests/rot1_d2pos.py".
An optional first argument selects either LRows.lean or the rows.txt file
produced by rot1_rows.py. The optional second argument is the output folder.
Compile LDPosDefs first, then LDPos00 … LDPos20, then LDPos.
The cut positions below are witnesses checked by the Lean kernel.
"""
import argparse
from pathlib import Path
import re


def unpack(n):
    """Decode one Packed.entry from Continuous/LPack.lean."""
    index = n & ((1 << 20) - 1)
    size = (n >> 20) & 255
    payload = n >> 28
    row = [index]
    for _ in range(size):
        var = (payload >> 1) & ((1 << 17) - 1)
        row.append(var if payload & 1 else -var)
        payload >>= 18
    if payload:
        raise ValueError(f"extra data at row {index}")
    return tuple(row)


parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument('source', nargs='?', type=Path, default=Path('Continuous/LRows.lean'))
parser.add_argument('out', nargs='?', type=Path, default=Path('Continuous'))
args = parser.parse_args()
out = args.out
text = args.source.read_text()
if args.source.suffix == '.lean':
    rows = [unpack(int(hexadecimal, 16)) for hexadecimal in
            re.findall(r'Packed\.entry (0x[0-9a-fA-F]+)', text)]
else:
    rows = [tuple(map(int, row.split())) for row in text.splitlines()]

cuts=[(49771,249455),(50379,252731),(50987,256007),(51593,259275),
      (52201,262551),(52809,265827),(53415,269095),(54037,272497),
      (54694,276065),(55388,279807),(56080,283541),(56774,287283),
      (57431,290851),(58088,294419),(58782,298161),(59474,301895),
      (60166,305629),(60858,309363),(61550,313097),(62242,316831),
      (62936,320573),(63593,324141)]
if len(rows) != 14907 or any(a[0] >= b[0] for a, b in zip(rows, rows[1:])):
    raise ValueError("expected 14907 rows in increasing index order")
if any(lit == 0 for row in rows for lit in row):
    raise ValueError("zero literal or source index")
if sum(cuts[0][1] < t[0] <= cuts[-1][1] for t in rows) != 4951:
    raise ValueError("expected 4951 D2 clauses")
out.mkdir(parents=True,exist_ok=True)

def write(name,content):
 dest=out/(name+'.lean')
 if not dest.exists() or dest.read_text()!=content:
  dest.write_text(content)
write('LDPosDefs','''import D2PairFamily
import LSpan

/-!
# Numbered clauses in a single D2 cut

Use the cut at its original position in the Lean enumeration. A successful
check verifies both cursors and every requested clause, including its sign
and its position in the emitted sequence.
-/

namespace Db666.ThetaT.LBatch

open D2Geometry

def dCut (k : Fin 21) : PairFamily.ThetaCut :=
  (PairFamily.archivedCuts false)[k.val]'(by rw [PairFamily.archivedCuts_length]; exact k.isLt)

def dCheck (k : Fin 21) (first next start stop : Nat) (rows : ClauseDB) : Bool :=
  let r := PairCut.run false (dCut k) first
  r.state.next == next && r.cnf.length + start == stop && fits r.cnf (start + 1) rows

end Db666.ThetaT.LBatch
''')
def row(t):
 return '('+str(t[0])+', ['+', '.join(('posLit ' if l>0 else 'negLit ')+str(abs(l)) for l in t[1:])+'])'
split_k={3,6,7,8,9,10,11,20}
def make_pair(suffix,selection,k,first,start,nxt,stop):
 body='['+',\n   '.join(selection)+']'
 return f'''def dRows{suffix} : ClauseDB :=
  {body}

theorem dOk{suffix} : dCheck {k} {first} {nxt} {start} {stop} dRows{suffix} = true := by
  decide +kernel

'''
for k,((first,start),(nxt,stop)) in enumerate(zip(cuts,cuts[1:])):
 suffix=f'{k:02}'
 selection=[row(t) for t in rows if start<t[0]<=stop]
 if k in split_k:
  n=len(selection)//2
  decls=make_pair(suffix+'A',selection[:n],k,first,start,nxt,stop)
  decls+=make_pair(suffix+'B',selection[n:],k,first,start,nxt,stop)
  decls+=f'def dRows{suffix} : ClauseDB := dRows{suffix}A ++ dRows{suffix}B\n\n'
 else: decls=make_pair(suffix,selection,k,first,start,nxt,stop)
 write('LDPos'+suffix,f'''import LDPosDefs

/-! D2 cut {k}. Kernel check of {len(selection)} selected clauses in rows {start+1}–{stop}. -/

namespace Db666.ThetaT.LBatch

set_option maxRecDepth 65536
set_option maxHeartbeats 40000000

{decls}end Db666.ThetaT.LBatch
''')

imports='\n'.join(f'import LDPos{i:02}' for i in range(21))
all_rows=' ++\n    ('.join(f'dRows{i:02}' for i in range(21)) + ' ++ []'+')'*20
finish='dEmpty 63593 324141'
for k in reversed(range(21)):
 s=f'{k:02}'
 check=f'dMerge (dSingle dOk{s}A) (dSingle dOk{s}B)' if k in split_k else f'dSingle dOk{s}'
 finish=f'dStep ({check})\n    ({finish})'
proof="""
/-!
# Exact D2 span of the selected LRAT inputs

Each cut starts at the previous cut's checked cursor. Within a cut the
requested input rows can be verified in separate groups, all against the
same output. The final theorem uses the complete list of archived cuts.
-/

namespace Db666.ThetaT.LBatch

open D2Geometry

private def DBlock (k : Fin 21) (first next start stop : Nat) (rows : ClauseDB) : Prop :=
  let r := PairCut.run false (dCut k) first
  Span r.cnf start stop rows ∧ r.state.next = next

private theorem dSingle {k : Fin 21} {first next start stop : Nat} {rows : ClauseDB}
    (ok : dCheck k first next start stop rows = true) :
    DBlock k first next start stop rows := by
  unfold dCheck at ok
  simp only [Bool.and_eq_true, beq_iff_eq] at ok
  exact ⟨Span.of_fits ok.1.2 ok.2, ok.1.1⟩

private theorem dMerge {k : Fin 21} {first next start stop : Nat} {xs ys : ClauseDB}
    (left : DBlock k first next start stop xs) (right : DBlock k first next start stop ys) :
    DBlock k first next start stop (xs ++ ys) := by
  refine ⟨⟨left.1.size, fun row mem => ?_⟩,left.2⟩
  rcases List.mem_append.mp mem with l | r
  · exact left.1.atRow row l
  · exact right.1.atRow row r

private def DChain (cuts : List PairFamily.ThetaCut) (first next start stop : Nat)
    (rows : ClauseDB) : Prop :=
  let r := PairFamily.run false cuts first
  Span r.cnf start stop rows ∧ r.next = next

private theorem dEmpty (first start : Nat) : DChain [] first first start start [] :=
  ⟨⟨Nat.zero_add _, fun _ h => (List.not_mem_nil h).elim⟩,rfl⟩

private theorem dStep {k : Fin 21} {cuts : List PairFamily.ThetaCut}
    {first mid next start bound stop : Nat} {xs ys : ClauseDB}
    (left : DBlock k first mid start bound xs)
    (right : DChain cuts mid next bound stop ys) :
    DChain (dCut k :: cuts) first next start stop (xs ++ ys) := by
  unfold DChain at *
  rw [PairFamily.run]
  simp only [left.2]
  exact ⟨left.1.append right.1,right.2⟩

def dRows : ClauseDB :=
  """ + all_rows + """

set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
theorem dPos :
    Span (PairFamily.run false (PairFamily.archivedCuts false) 49771).cnf 249455 324141 dRows ∧
      (PairFamily.run false (PairFamily.archivedCuts false) 49771).next = 63593 := by
  change DChain (PairFamily.archivedCuts false) 49771 63593 249455 324141 dRows
  have result := """ + finish + """
  exact result

end Db666.ThetaT.LBatch
"""
write('LDPos',imports+'\n'+proof)

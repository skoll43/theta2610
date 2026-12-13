"""Emit LKPos00..LKPos17 and LKPos from the sorted clause table.

Run from the project root with Python 3, providing a path to the
rows.txt produced by the extraction step and optionally the output
directory. The three support modules are handwritten.
"""

from pathlib import Path
import argparse

args = argparse.ArgumentParser(description=__doc__)
args.add_argument('rows', type=Path)
args.add_argument('destination', type=Path, nargs='?', default=Path('Continuous'))
inputs = args.parse_args()
project = inputs.destination
# First free variable and number of previously emitted clauses for each
# cut. All these values are checked in Lean, including the last pair.
x=[(1939, 15288), (4204, 26480), (6461, 37645), (8718, 48775), (11500, 62441), (14349, 76340), (17200, 90247), (20056, 104212), (22367, 115566), (24616, 126664), (27398, 140330), (30257, 154269), (33114, 168190), (35973, 182119), (38834, 196056), (41697, 210001), (44567, 223986), (47442, 238029), (49771, 249455)]
rows=[tuple(map(int,s.split())) for s in inputs.rows.read_text().splitlines()]
assert len(rows)==14907 and all(a[0]<b[0] for a,b in zip(rows,rows[1:]))
assert len(x)==19 and sum(15288<r[0]<=249455 for r in rows)==7785
def line(t):
 return '('+str(t[0])+', ['+', '.join(('posLit ' if l>0 else 'negLit ')+str(abs(l)) for l in t[1:])+'])'
def write(name,s):
 p=project/(name+'.lean')
 if not p.exists() or p.read_text()!=s: p.write_text(s)
for i,((first,start),(nxt,stop)) in enumerate(zip(x,x[1:])):
 ss=[line(r) for r in rows if start<r[0]<=stop]
 sel=',\n   '.join(ss)
 write(f'LKPos{i:02}',f'''import LKPosQuick

/-! K cut {i}. Check both cursors and {len(ss)} selected clauses in rows {start+1}–{stop}. -/

namespace Db666.ThetaT.LBatch.KPos

set_option maxRecDepth 65536
set_option maxHeartbeats 120000000

def rows{i:02} : ClauseDB :=
  [{sel}]

theorem ok{i:02} : checkCut {i} {first} {nxt} {start} {stop} rows{i:02} = true := by
  rw [← Quick.fast_eq]
  decide +kernel

end Db666.ThetaT.LBatch.KPos
''')
imports='\n'.join(f'import LKPos{i:02}' for i in range(18))
rows_expr=' ++\n    ('.join([f'KPos.rows{i:02}' for i in range(18)] + ['[]']) + ')'*18
proof_expr='\n    '.join([f'kAdvance KPos.ok{i:02}' if i==0 else f'(kAdvance KPos.ok{i:02}' for i in range(18)] + ['(kDone 49771 249455)' + ')'*17])
write("LKPos",imports+"""

/-!
# Checked positions for all selected K clauses

At each cut the stronger kernel certificate checks its input and output
clause offsets, its first and next variable numbers, and every requested
row of literals. The chain uses the original cut order and initial cursor.
-/

namespace Db666.ThetaT.LBatch

open Theta2610Encoder KCompare

private def KChain (cuts : List Edge) (first finish start stop : Nat) (wanted : ClauseDB) : Prop :=
  let out := runFamily false cuts first
  Span out.cnf start stop wanted ∧ out.next = finish

private theorem kDone (first start : Nat) : KChain [] first first start start [] :=
  ⟨⟨Nat.zero_add _,fun _ h => (List.not_mem_nil h).elim⟩,rfl⟩

private theorem kAdvance {e : Edge} {cuts : List Edge}
    {first mid finish start bound stop : Nat} {xs ys : ClauseDB}
    (ok : KPos.checkCut e first mid start bound xs = true)
    (rest : KChain cuts mid finish bound stop ys) :
    KChain (e :: cuts) first finish start stop (xs ++ ys) := by
  simp only [KPos.checkCut,Bool.and_eq_true,beq_iff_eq] at ok
  have step := (KPos.cut_eq e first).1.trans ok.1.1
  have block : Span (runCut false e first).cnf start bound xs := by
    rw [(KPos.cut_eq e first).2]
    exact Span.of_fits ok.1.2 ok.2
  unfold KChain
  rw [runFamily]
  simp only [step]
  exact ⟨block.append rest.1,rest.2⟩

def kRows : ClauseDB :=
  """+rows_expr+"""

set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
theorem kPos : Span (family false).cnf 15288 249455 kRows ∧ (family false).next = 49771 := by
  change KChain (List.finRange 18) 1939 49771 15288 249455 kRows
  have checked := """+proof_expr+"""
  exact checked

end Db666.ThetaT.LBatch
""")

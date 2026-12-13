#!/usr/bin/env python3
"""Emit the D2 proof for sorted LRAT input rows from a whitespace-delimited file.

Usage: python3 tests/q_d.py rows.txt out_dir
The first column gives the one-based clause number, followed by its signed
literals without a terminating zero. Compile QDQuick before QD00 ... QD20,
and compile QD after the per-cut checks. The Lean proofs check the proposed
cut positions and variable cursors against the original enumeration.
"""
import argparse
from pathlib import Path


parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument('source', type=Path)
parser.add_argument('out', type=Path)
args = parser.parse_args()
out = args.out
rows = [tuple(map(int, line.split())) for line in args.source.read_text().splitlines()]
if any(not row or row[0] <= 0 or 0 in row for row in rows):
    raise ValueError("expected a positive row index and nonzero literals")
if any(a[0] >= b[0] for a, b in zip(rows, rows[1:])):
    raise ValueError("expected strictly increasing row indices")

cuts=[(49771,249455),(50379,252731),(50987,256007),(51593,259275),
      (52201,262551),(52809,265827),(53415,269095),(54037,272497),
      (54694,276065),(55388,279807),(56080,283541),(56774,287283),
      (57431,290851),(58088,294419),(58782,298161),(59474,301895),
      (60166,305629),(60858,309363),(61550,313097),(62242,316831),
      (62936,320573),(63593,324141)]
out.mkdir(parents=True, exist_ok=True)


def write(name, content):
    dest = out / (name + '.lean')
    if not dest.exists() or dest.read_text() != content:
        dest.write_text(content)


def row(t):
    lits = ', '.join(('posLit ' if lit > 0 else 'negLit ') + str(abs(lit)) for lit in t[1:])
    return f'({t[0]}, [{lits}])'


for k, ((first, start), (nxt, stop)) in enumerate(zip(cuts, cuts[1:])):
    suffix = f'{k:02}'
    selection = [row(t) for t in rows if start < t[0] <= stop]
    body = '[' + ',\n   '.join(selection) + ']'
    write('QD' + suffix, f'''import QDQuick

/-! D2 cut {k}. Kernel check of {len(selection)} selected clauses in rows {start+1}–{stop}. -/

namespace Db666.ThetaT.LBatch.Q

set_option maxRecDepth 65536
set_option maxHeartbeats 40000000

def dRows{suffix} : ClauseDB :=
  {body}

theorem dOk{suffix} : DQuick.fast {k} {first} {nxt} {start} {stop} dRows{suffix} = true := by
  decide +kernel

end Db666.ThetaT.LBatch.Q
''')

imports = '\n'.join(f'import QD{i:02}' for i in range(21))
all_rows = ' ++\n    ('.join(f'dRows{i:02}' for i in range(21)) + ' ++ []' + ')' * 20
finish = 'dEmpty 63593 324141'
for k in reversed(range(21)):
    finish = f'dStep (dSingle dOk{k:02})\n    ({finish})'
proof = """
/-!
# Exact D2 span of the selected LRAT inputs

Each cut starts at the previous cut's checked cursor. The final theorem
uses the complete list of archived cuts.
-/

namespace Db666.ThetaT.LBatch.Q

open D2Geometry
private def DBlock (k : Fin 21) (first next start stop : Nat) (rows : ClauseDB) : Prop :=
  let r := PairCut.run false (dCut k) first
  Span r.cnf start stop rows ∧ r.state.next = next

private theorem dSingle {k : Fin 21} {first next start stop : Nat} {rows : ClauseDB}
    (ok : DQuick.fast k first next start stop rows = true) :
    DBlock k first next start stop rows := by
  rw [DQuick.fast_eq] at ok
  unfold dCheck at ok
  simp only [Bool.and_eq_true, beq_iff_eq] at ok
  exact ⟨Span.of_fits ok.1.2 ok.2, ok.1.1⟩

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
private theorem dFull :
    Span (PairFamily.run false (PairFamily.archivedCuts false) 49771).cnf 249455 324141 dRows ∧
      (PairFamily.run false (PairFamily.archivedCuts false) 49771).next = 63593 := by
  change DChain (PairFamily.archivedCuts false) 49771 63593 249455 324141 dRows
  have result := """ + finish + """
  exact result

theorem dPos :
    Span (PairFamily.run false (PairFamily.archivedCuts false) 49771).cnf 249455 324141 dRows :=
  dFull.1

end Db666.ThetaT.LBatch.Q
"""
write('QD', imports + '\n' + proof)

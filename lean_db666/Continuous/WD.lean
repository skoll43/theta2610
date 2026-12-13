import WD00
import WD01
import WD02
import WD03
import WD04
import WD05
import WD06
import WD07
import WD08
import WD09
import WD10
import WD11
import WD12
import WD13
import WD14
import WD15
import WD16
import WD17
import WD18
import WD19
import WD20

/-!
# Exact D2 span of the selected LRAT inputs

Each cut starts at the previous cut's checked cursor. The final theorem
uses the complete list of archived cuts.
-/

namespace Db666.ThetaT.LBatch.W

open D2Geometry
private def DBlock (k : Fin 21) (first next start stop : Nat) (rows : ClauseDB) : Prop :=
  let r := PairCut.run false (dCut k) first
  Span r.cnf start stop rows ∧ r.state.next = next

private theorem dSingle {k : Fin 21} {first next start stop : Nat} {rows : ClauseDB}
    (ok : Q.DQuick.fast k first next start stop rows = true) :
    DBlock k first next start stop rows := by
  rw [Q.DQuick.fast_eq] at ok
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
  dRows00 ++
    (dRows01 ++
    (dRows02 ++
    (dRows03 ++
    (dRows04 ++
    (dRows05 ++
    (dRows06 ++
    (dRows07 ++
    (dRows08 ++
    (dRows09 ++
    (dRows10 ++
    (dRows11 ++
    (dRows12 ++
    (dRows13 ++
    (dRows14 ++
    (dRows15 ++
    (dRows16 ++
    (dRows17 ++
    (dRows18 ++
    (dRows19 ++
    (dRows20 ++ []))))))))))))))))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem dFull :
    Span (PairFamily.run false (PairFamily.archivedCuts false) 49771).cnf 249455 324141 dRows ∧
      (PairFamily.run false (PairFamily.archivedCuts false) 49771).next = 63593 := by
  change DChain (PairFamily.archivedCuts false) 49771 63593 249455 324141 dRows
  have result := dStep (dSingle dOk00)
    (dStep (dSingle dOk01)
    (dStep (dSingle dOk02)
    (dStep (dSingle dOk03)
    (dStep (dSingle dOk04)
    (dStep (dSingle dOk05)
    (dStep (dSingle dOk06)
    (dStep (dSingle dOk07)
    (dStep (dSingle dOk08)
    (dStep (dSingle dOk09)
    (dStep (dSingle dOk10)
    (dStep (dSingle dOk11)
    (dStep (dSingle dOk12)
    (dStep (dSingle dOk13)
    (dStep (dSingle dOk14)
    (dStep (dSingle dOk15)
    (dStep (dSingle dOk16)
    (dStep (dSingle dOk17)
    (dStep (dSingle dOk18)
    (dStep (dSingle dOk19)
    (dStep (dSingle dOk20)
    (dEmpty 63593 324141)))))))))))))))))))))
  exact result

theorem dPos :
    Span (PairFamily.run false (PairFamily.archivedCuts false) 49771).cnf 249455 324141 dRows :=
  dFull.1

end Db666.ThetaT.LBatch.W

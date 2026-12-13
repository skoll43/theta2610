import LDPos00
import LDPos01
import LDPos02
import LDPos03
import LDPos04
import LDPos05
import LDPos06
import LDPos07
import LDPos08
import LDPos09
import LDPos10
import LDPos11
import LDPos12
import LDPos13
import LDPos14
import LDPos15
import LDPos16
import LDPos17
import LDPos18
import LDPos19
import LDPos20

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
theorem dPos :
    Span (PairFamily.run false (PairFamily.archivedCuts false) 49771).cnf 249455 324141 dRows ∧
      (PairFamily.run false (PairFamily.archivedCuts false) 49771).next = 63593 := by
  change DChain (PairFamily.archivedCuts false) 49771 63593 249455 324141 dRows
  have result := dStep (dSingle dOk00)
    (dStep (dSingle dOk01)
    (dStep (dSingle dOk02)
    (dStep (dMerge (dSingle dOk03A) (dSingle dOk03B))
    (dStep (dSingle dOk04)
    (dStep (dSingle dOk05)
    (dStep (dMerge (dSingle dOk06A) (dSingle dOk06B))
    (dStep (dMerge (dSingle dOk07A) (dSingle dOk07B))
    (dStep (dMerge (dSingle dOk08A) (dSingle dOk08B))
    (dStep (dMerge (dSingle dOk09A) (dSingle dOk09B))
    (dStep (dMerge (dSingle dOk10A) (dSingle dOk10B))
    (dStep (dMerge (dSingle dOk11A) (dSingle dOk11B))
    (dStep (dSingle dOk12)
    (dStep (dSingle dOk13)
    (dStep (dSingle dOk14)
    (dStep (dSingle dOk15)
    (dStep (dSingle dOk16)
    (dStep (dSingle dOk17)
    (dStep (dSingle dOk18)
    (dStep (dSingle dOk19)
    (dStep (dMerge (dSingle dOk20A) (dSingle dOk20B))
    (dEmpty 63593 324141)))))))))))))))))))))
  exact result

end Db666.ThetaT.LBatch

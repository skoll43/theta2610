import LKPos00
import LKPos01
import LKPos02
import LKPos03
import LKPos04
import LKPos05
import LKPos06
import LKPos07
import LKPos08
import LKPos09
import LKPos10
import LKPos11
import LKPos12
import LKPos13
import LKPos14
import LKPos15
import LKPos16
import LKPos17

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
  KPos.rows00 ++
    (KPos.rows01 ++
    (KPos.rows02 ++
    (KPos.rows03 ++
    (KPos.rows04 ++
    (KPos.rows05 ++
    (KPos.rows06 ++
    (KPos.rows07 ++
    (KPos.rows08 ++
    (KPos.rows09 ++
    (KPos.rows10 ++
    (KPos.rows11 ++
    (KPos.rows12 ++
    (KPos.rows13 ++
    (KPos.rows14 ++
    (KPos.rows15 ++
    (KPos.rows16 ++
    (KPos.rows17 ++
    ([]))))))))))))))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
theorem kPos : Span (family false).cnf 15288 249455 kRows ∧ (family false).next = 49771 := by
  change KChain (List.finRange 18) 1939 49771 15288 249455 kRows
  have checked := kAdvance KPos.ok00
    (kAdvance KPos.ok01
    (kAdvance KPos.ok02
    (kAdvance KPos.ok03
    (kAdvance KPos.ok04
    (kAdvance KPos.ok05
    (kAdvance KPos.ok06
    (kAdvance KPos.ok07
    (kAdvance KPos.ok08
    (kAdvance KPos.ok09
    (kAdvance KPos.ok10
    (kAdvance KPos.ok11
    (kAdvance KPos.ok12
    (kAdvance KPos.ok13
    (kAdvance KPos.ok14
    (kAdvance KPos.ok15
    (kAdvance KPos.ok16
    (kAdvance KPos.ok17
    (kDone 49771 249455))))))))))))))))))
  exact checked

end Db666.ThetaT.LBatch

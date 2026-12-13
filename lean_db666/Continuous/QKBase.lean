import LKPosQuick

/-!
# Sparse checks of the K blocks

A block includes the outgoing cursor and the positions of the requested
rows. Independent checks on the same block compose without moving either
cursor. Empty selections reuse an existing proof for the block.
-/

namespace Db666.ThetaT.LBatch.Q.K

open Theta2610Encoder KCompare

def Block (e : Edge) (first finish start stop : Nat) (wanted : ClauseDB) : Prop :=
  let r := runCut false e first
  Span r.cnf start stop wanted ∧ r.state.next = finish

theorem checked {e : Edge} {first finish start stop : Nat} {xs : ClauseDB}
    (ok : KPos.checkCut e first finish start stop xs = true) :
    Block e first finish start stop xs := by
  simp only [KPos.checkCut, Bool.and_eq_true, beq_iff_eq] at ok
  refine ⟨?_, (KPos.cut_eq e first).1.trans ok.1.1⟩
  rw [(KPos.cut_eq e first).2]
  exact Span.of_fits ok.1.2 ok.2

theorem skip {e : Edge} {first finish start stop : Nat} {xs : ClauseDB}
    (h : Block e first finish start stop xs) :
    Block e first finish start stop [] :=
  ⟨⟨h.1.size, fun _ he => (List.not_mem_nil he).elim⟩, h.2⟩

theorem join {e : Edge} {first finish start stop : Nat} {xs ys : ClauseDB}
    (h : Block e first finish start stop xs) (k : Block e first finish start stop ys) :
    Block e first finish start stop (xs ++ ys) := by
  refine ⟨⟨h.1.size, fun r hr => ?_⟩, h.2⟩
  exact (List.mem_append.mp hr).elim (h.1.atRow r) (k.1.atRow r)

def Chain (cuts : List Edge) (first finish start stop : Nat) (wanted : ClauseDB) : Prop :=
  let out := runFamily false cuts first
  Span out.cnf start stop wanted ∧ out.next = finish

theorem done (first start : Nat) : Chain [] first first start start [] :=
  ⟨⟨Nat.zero_add _, fun _ h => (List.not_mem_nil h).elim⟩, rfl⟩

theorem advance {e : Edge} {cuts : List Edge}
    {first mid finish start bound stop : Nat} {xs ys : ClauseDB}
    (block : Block e first mid start bound xs)
    (rest : Chain cuts mid finish bound stop ys) :
    Chain (e :: cuts) first finish start stop (xs ++ ys) := by
  unfold Chain
  rw [runFamily]
  simp only [block.2]
  exact ⟨block.1.append rest.1, rest.2⟩

end Db666.ThetaT.LBatch.Q.K

import BData

/-!
# Forward cover of the remaining leaves

A block applies whenever each of its literals occurs in the leaf.
Two leaves need one extra variable. Check both polarities there
and use the actual assignment to choose the relevant branch.
-/

namespace Db666.ThetaT.LBatch.B

private def covers (c : Clause) : Bool :=
  blocks.any fun b => b.all fun l => c.contains l

private def branch : Nat → Option Nat
  | 84 => some 67
  | 246 => some 4
  | _ => none

private def checkLeaf (p : Item) : Bool :=
  match branch p.1 with
  | none => covers p.2
  | some v => covers (posLit v :: p.2) && covers (negLit v :: p.2)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem all_checked : W.remaining.all checkLeaf = true := by
  decide +kernel

private theorem covered_block {a : Assign} {c : Clause}
    (ok : covers c = true) (sat : cubeSat a c = true) :
    ∃ b ∈ blocks, cubeSat a b = true := by
  obtain ⟨b, mem, sub⟩ := List.any_eq_true.mp ok
  refine ⟨b, mem, List.all_eq_true.mpr fun l hl => ?_⟩
  exact List.all_eq_true.mp sat l (List.contains_iff_mem.mp (List.all_eq_true.mp sub l hl))

theorem forward {a : Assign} (h : ∃ p ∈ W.remaining, cubeSat a p.2 = true) :
    ∃ c ∈ blocks, cubeSat a c = true := by
  obtain ⟨p, mem, sat⟩ := h
  have ok := List.all_eq_true.mp all_checked p mem
  unfold checkLeaf at ok
  split at ok
  · exact covered_block ok sat
  · rename_i v _
    obtain ⟨pos, neg⟩ := Bool.and_eq_true_iff.mp ok
    cases bit : a v
    · apply covered_block neg
      simpa [cubeSat, negLit, Lit.eval, bit] using sat
    · apply covered_block pos
      simpa [cubeSat, posLit, Lit.eval, bit] using sat

end Db666.ThetaT.LBatch.B

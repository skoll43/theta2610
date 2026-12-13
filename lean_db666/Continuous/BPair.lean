import BMinimum

/-! The two original ordered leaves are exactly block 26. A proof on just
five signs suffices for both. This module establishes the implication only. -/

namespace Db666.ThetaT.LBatch.B

def left97 : Item :=
  (97, [negLit 19, posLit 87, posLit 1917, posLit 96, negLit 28, posLit 5, negLit 86, negLit 14])

def right117 : Item :=
  (117, [negLit 19, posLit 87, negLit 1917, posLit 5, posLit 96, negLit 86, negLit 28, negLit 14])

def pair : Clause := [posLit 5, negLit 14, negLit 19, negLit 28, negLit 86, posLit 87, posLit 96]
def shared : Clause := [negLit 19, posLit 96, negLit 28, posLit 5, negLit 14]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
theorem pair_location : left97 ∈ W.remaining ∧ right117 ∈ W.remaining ∧
    blocks[25]? = some pair ∧ (blocks.erase pair).length = 63 := by decide +kernel

theorem pair_iff (a : Assign) : cubeSat a pair = true ↔
    cubeSat a left97.2 = true ∨ cubeSat a right117.2 = true := by
  cases h : a 1917 <;>
    simp [left97, right117, pair, cubeSat, posLit, negLit, Lit.eval, h,
      and_comm, and_assoc, and_left_comm]

theorem share {a : Assign} (h : cubeSat a pair = true) : cubeSat a shared = true := by
  have sub : (shared.all fun l => pair.contains l) = true := by decide +kernel
  exact List.all_eq_true.mpr fun l hl =>
    List.all_eq_true.mp h l (List.contains_iff_mem.mp (List.all_eq_true.mp sub l hl))

theorem after_pair {a : Assign} (covered : Covers blocks a) (bad : ¬ cubeSat a shared = true) :
    Covers (blocks.erase pair) a := by
  obtain ⟨c,hc,sat⟩ := covered
  have ne : c ≠ pair := fun eq => bad (share (eq ▸ sat))
  exact ⟨c,(List.mem_erase_of_ne ne).mpr hc,sat⟩

end Db666.ThetaT.LBatch.B

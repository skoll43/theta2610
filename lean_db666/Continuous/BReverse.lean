import BData

/-! An independent reverse inclusion using the original 293-leaf cover.
The bit mask is merely a candidate. The entire filtered list, including
the ordered literals and leaf indices, has to agree with W.remaining. -/

namespace Db666.ThetaT.LBatch.B

def keep (p : Item) : Bool :=
  (0x107047ffbff64fffb5cae27e933b3cf4ba5f7e90080c21638201f403fcd35efcefff19fffc : Nat).testBit p.1

def holes : List Clause :=
  (theta2610IndexedLeaves293.filter fun p => !keep p).map Prod.snd

set_option maxRecDepth 65536
set_option maxHeartbeats 100000000

theorem original : theta2610IndexedLeaves293.filter keep = W.remaining ∧
    holes.length = 122 := by decide +kernel

def clash (h c : Clause) : Bool :=
  h.any fun l => c.contains l.neg

theorem clash_sound {a : Assign} {h c : Clause} (opposite : clash h c = true)
    (hh : cubeSat a h = true) (hc : cubeSat a c = true) : False := by
  obtain ⟨l,mem,neg⟩ := List.any_eq_true.mp opposite
  have h1 := List.all_eq_true.mp hh l mem
  have h2 := List.all_eq_true.mp hc l.neg (List.contains_iff_mem.mp neg)
  simp only [lit_eval_neg, h1, Bool.not_true, Bool.false_eq_true] at h2

theorem separate : (holes.all fun h => blocks.all (clash h)) = true := by
  decide +kernel

theorem avoids {a : Assign} {h : Clause} (bad : h ∈ holes) (hit : cubeSat a h = true) :
    ¬ ∃ c ∈ blocks, cubeSat a c = true := by
  rintro ⟨c,mem,sat⟩
  exact clash_sound (List.all_eq_true.mp (List.all_eq_true.mp separate h bad) c mem) hit sat

theorem backward {a : Assign} (h : ∃ c ∈ blocks, cubeSat a c = true) :
    ∃ p ∈ W.remaining, cubeSat a p.2 = true := by
  obtain ⟨d,mem,sat⟩ := theta2610_293_cubes_tautology_cover a
  rw [← theta2610_indexed_leaves_map_snd] at mem
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp mem
  cases test : keep p with
  | true =>
    rw [← original.1]
    exact ⟨p, List.mem_filter.mpr ⟨hp,test⟩,sat⟩
  | false =>
    have rem : p.2 ∈ holes := List.mem_map_of_mem
      (f := Prod.snd) (List.mem_filter.mpr ⟨hp,by simp [test]⟩)
    exact (avoids rem sat h).elim

end Db666.ThetaT.LBatch.B

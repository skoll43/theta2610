import D2Polyline

/-!
# Subdivision of a polyline at a finite set of parameter values

Every point belongs to a closed interval between consecutive nodes.
If one such interval contains the point in its interior, it is unique.
Including every original block endpoint makes each new interval affine.
-/

open Set
open scoped unitInterval

namespace Db666.D2Geometry

open D2Plane

def Consecutive (s : Finset I) (a b : I) : Prop :=
  a ∈ s ∧ b ∈ s ∧ a < b ∧ ∀ z ∈ s, z ∉ Ioo a b

/-- Excluding 1 from the candidates for the left endpoint also handles
the final parameter, where the interval must end at 1. -/
theorem mesh_cover {s : Finset I} (hz : (0 : I) ∈ s) (ho : (1 : I) ∈ s) (t : I) :
    ∃ a b, Consecutive s a b ∧ t ∈ Icc a b := by
  let left := s.filter fun z => z ≤ t ∧ z < 1
  have hl : left.Nonempty := ⟨0, Finset.mem_filter.mpr
    ⟨hz, unitInterval.nonneg', zero_lt_one⟩⟩
  let a := left.max' hl
  have ha : a ∈ s ∧ a ≤ t ∧ a < 1 := Finset.mem_filter.mp (left.max'_mem hl)
  let right := s.filter fun z => a < z
  have hr : right.Nonempty := ⟨1, Finset.mem_filter.mpr ⟨ho, ha.2.2⟩⟩
  let b := right.min' hr
  have hb : b ∈ s ∧ a < b := Finset.mem_filter.mp (right.min'_mem hr)
  refine ⟨a, b, ⟨ha.1, hb.1, hb.2, ?_⟩, ha.2.1, ?_⟩
  · intro z hz' between
    have bz : b ≤ z := right.min'_le z (Finset.mem_filter.mpr ⟨hz', between.1⟩)
    exact between.2.not_ge bz
  · apply le_of_not_gt
    intro bt
    have bl : b ∈ left := Finset.mem_filter.mpr
      ⟨hb.1, bt.le, bt.trans_le unitInterval.le_one'⟩
    exact hb.2.not_ge (left.le_max' b bl)

namespace Consecutive

variable {s : Finset I} {a b c d t : I}

/-- A closed interval with endpoints in the mesh that meets the interior
of a consecutive interval contains that entire interval. -/
theorem enclosed (h : Consecutive s a b) (ht : t ∈ Ioo a b)
    (hc : c ∈ s) (hd : d ∈ s) (ht' : t ∈ Icc c d) : c ≤ a ∧ b ≤ d :=
  ⟨le_of_not_gt fun ac => h.2.2.2 c hc ⟨ac, ht'.1.trans_lt ht.2⟩,
   le_of_not_gt fun db => h.2.2.2 d hd ⟨ht.1.trans_le ht'.2, db⟩⟩

theorem linear (h : Consecutive s a b) {f : I → Plane} (D : Polyline f)
    (nodes : ∀ u ∈ D.blocks, u.1 ∈ s ∧ u.2 ∈ s) : LinearOn f a b := by
  obtain ⟨z, az, zb⟩ := exists_between h.2.2.1
  obtain ⟨u, hu, hz⟩ := D.cover z
  obtain ⟨lc, rc⟩ := nodes u hu
  obtain ⟨lo, hi⟩ := h.enclosed ⟨az, zb⟩ lc rc hz
  obtain ⟨p, v, line⟩ := D.linear u hu
  exact ⟨p, v, fun x hx => line x (Icc_subset_Icc lo hi hx)⟩

theorem unique (h : Consecutive s a b) (k : Consecutive s c d)
    (ht : t ∈ Ioo a b) (ht' : t ∈ Icc c d) : a = c ∧ b = d := by
  obtain ⟨ca, bd⟩ := h.enclosed ht k.1 k.2.1 ht'
  have inside : t ∈ Ioo c d := ⟨ca.trans_lt ht.1, ht.2.trans_le bd⟩
  obtain ⟨ac, db⟩ := k.enclosed inside h.1 h.2.1 ⟨ht.1.le, ht.2.le⟩
  exact ⟨le_antisymm ac ca, le_antisymm bd db⟩

end Consecutive
end Db666.D2Geometry

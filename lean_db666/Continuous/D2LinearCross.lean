import D2Coherence

/-!
# D2-01. Transverse linear germs in a cut chart

Once the cut ray is horizontal, the determinant forces the other ray
to have nonzero vertical component. Its signed parameter then supplies
points in both open half-planes in every neighbourhood of the contact.
-/

open Set Filter Topology
open scoped unitInterval

namespace Db666.D2Geometry

open D2Plane

private theorem visits_right {α : Type} [TopologicalSpace α] [LinearOrder α]
    [OrderTopology α] [DenselyOrdered α] {t u : α} (ht : t < u) :
    ∃ᶠ z in 𝓝 t, t < z := by
  apply frequently_iff.mpr
  intro U h
  obtain ⟨b, hb, sub⟩ := exists_Ico_subset_of_mem_nhds h ⟨u, ht⟩
  obtain ⟨z, htz, hzb⟩ := exists_between hb
  exact ⟨z, sub ⟨htz.le, hzb⟩, htz⟩

theorem linear_cross {g : I → Sphere} {t : I} {x : ℝ}
    (mid : 0 < t ∧ t < 1) (L : PositiveFrame) {v w : Plane}
    (tr : det v w ≠ 0) (axis : (L.map v).2 = 0)
    (ray : ∀ᶠ z in 𝓝 t, ∃ a : ℝ, (a > 0 ↔ z > t) ∧ (a < 0 ↔ z < t) ∧
      g z = ((x + a * (L.map w).1, a * (L.map w).2) : Plane)) :
    Alternates g t ∧ (∀ᶠ z in 𝓝 t, t < z → ∃ a : ℝ, 0 < a ∧
      g z = ((x + a * (L.map w).1, a * (L.map w).2) : Plane)) := by
  have transverse : det (L.map v) (L.map w) ≠ 0 := by
    rw [L.det_map]
    exact mul_ne_zero L.positive.ne' tr
  rw [det, axis, zero_mul, sub_zero] at transverse
  have before : ∃ᶠ z in 𝓝 t, z < t := visits_right (α := Iᵒᵈ) mid.1
  have left := before.and_eventually ray
  have right := (visits_right mid.2).and_eventually ray
  constructor
  · rcases lt_or_gt_of_ne (right_ne_zero_of_mul transverse) with neg | pos
    · constructor
      · apply left.mono
        rintro z ⟨hz, a, _, ha, eq⟩
        exact ⟨_, _, eq, mul_pos_of_neg_of_neg (ha.mpr hz) neg⟩
      · apply right.mono
        rintro z ⟨hz, a, ha, _, eq⟩
        exact ⟨_, _, eq, mul_neg_of_pos_of_neg (ha.mpr hz) neg⟩
    · constructor
      · apply right.mono
        rintro z ⟨hz, a, ha, _, eq⟩
        exact ⟨_, _, eq, mul_pos (ha.mpr hz) pos⟩
      · apply left.mono
        rintro z ⟨hz, a, _, ha, eq⟩
        exact ⟨_, _, eq, mul_neg_of_neg_of_pos (ha.mpr hz) pos⟩
  · filter_upwards [ray] with z h hz
    obtain ⟨a, ha, _, eq⟩ := h
    exact ⟨a, ha.mpr hz, eq⟩

/-- A single later parameter value determines the horizontal direction. -/
theorem axis_direction {t : I} (ht : t < 1) {v : Plane} {b : Bool}
    (ray : ∀ᶠ z in 𝓝 t, t < z → ∃ a : ℝ, 0 < a ∧
      (a * v.1 = if b then (z : ℝ) - t else (t : ℝ) - z) ∧ a * v.2 = 0) :
    v.2 = 0 ∧ (0 < v.1 ↔ b = true) := by
  obtain ⟨z, htz, h⟩ := ((visits_right ht).and_eventually ray).exists
  obtain ⟨a, ha, hx, hy⟩ := h htz
  refine ⟨(mul_eq_zero.mp hy).resolve_left ha.ne', ?_⟩
  rw [← mul_pos_iff_of_pos_left ha, hx]
  have lt : (t : ℝ) < z := htz
  cases b <;> simp [lt, lt.not_gt]

end Db666.D2Geometry

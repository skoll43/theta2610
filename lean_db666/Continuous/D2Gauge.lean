import Mathlib.Analysis.Convex.Gauge
import D2FiniteImage

/-!
# Radial coordinates about an interior point

The gauge of a translated convex body measures the fraction of the
distance from the centre to the boundary along each ray. Two solids
with the same centre give uniformly comparable depths.
-/

open Set Topology

namespace Db666.D2Geometry

open D2Plane

structure Solid (A : Set Plane) (p : Plane) : Prop where
  compact : IsCompact A
  convex : Convex ℝ A
  center : p ∈ interior A

noncomputable def depth (A : Set Plane) (p x : Plane) : ℝ :=
  gauge ((fun z => z - p) '' A) (x - p)

@[simp] theorem depth_self (A : Set Plane) (p : Plane) : depth A p p = 0 := by
  rw [depth, sub_self, gauge_zero]

theorem depth_nonneg (A : Set Plane) (p x : Plane) : 0 ≤ depth A p x :=
  gauge_nonneg _

theorem depth_scale (A : Set Plane) (p x : Plane) {t : ℝ} (ht : 0 ≤ t) :
    depth A p (p + t • (x - p)) = t * depth A p x := by
  rw [depth, add_sub_cancel_left, gauge_smul_of_nonneg ht, smul_eq_mul, depth]

namespace Solid

variable {A B : Set Plane} {p : Plane} (h : Solid A p)

include h

private theorem shifted_convex : Convex ℝ ((Homeomorph.subRight p) '' A) := by
  simpa only [Homeomorph.subRight_apply, neg_add_eq_sub] using h.convex.translate (-p)

private theorem shifted_compact : IsCompact ((Homeomorph.subRight p) '' A) :=
  h.compact.image (Homeomorph.subRight p).continuous

private theorem shifted_nhds : (Homeomorph.subRight p) '' A ∈ 𝓝 (0 : Plane) := by
  rw [← mem_interior_iff_mem_nhds, ← Homeomorph.image_interior]
  exact ⟨p, h.center, sub_self p⟩

theorem continuous : Continuous (depth A p) :=
  (continuous_gauge h.shifted_convex h.shifted_nhds).comp (Homeomorph.subRight p).continuous

theorem pos {x : Plane} (hx : x ≠ p) : 0 < depth A p x :=
  (gauge_pos (absorbent_nhds_zero h.shifted_nhds)
    (h.shifted_compact.isVonNBounded ℝ)).mpr (sub_ne_zero.mpr hx)

theorem mem (x : Plane) : depth A p x ≤ 1 ↔ x ∈ A := by
  change gauge ((Homeomorph.subRight p) '' A) (Homeomorph.subRight p x) ≤ 1 ↔ _
  rw [gauge_le_one_iff_mem_closure h.shifted_convex h.shifted_nhds,
    h.shifted_compact.isClosed.closure_eq, (Homeomorph.subRight p).injective.mem_set_image]

theorem inside (x : Plane) : depth A p x < 1 ↔ x ∈ interior A := by
  change gauge ((Homeomorph.subRight p) '' A) (Homeomorph.subRight p x) < 1 ↔ _
  rw [gauge_lt_one_iff_mem_interior h.shifted_convex h.shifted_nhds,
    ← Homeomorph.image_interior, (Homeomorph.subRight p).injective.mem_set_image]

theorem boundary (x : Plane) : depth A p x = 1 ↔ x ∈ frontier A := by
  change gauge ((Homeomorph.subRight p) '' A) (Homeomorph.subRight p x) = 1 ↔ _
  rw [gauge_eq_one_iff_mem_frontier h.shifted_convex h.shifted_nhds,
    ← Homeomorph.image_frontier, (Homeomorph.subRight p).injective.mem_set_image]

/-- Normalize a noncentral point onto the boundary of the second body
and compare there with the maximum depth on that compact set. -/
theorem bound (k : Solid B p) : ∃ M : ℝ, 1 ≤ M ∧ ∀ x, depth A p x ≤ M * depth B p x := by
  obtain ⟨y, _, greatest⟩ := k.compact.exists_isMaxOn ⟨p, interior_subset k.center⟩
    h.continuous.continuousOn
  refine ⟨max 1 (depth A p y), le_max_left .., fun x => ?_⟩
  by_cases hx : x = p
  · simp [hx]
  have pos := k.pos hx
  have mem : p + (depth B p x)⁻¹ • (x - p) ∈ B := by
    rw [← k.mem, depth_scale _ _ _ (inv_nonneg.mpr pos.le), inv_mul_cancel₀ pos.ne']
  have cmp : depth A p (p + (depth B p x)⁻¹ • (x - p)) ≤ depth A p y := greatest mem
  rw [depth_scale _ _ _ (inv_nonneg.mpr pos.le), ← div_eq_inv_mul] at cmp
  exact (div_le_iff₀ pos).mp (cmp.trans (le_max_right ..))

end Solid
end Db666.D2Geometry

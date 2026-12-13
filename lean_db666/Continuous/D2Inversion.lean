import Mathlib.Topology.Compactification.OnePoint.Basic
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Topology.Path

/-!
The product norm on ℝ × ℝ is the maximum norm. Inversion maps the closed
unit square onto the exterior of the open square in the one-point
compactification, sending the origin to infinity and fixing the boundary.
-/

namespace Db666.D2Plane

open OnePoint Filter Topology
noncomputable section

abbrev Plane := ℝ × ℝ
abbrev Sphere := OnePoint Plane
def inner : Set Sphere := ((↑) : Plane → Sphere) '' Metric.ball (0 : Plane) 1

theorem coe_mem_exterior (x : Plane) : (x : Sphere) ∈ innerᶜ ↔ 1 ≤ ‖x‖ := by
  simp [inner, Set.mem_image]

def invert (x : Plane) : Plane := (‖x‖⁻¹)^2 • x

theorem norm_invert (x : Plane) : ‖invert x‖ = ‖x‖⁻¹ := by
  rw [invert, norm_smul, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  by_cases hx : x = 0
  · simp [hx]
  rw [sq, mul_assoc, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx), mul_one]

theorem invert_involutive : Function.Involutive invert := by
  intro x
  by_cases hx : x = 0
  · simp [hx, invert]
  rw [invert, norm_invert, inv_inv, invert, smul_smul, ← mul_pow,
    mul_inv_cancel₀ (norm_ne_zero_iff.mpr hx), one_pow, one_smul]

def outward (x : Plane) : Sphere := if x = 0 then ∞ else ↑(invert x)

theorem outward_zero : outward 0 = ∞ := by simp [outward]

theorem outward_unit {x : Plane} (hx : ‖x‖ = 1) : outward x = ↑x := by
  have h : x ≠ 0 := norm_ne_zero_iff.mp (by rw [hx]; exact one_ne_zero)
  simp [outward, invert, h, hx]

theorem continuous_outward : Continuous outward := by
  apply continuous_iff_continuousAt.mpr
  intro x
  by_cases hx : x = 0
  · subst x
    rw [continuousAt_iff_punctured_nhds, outward_zero]
    have escape : Tendsto invert (𝓝[≠] (0 : Plane)) (coclosedCompact Plane) := by
      rw [coclosedCompact_eq_cocompact, ← Metric.cobounded_eq_cocompact,
        ← tendsto_norm_atTop_iff_cobounded]
      simp only [norm_invert]
      exact tendsto_inv_nhdsGT_zero.comp tendsto_norm_nhdsNE_zero
    apply (OnePoint.tendsto_coe_infty.comp escape).congr'
    filter_upwards [self_mem_nhdsWithin] with y hy
    exact (ite_eq_right (show y ≠ 0 from hy)).symm
  · have hi : ContinuousAt invert x :=
      ((continuousAt_id.norm.inv₀ (norm_ne_zero_iff.mpr hx)).pow 2).smul continuousAt_id
    apply (OnePoint.continuous_coe.continuousAt.comp hi).congr
    filter_upwards [eventually_ne_nhds hx] with y hy
    exact (ite_eq_right hy).symm

theorem outward_bijOn : Set.BijOn outward (Metric.closedBall (0 : Plane) 1) innerᶜ := by
  refine ⟨?_, ?_, ?_⟩
  · intro x hx
    by_cases h : x = 0
    · rw [h, outward_zero]
      exact infty_notMem_image_coe
    rw [outward, ite_eq_right h, coe_mem_exterior, norm_invert, one_le_inv₀ (norm_pos_iff.mpr h)]
    exact mem_closedBall_zero_iff.mp hx
  · intro x _ y _ h
    by_cases hx : x = 0 <;> by_cases hy : y = 0 <;> simp [outward, hx, hy] at h ⊢
    exact invert_involutive.injective h
  · intro z hz
    induction z using OnePoint.rec with
    | infty => exact ⟨0, by simp, outward_zero⟩
    | coe y =>
      have hy := (coe_mem_exterior y).mp hz
      have hpos := lt_of_lt_of_le zero_lt_one hy
      have hne : invert y ≠ 0 := norm_ne_zero_iff.mp (by
        rw [norm_invert]
        exact inv_ne_zero hpos.ne')
      refine ⟨invert y, ?_, ?_⟩
      · rw [mem_closedBall_zero_iff, norm_invert]
        exact inv_le_one_of_one_le₀ hy
      · rw [outward, ite_eq_right hne, invert_involutive y]

theorem exterior_disk : Nonempty (↥(innerᶜ) ≃ₜ ↥(Metric.closedBall (0 : Plane) 1)) := by
  have h : Continuous (outward_bijOn.equiv outward) :=
    (continuous_outward.comp continuous_subtype_val).subtype_mk fun x => outward_bijOn.1 x.2
  exact ⟨h.homeoOfEquivCompactToT2.symm⟩

end
end Db666.D2Plane

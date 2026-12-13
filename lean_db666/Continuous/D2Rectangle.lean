import D2Inversion

/-!
# Rectangular neighbourhoods of the horizontal segment

The product norm on the plane is the maximum of the coordinate norms.
The height function is constant outside a compact rectangle, so it extends
continuously over the point at infinity. A single rescaling takes both the
closed and open sublevels to the corresponding unit disks.
-/

noncomputable section

namespace Db666.D2Plane

open OnePoint

def height (x : Sphere) : ℝ :=
  x.elim 1 (fun p => min 1 (max (|p.1| - 1) |p.2|))

@[simp] theorem height_infty : height ∞ = 1 := rfl

theorem height_coe (p : Plane) : height p = min 1 (max (|p.1| - 1) |p.2|) := rfl

theorem height_nonneg (x : Sphere) : 0 ≤ height x := by
  induction x using OnePoint.rec with
  | infty => exact zero_le_one
  | coe p => exact le_min zero_le_one (le_max_of_le_right (abs_nonneg p.2))

theorem height_continuous : Continuous height := by
  apply continuous_iff_continuousAt.mpr
  intro x
  induction x using OnePoint.rec with
  | infty =>
    apply OnePoint.continuousAt_infty.mpr
    intro s hs
    refine ⟨Metric.closedBall (0 : Plane) 2, Metric.isClosed_closedBall,
      isCompact_closedBall _ _, ?_⟩
    intro p hp
    have h : 1 ≤ max (|p.1| - 1) |p.2| := by
      by_contra! h'
      obtain ⟨hx, hy⟩ := max_lt_iff.mp h'
      apply hp
      rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def, Real.norm_eq_abs,
        Real.norm_eq_abs, max_le_iff]
      constructor <;> linarith
    change height p ∈ s
    rw [height_coe, min_eq_left h]
    exact mem_of_mem_nhds hs
  | coe p =>
    apply OnePoint.continuousAt_coe.mpr
    exact (continuous_const.min ((continuous_fst.abs.sub continuous_const).max
      continuous_snd.abs)).continuousAt

theorem height_eq_zero (x : Sphere) :
    height x = 0 ↔ ∃ t : ℝ, t ∈ Set.Icc (-1) 1 ∧ x = ((t, (0 : ℝ)) : Plane) := by
  induction x using OnePoint.rec with
  | infty => simp
  | coe p =>
    have h : height p = 0 ↔ |p.1| ≤ 1 ∧ p.2 = 0 := by
      rw [le_antisymm_iff, and_iff_left (height_nonneg _), height_coe, min_le_iff,
        or_iff_right (not_le_of_gt one_pos), max_le_iff, sub_le_iff_le_add, zero_add,
        abs_nonpos_iff]
    rw [h, abs_le]
    constructor
    · rintro ⟨ht, hy⟩
      exact ⟨p.1, ht, congrArg OnePoint.some (Prod.ext rfl hy)⟩
    · rintro ⟨t, ht, he⟩
      rw [OnePoint.coe_injective he]
      exact ⟨ht, rfl⟩

private def rescale (r : ℝ) (hr : 0 < r) : Plane ≃ₜ Plane where
  toFun p := (p.1 / (1 + r), p.2 / r)
  invFun p := (p.1 * (1 + r), p.2 * r)
  left_inv p := Prod.ext (div_mul_cancel₀ _ (by positivity)) (div_mul_cancel₀ _ hr.ne')
  right_inv p :=
    Prod.ext (mul_div_cancel_right₀ _ (by positivity)) (mul_div_cancel_right₀ _ hr.ne')
  continuous_toFun := (continuous_fst.div_const _).prodMk (continuous_snd.div_const _)
  continuous_invFun := (continuous_fst.mul_const _).prodMk (continuous_snd.mul_const _)

private theorem rescale_norm (r : ℝ) (hr : 0 < r) (p : Plane) :
    ‖rescale r hr p‖ = max (|p.1| / (1 + r)) (|p.2| / r) := by
  change ‖(p.1 / (1 + r), p.2 / r)‖ = _
  rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
  simp only [abs_div, abs_of_pos hr, abs_of_pos (show 0 < 1 + r by positivity)]

theorem rectangle (r : ℝ) (hr : 0 < r) (hr1 : r < 1) :
    ∃ H : Sphere ≃ₜ Sphere,
      {x | height x ≤ r} = H ⁻¹' (((↑) : Plane → Sphere) '' Metric.closedBall (0 : Plane) 1) ∧
      {x | height x < r} = H ⁻¹' inner := by
  have hx : 0 < 1 + r := by positivity
  refine ⟨(rescale r hr).onePointCongr, ?_, ?_⟩
  · apply Set.ext
    intro x
    rw [Set.mem_ofPred_eq, Set.mem_preimage, Homeomorph.onePointCongr_apply]
    induction x using OnePoint.rec with
    | infty => simp [not_le_of_gt hr1]
    | coe p =>
      rw [OnePoint.map_some, OnePoint.coe_injective.mem_set_image, Metric.mem_closedBall,
        dist_zero_right, rescale_norm, max_le_iff, div_le_iff₀ hx, div_le_iff₀ hr,
        one_mul, one_mul, height_coe, min_le_iff, or_iff_right (not_le_of_gt hr1),
        max_le_iff, sub_le_iff_le_add, add_comm r]
  · apply Set.ext
    intro x
    rw [Set.mem_ofPred_eq, Set.mem_preimage, Homeomorph.onePointCongr_apply, inner]
    induction x using OnePoint.rec with
    | infty => simp [not_lt_of_ge hr1.le]
    | coe p =>
      rw [OnePoint.map_some, OnePoint.coe_injective.mem_set_image, Metric.mem_ball,
        dist_zero_right, rescale_norm, max_lt_iff, div_lt_iff₀ hx, div_lt_iff₀ hr,
        one_mul, one_mul, height_coe, min_lt_iff, or_iff_right (not_lt_of_ge hr1.le),
        max_lt_iff, sub_lt_iff_lt_add, add_comm r]

end Db666.D2Plane

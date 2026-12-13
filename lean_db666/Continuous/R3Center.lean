import D2SphereChart

/-!
# Moving a point inside the unit square

Translate the center by the given vector, tapering the displacement
linearly to zero at the boundary. The displacement is a strict
contraction. Surjectivity reduces to one intermediate value problem
along a segment parallel to that vector.
-/

open Set

namespace Db666.R3

open D2Plane

theorem move_center {q : Plane} (hq : ‖q‖ < 1) :
    ∃ H : Plane ≃ₜ Plane, H 0 = q ∧ ∀ x : Plane, 1 ≤ ‖x‖ → H x = x := by
  let w (x : Plane) := max (1 - ‖x‖) 0
  have cw : Continuous w := (continuous_const.sub continuous_id.norm).max continuous_const
  have lip : LipschitzWith ‖q‖₊ (fun x : Plane => w x • q) := by
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    rw [dist_eq_norm, dist_eq_norm, ← sub_smul, norm_smul, Real.norm_eq_abs,
      coe_nnNorm, mul_comm]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg q)
    refine (abs_max_sub_max_le_abs _ _ _).trans ?_
    rw [sub_sub_sub_cancel_left, abs_sub_comm]
    exact abs_norm_sub_norm_le x y
  let F (x : Plane) := x + w x • q
  have anti := AntilipschitzWith.id.add_lipschitzWith lip
    (by rw [inv_one]; exact NNReal.coe_lt_coe.mp hq)
  have onto : Function.Surjective F := by
    intro y
    let g (t : ℝ) := w (y - t • q)
    have cg : Continuous g := cw.comp (continuous_const.sub (continuous_id.smul continuous_const))
    have lo : id (0 : ℝ) ≤ g 0 := le_max_right ..
    have hi : g 1 ≤ id (1 : ℝ) := max_le (sub_le_self _ (norm_nonneg _)) zero_le_one
    obtain ⟨t,_,ht⟩ := isPreconnected_Icc.intermediate_value₂
      (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
      continuous_id.continuousOn cg.continuousOn lo hi
    change t = w (y - t • q) at ht
    exact ⟨y - t • q, by dsimp only [F]; rw [← ht, sub_add_cancel]⟩
  have homeo : IsHomeomorph F := isHomeomorph_iff_isEmbedding_surjective.mpr
    ⟨anti.isEmbedding (continuous_id.add lip.continuous), onto⟩
  refine ⟨homeo.homeomorph F, ?_, fun x hx => ?_⟩
  · change F 0 = q
    simp [F, w]
  · change F x = x
    dsimp only [F, w]
    rw [max_eq_right (sub_nonpos.mpr hx), zero_smul, add_zero]

end Db666.R3

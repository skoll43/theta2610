import D2Straight

/-!
# Positive vertical rescaling of a straightened path

The two oriented cut edges stay fixed pointwise. Each outgoing ray keeps
its parameter and its horizontal component, while its vertical component
is multiplied by the common positive factor.
-/

open scoped unitInterval

namespace Db666.D2Geometry

open D2Plane D2Incidence ContinuousCrossingOrder

noncomputable def verticalScale (M : ℝ) (hm : 0 < M) : Sphere ≃ₜ Sphere :=
  Homeomorph.onePointCongr
    { toFun := fun p : Plane => (p.1, M * p.2)
      invFun := fun p : Plane => (p.1, p.2 / M)
      left_inv := fun p => Prod.ext rfl (mul_div_cancel_left₀ p.2 hm.ne')
      right_inv := fun p => Prod.ext rfl (mul_div_cancel₀ p.2 hm.ne')
      continuous_toFun := continuous_fst.prodMk (continuous_snd.const_mul M)
      continuous_invFun := continuous_fst.prodMk (continuous_snd.div_const M) }

@[simp] theorem verticalScale_coe (M : ℝ) (hm : 0 < M) (x y : ℝ) :
    verticalScale M hm ((x, y) : Plane) = ((x, M * y) : Plane) := rfl

theorem verticalScale_sign (M : ℝ) (hm : 0 < M) (y : ℝ) :
    (0 < M * y ↔ 0 < y) ∧ (M * y = 0 ↔ y = 0) ∧ (M * y < 0 ↔ y < 0) := by
  refine ⟨mul_pos_iff_of_pos_left hm, mul_eq_zero.trans (or_iff_right hm.ne'), ?_⟩
  constructor
  · intro h
    exact lt_of_not_ge fun hy => h.not_ge (mul_nonneg hm.le hy)
  · exact mul_neg_of_pos_of_neg hm

theorem RadialBranch.scale {α : Type} [Preorder α] {g : α → Sphere} {t : α} {x : ℝ}
    (hg : RadialBranch g t x) (M : ℝ) (hm : 0 < M) :
    RadialBranch (verticalScale M hm ∘ g) t x := by
  intro h
  obtain ⟨w, hw, dx, dy, speed, hd, hz, inc, ray⟩ := hg h
  refine ⟨w, hw, dx, M * dy, speed, ?_, hz, inc, ?_⟩
  · exact hd.imp (mul_ne_zero hm.ne') id
  · intro z hzw
    rw [Function.comp_apply, ray z hzw, verticalScale_coe, mul_left_comm M (speed z)]

theorem Radial.scale {g : I → Sphere} {t : I} (hg : Radial g t) (M : ℝ) (hm : 0 < M) :
    Radial (verticalScale M hm ∘ g) t := by
  obtain ⟨cont, x, hx, origin, right, left⟩ := hg
  refine ⟨(verticalScale M hm).continuous.continuousAt.comp cont, x, hx, ?_,
    right.scale M hm, left.scale M hm⟩
  rw [Function.comp_apply, origin, verticalScale_coe, mul_zero]

variable {S : S2JordanSchoenfliesModel} {G : SimpleGraphFin}
variable [TopologicalSpace S.Point] {T : TopologicalS2Thrackle S G}
variable {P : ParameterizedEdges T} {c : Cut G}

noncomputable def Straight.scale (A : Straight P c) (M : ℝ) (hm : 0 < M) : Straight P c where
  φ := A.φ.trans (verticalScale M hm)
  first t := by rw [Homeomorph.trans_apply, A.first, verticalScale_coe, mul_zero]
  second t := by rw [Homeomorph.trans_apply, A.second, verticalScale_coe, mul_zero]
  radial e he t ht := (A.radial e he t ht).scale M hm

@[simp] theorem Straight.scale_apply (A : Straight P c) (M : ℝ) (hm : 0 < M) (p : S.Point) :
    (A.scale M hm).φ p = verticalScale M hm (A.φ p) := rfl

end Db666.D2Geometry

import R3Pole
import R3Center
import R3Collar

/-!
# Filling the empty side in a finite chart

After extending a chosen boundary identification, connectedness places
the entire residual drawing strictly on the same side of the unit rim.
If that side is the inside, move a free point there to the origin. Two
changes of puncture then give an honest homeomorphism of the plane.
-/

open Set OnePoint
open scoped unitInterval

namespace Db666.R3

open D2Plane D2Geometry SphereReduction Theta2610Encoder

variable {U : Drawing} {A : Chart U} {t : Triple} {ht : t.Valid}

theorem residual_sides (free : Free (read A) t) (F : Plane ≃ₜ Plane)
    (bd : ∀ x, ‖F x‖ = 1 ↔ x ∈ triangle A ht) :
    (∀ x ∈ drawing A \ triangle A ht, 1 < ‖F x‖) ∨
    (∀ x ∈ drawing A \ triangle A ht, ‖F x‖ < 1) := by
  by_cases h : ∀ x ∈ drawing A \ triangle A ht, 1 < ‖F x‖
  · exact .inl h
  push Not at h
  obtain ⟨x,hx,small⟩ := h
  refine .inr fun y hy => lt_of_not_ge fun big => ?_
  have connected := (residual_connected A (Concrete.exactArcs U) ht free).isPreconnected
  obtain ⟨w,hw,eq⟩ := connected.intermediate_value hx hy F.continuous.norm.continuousOn
    (show (1 : ℝ) ∈ Icc ‖F x‖ ‖F y‖ from ⟨small,big⟩)
  exact hw.2 ((bd _).mp eq)

private theorem center_free (A : Chart U) (F : Plane ≃ₜ Plane) :
    ∃ (p : Plane) (G : Plane ≃ₜ Plane), p ∉ drawing A ∧ G p = 0 ∧
      (∀ x, 1 ≤ ‖F x‖ → G x = F x) ∧ (∀ x, ‖F x‖ < 1 → ‖G x‖ < 1) := by
  obtain ⟨p,hp,off⟩ := avoid_drawing A (isOpen_lt F.continuous.norm (continuous_const (y := (1 : ℝ))))
    ⟨F.symm 0,by simp⟩
  obtain ⟨H,atZero,fixes⟩ := move_center (q := F p) hp
  refine ⟨p,F.trans H.symm,off,H.symm_apply_eq.mpr atZero.symm,
    fun x hx => H.symm_apply_eq.mpr (fixes _ hx).symm,?_⟩
  intro x hx
  change ‖H.symm (F x)‖ < 1
  by_contra! outside
  have eq := (fixes _ outside).symm.trans (H.apply_symm_apply _)
  rw [eq] at outside
  exact hx.not_ge outside

private theorem invert_chart (p : Plane) (G : Plane ≃ₜ Plane) (zero : G p = 0) :
    ∃ J : Plane ≃ₜ Plane, ∀ x : Plane, x ≠ p → J (repoint p x) = invert (G x) := by
  let K := G.onePointCongr.trans squareInversion
  have kp : K p = ∞ := by
    rw [show K p = squareInversion (G p) from rfl,zero,squareInversion_coe,outward_zero]
  have fix : ((puncture p).symm.trans K) ∞ = ∞ := by
    rw [Homeomorph.trans_apply, ← puncture_center p, Homeomorph.symm_apply_apply, kp]
    exact (puncture_center p).symm
  obtain ⟨J,eq⟩ := plane_restriction _ fix
  refine ⟨J,fun x ne => OnePoint.coe_injective ?_⟩
  rw [eq, ← puncture_coe ne, Homeomorph.trans_apply, Homeomorph.symm_apply_apply,
    show K x = squareInversion (G x) from rfl, squareInversion_coe, outward,
    ite_eq_right (show G x ≠ 0 from fun h => ne (G.injective (h.trans zero.symm)))]

theorem recharted_triangle {p : Plane} (off : p ∉ drawing A) (ht : t.Valid) :
    triangle (recharted A off) ht = repoint p '' triangle A ht := by
  simp only [triangle,side,image_union,image_image]
  rfl

theorem recharted_drawing {p : Plane} (off : p ∉ drawing A) :
    drawing (recharted A off) = repoint p '' drawing A := by
  simp only [drawing, image_iUnion, ← range_comp]
  rfl

theorem inside_disk {F : Plane ≃ₜ Plane} (bd : ∀ x, ‖F x‖ = 1 ↔ x ∈ triangle A ht)
    (inside : ∀ x ∈ drawing A \ triangle A ht, ‖F x‖ < 1) :
    ∃ (p : Plane) (off : p ∉ drawing A) (S : Square (recharted A off) ht),
      ∀ x ∈ triangle A ht, S.F (repoint p x) = F x := by
  obtain ⟨p,G,off,zero,fixed,stays⟩ := center_free A F
  obtain ⟨J,eq⟩ := invert_chart p G zero
  have ne {x : Plane} (h : x ∈ drawing A) : x ≠ p := fun e => off (e ▸ h)
  have same {x : Plane} (h : x ∈ triangle A ht) : J (repoint p x) = F x := by
    have unit := (bd x).mpr h
    rw [eq _ (ne (triangle_subset A ht h)),fixed x unit.ge,invert,unit,inv_one,one_pow,one_smul]
  have boundary (z : Plane) : ‖J z‖ = 1 ↔ z ∈ triangle (recharted A off) ht := by
    rw [recharted_triangle]
    constructor
    · intro h
      have mem : F.symm (J z) ∈ triangle A ht :=
        (bd _).mp (by rwa [Homeomorph.apply_symm_apply])
      exact ⟨_,mem,J.injective ((same mem).trans (F.apply_symm_apply _))⟩
    · rintro ⟨x,hx,rfl⟩
      rw [same hx,bd]
      exact hx
  refine ⟨p,off,⟨J,boundary,?_⟩,fun x hx => same hx⟩
  rw [recharted_drawing,recharted_triangle]
  rintro _ ⟨⟨x,hx,rfl⟩,outside⟩
  have pos : 0 < ‖G x‖ := norm_pos_iff.mpr fun h => ne hx (G.injective (h.trans zero.symm))
  rw [eq _ (ne hx),norm_invert,one_lt_inv₀ pos]
  exact stays _ (inside _ ⟨hx,fun h => outside ⟨x,h,rfl⟩⟩)

end Db666.R3

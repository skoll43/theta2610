import R3Boundary
import D2ExteriorTurn

/-!
# Changing the puncture without changing local handedness

Reflect after inversion, so that each tripod based on the drawing
keeps its real-valued turn, even if the old puncture was in the face.
-/

open Set OnePoint
open scoped unitInterval

namespace Db666.R3

open D2Geometry D2Plane SphereReduction Theta2610Encoder

theorem plane_restriction (H : Sphere ≃ₜ Sphere) (fixes : H ∞ = ∞) :
    ∃ J : Plane ≃ₜ Plane, ∀ x : Plane, (J x : Sphere) = H x := by
  have finite (G : Sphere ≃ₜ Sphere) (atInfinity : G ∞ = ∞) :
      ∃ f : Plane → Plane, Continuous f ∧ ∀ x : Plane, (f x : Sphere) = G x := by
    choose f eq using fun x : Plane =>
      ne_infty_iff_exists.mp (show G x ≠ ∞ from fun h =>
        coe_ne_infty x (G.injective (h.trans atInfinity.symm)))
    refine ⟨f, isOpenEmbedding_coe.isEmbedding.continuous_iff.mpr ?_,eq⟩
    rw [show OnePoint.some ∘ f = G ∘ OnePoint.some from funext eq]
    exact G.continuous.comp OnePoint.continuous_coe
  obtain ⟨f,cf,ef⟩ := finite H fixes
  obtain ⟨g,cg,eg⟩ := finite H.symm (H.symm_apply_eq.mpr fixes.symm)
  have gf (x : Plane) : g (f x) = x := coe_injective
    ((eg _).trans ((congrArg H.symm (ef x)).trans (H.symm_apply_apply _)))
  have fg (x : Plane) : f (g x) = x := coe_injective
    ((ef _).trans ((congrArg H (eg x)).trans (H.apply_symm_apply _)))
  exact ⟨⟨⟨f,g,gf,fg⟩,cf,cg⟩,ef⟩

noncomputable def puncture (p : Plane) : Sphere ≃ₜ Sphere :=
  ((Homeomorph.addRight (-p)).onePointCongr.trans squareInversion).trans M.onePointCongr

noncomputable def repoint (p x : Plane) : Plane := M (invert (x + -p))

theorem puncture_center (p : Plane) : puncture p p = ∞ := by
  simp only [puncture, Homeomorph.trans_apply, Homeomorph.onePointCongr_apply,
    map_some, show ∀ z : Plane, Homeomorph.addRight (-p) z = z + -p from fun _ => rfl, add_neg_cancel, squareInversion_coe, outward_zero]
  rfl

theorem puncture_coe {p x : Plane} (ne : x ≠ p) : puncture p x = (repoint p x : Sphere) := by
  have nz : x + -p ≠ 0 := by simpa only [← sub_eq_add_neg, sub_ne_zero] using ne
  simp only [puncture, Homeomorph.trans_apply, Homeomorph.onePointCongr_apply,
    map_some, show ∀ z : Plane, Homeomorph.addRight (-p) z = z + -p from fun _ => rfl, squareInversion_coe, outward, ite_eq_right nz, repoint]

variable {U : Drawing} (A : Chart U) {p : Plane}

noncomputable def recharted (off : p ∉ drawing A) : Chart U where
  ψ := A.ψ.trans (puncture p)
  path e t := repoint p (A.path e t)
  realize e t := by
    rw [Homeomorph.trans_apply, A.realize]
    exact puncture_coe (fun eq => off (mem_iUnion.mpr ⟨e,t,eq⟩))

theorem repoint_turn (off : p ∉ drawing A) {f g h : I → Plane}
    (hf : ∀ s, f s ∈ drawing A) (hg : ∀ s, g s ∈ drawing A) (hh : ∀ s, h s ∈ drawing A)
    (a : Tripod f g h) :
    ∃ b : Tripod (repoint p ∘ f) (repoint p ∘ g) (repoint p ∘ h), b.turn = a.turn := by
  let T := Homeomorph.addRight (-p)
  have nz {k : I → Plane} (hk : ∀ s, k s ∈ drawing A) (s : I) : (T ∘ k) s ≠ 0 := by
    change k s + -p ≠ 0
    rw [← sub_eq_add_neg,sub_ne_zero]
    exact fun eq => off (eq ▸ hk s)
  obtain ⟨b,eq⟩ := Exterior.reflected_inversion (a.map T) (nz hf) (nz hg) (nz hh)
  exact ⟨b,eq.trans (a.turn_map (IsotopicToId.translate _))⟩

/-- In any nonempty open patch there is a point away from all 18 arcs. -/
theorem avoid_drawing {W : Set Plane} (op : IsOpen W) (ne : W.Nonempty) :
    ∃ p ∈ W, p ∉ drawing A := by
  have thin : IsNowhereDense (drawing A) := by
    apply IsNowhereDense.iUnion
    intro e
    exact (arc_nowhere_dense (OnePoint.continuous_coe.comp (A.continuous e))
      (OnePoint.coe_injective.comp (A.injective e))).mono
      (by rintro _ ⟨t,rfl⟩; exact ⟨t,rfl⟩)
  by_contra! full
  obtain ⟨p,hp⟩ := ne
  have m : p ∈ interior (closure (drawing A)) :=
    interior_maximal (show W ⊆ closure (drawing A) from fun x hx => subset_closure (full x hx)) op hp
  rw [show interior (closure (drawing A)) = ∅ from thin] at m
  exact m

end Db666.R3

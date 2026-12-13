import R3Boundary
import Schoenflies.Curve

/-!
# Transport of the relative theorem to the product plane

Only the topology is transported. In particular the unit rim used by
the thrackle proof is still a square for the maximum norm.
-/

open Set
open scoped unitInterval

namespace Db666.R3

open D2Plane

noncomputable def euclideanPlane : Plane ≃ₜ Schoenflies.Plane :=
  (Homeomorph.piFinTwo fun _ => ℝ).symm.trans (PiLp.homeomorph 2 (fun _ : Fin 2 => ℝ)).symm

theorem euclidean_jordan {C : Set Plane} (h : Nonempty (UnitAddCircle ≃ₜ ↥C)) :
    Schoenflies.IsJordanCurve (euclideanPlane '' C) := by
  obtain ⟨k⟩ := h
  let j := k.trans (euclideanPlane.image C)
  let f := fun r : ℝ => (j (r : UnitAddCircle)).val
  have ct : Continuous f := continuous_subtype_val.comp (j.continuous.comp
    (AddCircle.continuous_mk' _))
  refine ⟨f,⟨ct.continuousOn,?_,?_⟩,?_⟩
  · have eq : ((0 : ℝ) : UnitAddCircle) = ((1 : ℝ) : UnitAddCircle) := by
      simpa using (AddCircle.coe_add_period (1 : ℝ) 0).symm
    exact congrArg (fun t => (j t).val) eq
  · have inj : InjOn ((↑) : ℝ → UnitAddCircle) (Ico 0 1) := by
      simpa only [zero_add] using AddCircle.injOn_coe_Ico (1 : ℝ) 0
    exact fun _ hx _ hy eq => inj hx hy (j.injective (Subtype.ext eq))
  · refine Subset.antisymm (image_subset_iff.mpr fun t _ => (j _).property) ?_
    intro x hx
    obtain ⟨a,ha⟩ := j.surjective ⟨x,hx⟩
    have cover := AddCircle.coe_image_Ico_eq (1 : ℝ) 0
    rw [zero_add] at cover
    obtain ⟨t,ht,rfl⟩ := (show a ∈ ((↑) : ℝ → UnitAddCircle) '' Ico 0 1 by
      rw [cover]; exact mem_univ _)
    exact ⟨t,Ico_subset_Icc_self ht,congrArg Subtype.val ha⟩

theorem relative_of_euclidean
    (ext : ∀ {C D : Set Schoenflies.Plane}, Schoenflies.IsJordanCurve C →
      Schoenflies.IsJordanCurve D → ∀ e : ↥C ≃ₜ ↥D,
        ∃ F : Schoenflies.Plane ≃ₜ Schoenflies.Plane, ∀ z : ↥C, F z = e z) :
    RelativeSchoenflies := by
  intro C D hC hD e
  let H := euclideanPlane
  let g := ((H.image C).symm.trans e).trans (H.image D)
  obtain ⟨F,h⟩ := ext (euclidean_jordan hC) (euclidean_jordan hD) g
  refine ⟨(H.trans F).trans H.symm,fun z => H.symm_apply_eq.mpr ?_⟩
  have eq := h (H.image C z)
  dsimp only [g,Homeomorph.trans_apply] at eq
  rw [Homeomorph.symm_apply_apply] at eq
  exact eq

end Db666.R3

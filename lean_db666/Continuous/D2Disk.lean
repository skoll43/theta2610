import D2Rectangle

/-!
# The two disks of a cut along a straightened path

The strict and weak sublevels are pulled back by the same homeomorphism.
Compactness of the closed square prevents the closure of the open square
from picking up the point at infinity.
-/

namespace Db666.D2Plane

structure DiskPair {X : Type} [TopologicalSpace X] (h : X → ℝ) (r : ℝ) : Prop where
  inset : Nonempty (↥{x | h x ≤ r} ≃ₜ ↥(Metric.closedBall (0 : Plane) 1))
  outset : Nonempty (↥{x | r ≤ h x} ≃ₜ ↥(Metric.closedBall (0 : Plane) 1))
  interior_in : interior {x | h x ≤ r} = {x | h x < r}
  interior_out : interior {x | r ≤ h x} = {x | r < h x}
  frontier_in : frontier {x | h x ≤ r} = {x | h x = r}
  frontier_out : frontier {x | r ≤ h x} = {x | h x = r}

private def square : Set Sphere :=
  ((↑) : Plane → Sphere) '' Metric.closedBall (0 : Plane) 1

private theorem square_interior : interior square = inner := by
  unfold square inner
  rw [← interior_closedBall (0 : Plane) one_ne_zero]
  apply Set.Subset.antisymm _ (OnePoint.isOpenMap_coe.image_interior_subset _)
  intro x hx
  obtain ⟨p, _, rfl⟩ := interior_subset hx
  refine ⟨p, ?_, rfl⟩
  have h : p ∈ ((↑) : Plane → Sphere) ⁻¹'
      interior (((↑) : Plane → Sphere) '' Metric.closedBall (0 : Plane) 1) := hx
  rw [OnePoint.isOpenMap_coe.preimage_interior_eq_interior_preimage
    OnePoint.continuous_coe, Set.preimage_image_eq _ OnePoint.coe_injective] at h
  exact h

private theorem inner_closure : closure inner = square := by
  apply Set.Subset.antisymm
  · exact closure_minimal (Set.image_mono Metric.ball_subset_closedBall)
      ((isCompact_closedBall (0 : Plane) 1).image OnePoint.continuous_coe).isClosed
  · unfold square
    rw [← closure_ball (0 : Plane) one_ne_zero]
    exact image_closure_subset_closure_image OnePoint.continuous_coe

private theorem disk_preimage {X : Type} [TopologicalSpace X] (e : X ≃ₜ Sphere)
    {s : Set Sphere} {u : Set X} (hu : u = e ⁻¹' s)
    (hd : Nonempty (↥s ≃ₜ ↥(Metric.closedBall (0 : Plane) 1))) :
    Nonempty (↥u ≃ₜ ↥(Metric.closedBall (0 : Plane) 1)) := by
  subst u
  obtain ⟨d⟩ := hd
  exact ⟨(e.subtype (p := fun x => e x ∈ s) (q := fun y => y ∈ s) (fun _ => Iff.rfl)).trans d⟩

theorem disk_pair {X : Type} [TopologicalSpace X] (φ : X ≃ₜ Sphere)
    (r : ℝ) (hr : 0 < r) (hr1 : r < 1) : DiskPair (height ∘ φ) r := by
  obtain ⟨H, weak, strict⟩ := rectangle r hr hr1
  let h := height ∘ φ
  let e := φ.trans H
  have hle : {x | h x ≤ r} = e ⁻¹' square :=
    congrArg (fun s => φ ⁻¹' s) weak
  have hlt : {x | h x < r} = e ⁻¹' inner :=
    congrArg (fun s => φ ⁻¹' s) strict
  have hge : {x | r ≤ h x} = {x | h x < r}ᶜ := by ext x; simp
  have inside : interior {x | h x ≤ r} = {x | h x < r} := by
    rw [hle, ← e.preimage_interior, square_interior, hlt]
  have outside : interior {x | r ≤ h x} = {x | r < h x} := by
    rw [hge, interior_compl, hlt, ← e.preimage_closure, inner_closure, ← hle]
    ext x
    simp
  have hc : Continuous h := height_continuous.comp φ.continuous
  refine ⟨disk_preimage e hle ?_, disk_preimage e (s := innerᶜ) ?_ exterior_disk,
    inside, outside, ?_, ?_⟩
  · exact ⟨(OnePoint.isOpenEmbedding_coe.isEmbedding.homeomorphImage
      (Metric.closedBall (0 : Plane) 1)).symm⟩
  · rw [hge, hlt, Set.preimage_compl]
  · rw [(isClosed_le hc continuous_const).frontier_eq, inside]
    ext x
    simp [h, le_antisymm_iff]
  · rw [(isClosed_le continuous_const hc).frontier_eq, outside]
    ext x
    simp [h, le_antisymm_iff, and_comm]

end Db666.D2Plane

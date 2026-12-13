import R3WindowSite
import R3Squeeze
import R3StraightModel

/-!
# From local straight traces to a full replacement site

After straightening the roof, a single positive compression sends
the entire closed square into the given neighbourhood of the closed
triangle. The three line tests are invariant under this compression.
-/

open Set Filter Topology
open scoped unitInterval

namespace Db666.R3

open D2Geometry D2Plane SphereReduction Theta2610Encoder Template

variable {U : Drawing}

def GoodAt (A : Chart U) (t : Triple) (J : Plane ≃ₜ Plane) (z : Plane) : Prop :=
  (∀ i : Strand, J z ∈ range (A.path (label t i)) ↔ OnLine i z) ∧
  (∀ e : Edge, t.Outside e → J z ∉ range (A.path e)) ∧
  (∀ (e : Edge) (s : I), s = 0 ∨ s = 1 → A.path e s ≠ J z)

/-- A single scale works simultaneously for all points of the square,
even if the original neighbourhoods have different sizes. -/
theorem squeeze_square {P : Plane → Prop}
    (good : ∀ z : Plane, level true z ≤ 0 → ∀ᶠ w in 𝓝 z, P w) :
    ∃ e : ℝ, ∃ he : 0 < e, ∀ z ∈ Metric.closedBall (0 : Plane) 4,
      P (squeeze e he (flatten z)) := by
  have cc : Continuous (fun p : ℝ × Plane => (p.1, flatten p.2)) :=
    continuous_fst.prodMk (flatten.continuous.comp continuous_snd)
  have ct := squeeze_continuous.comp cc
  let V := interior {z | P z}
  have cover : {(0 : ℝ)} ×ˢ Metric.closedBall (0 : Plane) 4 ⊆
      ((fun p : ℝ × Plane => squeezeMap p.1 p.2) ∘ (fun p => (p.1, flatten p.2))) ⁻¹' V := by
    rintro ⟨e,z⟩ ⟨he,_⟩
    change e = 0 at he
    change squeezeMap e (flatten z) ∈ V
    rw [he, Template.squeeze_zero]
    exact mem_interior_iff_mem_nhds.mpr (good _ (project_mem _))
  obtain ⟨u,v,op,_,zero,box,tube⟩ := generalized_tube_lemma isCompact_singleton
    (isCompact_closedBall _ _) (isOpen_interior.preimage ct) cover
  have near : ∀ᶠ e in 𝓝[>] (0 : ℝ), e ∈ u :=
    nhdsWithin_le_nhds (op.mem_nhds (zero (mem_singleton _)))
  obtain ⟨e,hu,he⟩ := (near.and eventually_mem_nhdsWithin).exists
  refine ⟨e,he,fun z hz => ?_⟩
  have h := tube (show (e,z) ∈ u ×ˢ v from ⟨hu,box hz⟩)
  change squeezeMap e (flatten z) ∈ V at h
  have hh : squeezeMap e (flatten z) ∈ {z | P z} := interior_subset h
  exact hh

/-- Extra information carried by the same compression. The closed
square avoids all other edges and its placement agrees with J on
the full triangle, including every marked parameter on its rim. -/
theorem compress_window {A : Chart U} {t : Triple} (J : Plane ≃ₜ Plane)
    (good : ∀ z : Plane, level true z ≤ 0 → ∀ᶠ w in 𝓝 z, GoodAt A t J w) :
    ∃ K : Plane ≃ₜ Plane, (∀ z, level true z ≤ 0 → K z = J z) ∧
      Nonempty (Window A t K) ∧
      (∀ e : Edge, t.Outside e → Disjoint (range (A.path e)) (K '' Metric.closedBall 0 4)) ∧
      (∀ e : Edge, ∀ s : I, s = 0 ∨ s = 1 → A.path e s ∉ K '' Metric.closedBall 0 4) := by
  obtain ⟨e,he,all⟩ := squeeze_square good
  let K := (flatten.trans (squeeze e he)).trans J
  have ends : ∀ f : Edge, ∀ s : I, s = 0 ∨ s = 1 → A.path f s ∉ K '' Metric.closedBall 0 4 := by
    rintro f s hs ⟨z,hz,eq⟩
    exact (all z hz).2.2 f s hs eq.symm
  refine ⟨K,?_,window_of_traces A K ?_ ends,?_,ends⟩
  · intro z hz
    have bounds : |z.1| ≤ phase true * z.2 ∧ phase true * z.2 ≤ 1 := by
      simpa only [level,max_le_iff,sub_nonpos] using hz
    have small := bounds.1.trans (bounds.2.trans (show (1:ℝ) ≤ 2 by norm_num))
    simp only [K,Homeomorph.trans_apply,flatten_fixed small,squeeze_fixed e he hz]
  · intro i z hz
    have axis : OnLine i (squeeze e he (flatten z)) ↔ OnLine i (flatten z) := by
      obtain ⟨up,down,middle⟩ := squeeze_axis e he (flatten z)
      cases i
      · exact up
      · exact down
      · exact middle
    exact ((all z hz).1 i).trans (axis.trans (flatten_iff i z hz).symm)
  · intro f out
    apply disjoint_left.mpr
    rintro _ mem ⟨z,hz,rfl⟩
    exact (all z hz).2.1 f out mem

theorem compress_site {A : Chart U} {t : Triple} (ht : t.Valid) (J : Plane ≃ₜ Plane)
    (good : ∀ z : Plane, level true z ≤ 0 → ∀ᶠ w in 𝓝 z, GoodAt A t J w) :
    Nonempty (Site t A) := by
  obtain ⟨K,_,⟨W⟩,out,_⟩ := compress_window J good
  exact W.site ht fun f hf => (out f hf).mono_right (image_mono Metric.ball_subset_closedBall)

end Db666.R3

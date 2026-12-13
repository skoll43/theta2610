import R3Simultaneous
import R3FitWindow

/-!
# Keeping the prescribed parametrizations while changing the square

A new placement agrees with the original alignment on the marked rim.
The bounded side is forced, so the placement is still an alignment for
every square isolating this face. Choose one whose outer cut square is
exactly the working square of the replacement.
-/

open Set
open scoped unitInterval

namespace Db666.R3

open D2Geometry D2Plane SphereReduction Theta2610Encoder Template

variable {U : Drawing} {A : Chart U} {t : Triple} {ht : t.Valid} {S : Square A ht}
    {J : Plane ≃ₜ Plane}

theorem Alignment.change (L : Alignment S true)
    (same : ∀ z, level true z = 0 → J z = L.J z) (T : Square A ht) :
    ∃ M : Alignment T true, M.J = J := by
  have bd (z : Plane) : level true z = 0 ↔ J z ∈ triangle A ht := by
    constructor
    · intro h
      rw [same z h]
      exact (L.boundary z).mp h
    · intro h
      have rim : level true (L.J.symm (J z)) = 0 :=
        (L.boundary _).mpr (by rwa [Homeomorph.apply_symm_apply])
      have eq := J.injective ((same _ rim).trans (L.J.apply_symm_apply _))
      rwa [eq] at rim
  have mark {z : Plane} (h : z ∈ (modelTriangle true).carrier) : J z = L.J z :=
    same _ ((level_rim true z).mpr ((mem_modelTriangle true z).mp h))
  refine ⟨⟨J,fun u => (mark ((modelTriangle true).mem_f u)).trans (L.up u),
    fun u => (mark ((modelTriangle true).mem_g u)).trans (L.down u),
    fun u => (mark ((modelTriangle true).mem_h u)).trans (L.middle u),bd,?_⟩,rfl⟩
  let K := T.F.symm.trans J.symm
  have rim (z : Plane) : level true (K z) = 0 ↔ ‖z‖ = 1 := by
    rw [bd,← T.boundary]
    simp only [K,Homeomorph.trans_apply,Homeomorph.apply_symm_apply]
  intro z
  simpa only [K,Homeomorph.trans_apply,Homeomorph.symm_apply_apply] using
    level_inside K rim (T.F (J z))

theorem Alignment.reframe (L : Alignment S true) (H : Plane ≃ₜ Plane)
    (rim : ∀ z, ‖H z‖ = 1 ↔ level true z = 0)
    (box : ∀ z, ‖H z‖ ≤ 4 ↔ ‖z‖ ≤ 4) :
    ∃ T : Square A ht, ∀ z : Plane, ‖T.F (L.J z)‖ ≤ 4 ↔ ‖z‖ ≤ 4 := by
  let K := L.J.symm.trans H
  have bd (x : Plane) : ‖K x‖ = 1 ↔ x ∈ triangle A ht := by
    rw [Homeomorph.trans_apply,rim,L.boundary,L.J.apply_symm_apply]
  have edge (z : Plane) : level true (H.symm z) = 0 ↔ ‖z‖ = 1 := by
    rw [← rim,H.apply_symm_apply]
  refine ⟨⟨K,bd,?_⟩,?_⟩
  · intro x hx
    have ne : ‖K x‖ ≠ 1 := mt (bd x).mp hx.2
    apply lt_of_le_of_ne _ ne.symm
    by_contra! lt
    have inside := (level_inside H.symm edge (K x)).mpr lt
    rw [Homeomorph.trans_apply,H.symm_apply_apply,L.inside,L.J.apply_symm_apply] at inside
    exact inside.not_ge (S.one_le hx.1)
  · intro z
    change ‖H (L.J.symm (L.J z))‖ ≤ 4 ↔ ‖z‖ ≤ 4
    rw [L.J.symm_apply_apply,box]

theorem Alignment.extensions_with_frame (L : Alignment S true) (sf : RelativeSchoenflies)
    (free : Free (read A) t) (H : Plane ≃ₜ Plane)
    (rim : ∀ z, ‖H z‖ = 1 ↔ level true z = 0)
    (box : ∀ z, ‖H z‖ ≤ 4 ↔ ‖z‖ ≤ 4) :
    ∃ N : Neighborhood A ht, ∃ X : Extensions N, X.b = true ∧
      ∀ z, level true z = 0 → X.L.J z = L.J z := by
  obtain ⟨K,keep,good⟩ := L.straight_near free (patch_upper sf)
  obtain ⟨G,fix,⟨W⟩,out,ends⟩ := compress_window K good
  have same (z : Plane) (hz : level true z = 0) : G z = L.J z :=
    (fix z hz.le).trans (keep z hz)
  obtain ⟨M,eq⟩ := L.change same S
  obtain ⟨T,frame⟩ := M.reframe H rim box
  rw [eq] at frame
  obtain ⟨N,_,F,j,b⟩ := W.fit_neighborhood T frame out ends
  obtain ⟨D,d⟩ := L.change same N.square
  have central (i : Strand) := F.central i
  rw [j,b] at central
  have small := F.small
  have away := F.away
  rw [j,← d] at small away
  refine ⟨N,⟨true,D,?_,small,away⟩,rfl,?_⟩
  · intro i
    rw [image_sdiff D.J.injective,D.side_image,d,central]
  · intro z hz
    exact (congrFun (congrArg DFunLike.coe d) z).trans (same z hz)

end Db666.R3

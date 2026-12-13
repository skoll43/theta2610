import R3Disk
import R3Rechart
import R3SixEnds

/-!
# A prescribed boundary and six separated exterior tails

The change of chart takes place on the original sphere. In particular
all crossing parameters, including those on the three chosen edges, are
unchanged. The boundary identification is read at the original points
of the triangle via the common edge parametrizations.
-/

open Set
open scoped unitInterval

namespace Db666.R3

open D2Plane D2Geometry SphereReduction Theta2610Encoder

variable {U : Drawing} {A : Chart U} {t : Triple}

theorem square_prescribed (sf : RelativeSchoenflies) (pole : Oriented A)
    (ht : t.Valid) (free : Free (read A) t) (e : ↥(triangle A ht) ≃ₜ ↥rim) :
    ∃ (B : Chart U) (S : Square B ht), Oriented B ∧ Matches (read A) (read B) ∧
      ∀ (i : Edge) (s : I) (h : A.path i s ∈ triangle A ht),
        S.F (B.path i s) = e ⟨A.path i s,h⟩ := by
  obtain ⟨F,mark,bound⟩ := extend_boundary sf A ht e
  rcases residual_sides free F bound with outside | inside
  · exact ⟨A,⟨F,bound,outside⟩,pole,Matches.refl _,fun _ _ h => mark ⟨_,h⟩⟩
  obtain ⟨p,off,S,same⟩ := inside_disk bound inside
  obtain ⟨first,kept⟩ := rechart_turns A (recharted A off) (repoint p) (fun _ _ => rfl)
    (repoint_turn A off) pole
  exact ⟨_,S,first,kept,fun _ _ h => (same _ h).trans (mark ⟨_,h⟩)⟩

theorem square_of_free (sf : RelativeSchoenflies) (pole : Oriented A)
    (ht : t.Valid) (free : Free (read A) t) :
    ∃ (B : Chart U), Oriented B ∧ Matches (read A) (read B) ∧ Nonempty (Square B ht) := by
  obtain ⟨α⟩ := triangle_circle_homeo A ht
  obtain ⟨β⟩ := rim_circle
  obtain ⟨B,S,first,same,_⟩ := square_prescribed sf pole ht free (α.symm.trans β)
  exact ⟨B,first,same,⟨S⟩⟩

theorem Square.closed_face {ht : t.Valid} (S : Square A ht) :
    S.F ⁻¹' Metric.closedBall (0 : Plane) 1 ∩ drawing A = triangle A ht := by
  ext x
  rw [mem_inter_iff,mem_preimage,mem_closedBall_zero_iff]
  exact ⟨fun ⟨le,hx⟩ => by_contra fun ne => le.not_gt (S.exterior x ⟨hx,ne⟩),
    fun h => ⟨((S.boundary x).mpr h).le,triangle_subset A ht h⟩⟩

theorem six_of_free (sf : RelativeSchoenflies) (pole : Oriented A)
    (ht : t.Valid) (free : Free (read A) t) :
    ∃ (B : Chart U) (S : Square B ht) (r : ℝ), Oriented B ∧ Matches (read A) (read B) ∧
      (∀ e : Edge, t.Outside e → ∀ s : I, r < ‖S.F (B.path e s)‖) ∧
      Nonempty (SixEnds S r) := by
  obtain ⟨B,first,same,⟨S⟩⟩ := square_of_free sf pole ht free
  obtain ⟨r,hr,away,ends⟩ := S.collar (same.free ht free)
  exact ⟨B,S,r,first,same,away,S.sixEnds hr ends⟩

end Db666.R3

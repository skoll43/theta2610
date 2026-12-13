import R3Euclidean
import R3Extensions
import Schoenflies.JordanSchoenflies

/-!
# An isolated empty disk and six exterior tails from the actual theorem

The only import of the completed relative extension theorem is here.
The orientation of the first pole is required for the marked statements
and can be chosen for an arbitrary sphere drawing.
-/

open Set
open scoped unitInterval

namespace Db666.R3

open D2Plane D2Geometry SphereReduction Theta2610Encoder KSignedSum

theorem relative_schoenflies : RelativeSchoenflies :=
  relative_of_euclidean Schoenflies.jordan_schoenflies_of_homeomorph

variable {U : Drawing} {A : Chart U} {t : Triple}

/-- One may prescribe the boundary map before knowing which side is empty. -/
theorem marked_square (pole : Oriented A) (ht : t.Valid) (free : Free (read A) t)
    (e : ↥(triangle A ht) ≃ₜ ↥rim) :
    ∃ (B : Chart U) (S : Square B ht), Oriented B ∧ Matches (read A) (read B) ∧
      ∀ (i : Edge) (s : I) (h : A.path i s ∈ triangle A ht),
        S.F (B.path i s) = e ⟨A.path i s,h⟩ :=
  square_prescribed relative_schoenflies pole ht free e

/-- The two radii, disjoint tails and confinement of the entire middle
portion are obtained on the same drawing with unchanged primary bits. -/
theorem free_neighborhood (pole : Oriented A) (ht : t.Valid) (free : Free (read A) t) :
    ∃ (B : Chart U), Oriented B ∧ Matches (read A) (read B) ∧
      Nonempty (Neighborhood B ht) :=
  neighborhood_of_free relative_schoenflies pole ht free

theorem free_six_ends (pole : Oriented A) (ht : t.Valid) (free : Free (read A) t) :
    ∃ (B : Chart U) (S : Square B ht) (r : ℝ), Oriented B ∧ Matches (read A) (read B) ∧
      (∀ e : Edge, t.Outside e → ∀ s : I, r < ‖S.F (B.path e s)‖) ∧
      Nonempty (SixEnds S r) :=
  six_of_free relative_schoenflies pole ht free

/-- Both choices of model triangle can be identified side by side with
the free face. No agreement on arcs beyond the vertices is claimed. -/
theorem free_aligned (pole : Oriented A) (ht : t.Valid) (free : Free (read A) t) :
    ∃ (B : Chart U) (N : Neighborhood B ht), Oriented B ∧ Matches (read A) (read B) ∧
      ∀ b, Nonempty (Alignment N.square b) :=
  aligned_of_free relative_schoenflies pole ht free

theorem free_aligned_unoriented (A : Chart U) (ht : t.Valid) (free : Free (read A) t) :
    ∃ (B : Chart U) (N : Neighborhood B ht), Oriented B ∧
      (∀ e x y : Edge, (read A).crossOrder e x y = (read B).crossOrder e x y) ∧
      ∀ b, Nonempty (Alignment N.square b) := by
  obtain ⟨C,_,pole⟩ := A.choose_pole (Concrete.exactArcs U)
  have same (D : Chart U) (e x y : Edge) :
      (read A).crossOrder e x y = (read D).crossOrder e x y :=
    Bool.eq_iff_iff.mpr ((chart_order A e x y).trans (chart_order D e x y).symm)
  have f : Free (read C) t := by
    simpa only [Free,Adj,same C] using free
  obtain ⟨B,N,first,_,aligned⟩ := free_aligned (A := C) pole ht f
  exact ⟨B,N,first,same B,aligned⟩

theorem minimum_or_model (pole : Oriented A) :
    SatWith (signs (read A)) ∨ IsolatedObstruction (signs (read A)) :=
  isolated_alternative relative_schoenflies ⟨U,A,pole,Matches.refl _⟩

theorem sat_or_isolated (U : Drawing) :
    (∃ a, fullPrefix.eval a = true) ∨ ∃ s, IsolatedObstruction s := by
  obtain ⟨A,_,poles,_⟩ := Concrete.theta_k13 U
  rcases minimum_or_model poles.1 with ⟨a,_,ok⟩ | h
  · exact .inl ⟨a,ok⟩
  · exact .inr ⟨_,h⟩

theorem local_of_fit (h : Straightening) : LocalMove :=
  move_of_straightening relative_schoenflies h

theorem sat_of_fit (h : FitAtMinimum) (U : Drawing) :
    ∃ a, fullPrefix.eval a = true :=
  sat_of_minimum relative_schoenflies h U

/-- A precise sufficient condition on the six continuations, needed
only when the original pattern already has minimum potential. -/
theorem sat_of_extensions (U : Drawing)
    (h : ∀ (V : Drawing) (C : Chart V), Oriented C → Minimum (read C) →
      ∀ (t : Triple) (ht : t.Valid), Free (read C) t →
      (read C).crossOrder t.a t.b t.c = false →
      (∃ N : Neighborhood C ht, ∀ b, Nonempty (Alignment N.square b)) →
      ∃ N : Neighborhood C ht, Nonempty (Extensions N)) :
    ∃ a, fullPrefix.eval a = true := by
  apply sat_of_fit _ U
  rintro V C pole mn tri ok f bad ⟨N⟩
  obtain ⟨D,⟨X⟩⟩ := h V C pole mn tri ok f bad ⟨N,N.square.align relative_schoenflies⟩
  exact ⟨D,⟨X.fit⟩⟩

end Db666.R3

#print axioms Schoenflies.jordan_schoenflies_of_homeomorph
#print axioms Db666.R3.euclidean_jordan
#print axioms Db666.R3.relative_of_euclidean
#print axioms Db666.R3.relative_schoenflies
#print axioms Db666.R3.marked_square
#print axioms Db666.R3.free_neighborhood
#print axioms Db666.R3.free_six_ends
#print axioms Db666.R3.free_aligned
#print axioms Db666.R3.free_aligned_unoriented
#print axioms Db666.R3.minimum_or_model
#print axioms Db666.R3.sat_or_isolated
#print axioms Db666.R3.local_of_fit
#print axioms Db666.R3.sat_of_fit
#print axioms Db666.R3.sat_of_extensions

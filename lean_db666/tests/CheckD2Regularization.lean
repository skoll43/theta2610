import D2Parabola
import D2Regularization
import D2FiniteCounterexample

/-!
The first path is a nonpolygonal arc. Even at arbitrarily small error
the new paths meet precisely at their two original midpoint parameters,
have straight germs there, and retain all the original turns.
-/
open Set Filter Topology
open scoped unitInterval

namespace Db666.CheckD2Regularization

open D2Geometry D2Geometry.Parabola D2Plane

theorem curved_input : ¬ Nonempty (Polyline (A.f false)) := curved

theorem parabola_regularizes {ε : ℝ} (pos : 0 < ε) :
    ∃ F : Bool → I → Plane, (∀ i, Continuous (F i)) ∧
      (∀ i, Function.Injective (F i)) ∧ (∀ i, Nonempty (Polyline (F i))) ∧
      (∀ i t, dist (F i t) (A.f i t) < ε) ∧
      (∀ i, F i 0 = A.f i 0 ∧ F i 1 = A.f i 1 ∧ F i half = 0) ∧
      (∀ t u, F false t = F true u ↔ t = half ∧ u = half) ∧
      A.SameTurns F ∧ ∀ i, ArcSystem.AffineAt (F i) half := by
  have mark (i : Bool) : half ∈ A.mesh i := by simp [A]
  have node : A.Node 0 := ⟨false,half,mark false,at_half false⟩
  obtain ⟨F,h,poly,turns,flat⟩ := A.regularize (X := {0})
    (by rintro _ rfl; exact node) (by rintro _ rfl; exact alternating) pos
  have center (i) : F i half = 0 := (h.fix i half (mark i)).trans (at_half i)
  refine ⟨F,h.cont,h.inj,poly,h.close,
    fun i => ⟨h.fix i _ (A.zero i),h.fix i _ (A.one i),center i⟩,?_,turns,
    fun i => flat i half (at_half i)⟩
  intro t u
  constructor
  · intro meet
    have old := (h.same _ _ _ _).mp meet
    have ht : t = half := Subtype.ext (sub_eq_zero.mp (congrArg Prod.fst old))
    subst t
    exact ⟨rfl,h.inj true (meet.symm.trans ((center false).trans (center true).symm))⟩
  · rintro ⟨rfl,rfl⟩
    exact (center false).trans (center true).symm

theorem finite_witness (τ : TopologicalSpace c5S2Model.Point) :
    letI := τ
    IsEmpty (c5S2Model.Point ≃ₜ Sphere) ∧
      IsEmpty (ContinuousCrossingOrder.ParameterizedEdges c5PentagramThrackle) :=
  ⟨c5_no_sphere_chart τ,c5_no_parameterized_edges τ⟩

#print axioms curved_input
#print axioms parabola_regularizes
#print axioms finite_witness

end Db666.CheckD2Regularization

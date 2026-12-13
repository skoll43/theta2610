import SphereOriented
import SphereNormalize
import SphereAlternating
import SpherePullback

/-!
# From a spherical realization to the archived order–K–D2 prefix

The first pole of the plane chart is normalized geometrically. Reversing
the stored dart permutation, if necessary, preserves every parametrized
edge and every crossing. No rotation class or edge chain is needed for
the implication to the prefix.
-/

open Set Filter Topology
open scoped unitInterval

namespace Db666.D2Geometry

open D2Plane D2Incidence ContinuousCrossingOrder Theta2610Encoder KSignedSum

variable {S : S2JordanSchoenfliesModel} [TopologicalSpace S.Point]
variable {T : TopologicalS2Thrackle S theta2610SimpleGraph} {P : ParameterizedEdges T}
variable {D : PlanarDrawing P} {r : ℝ}

namespace PlaneFamily

variable (A : PlaneFamily P) (h : ExactArcs T)

/-- The permutation may be reversed without changing the time of any
point, since the edge arcs and transverse relation are the same. -/
def reverseParameters (P : ParameterizedEdges T) : ParameterizedEdges (reversed T) :=
  ⟨P.edgePath,P.injective,P.range_eq⟩

def reverseDarts : PlaneFamily (reverseParameters P) := ⟨A.ψ,A.path,A.realize⟩

theorem reverse_time (P : ParameterizedEdges T) (e d : Edge) :
    (reverseParameters P).crossingTime e d = P.crossingTime e d := rfl

theorem reverse_primary (alt : A.Alternating h) :
    A.reverseDarts.continuousPrimary h alt = A.continuousPrimary h alt := rfl

theorem prefix_of_first (alt : A.Alternating h)
    (first : (A.system h).PoleTurn false 0 0 2 8) :
    (A.system h).TurnPoles false ∧ PrefixModel (A.continuousPrimary h alt) := by
  cases ori : (extractTheta2610PoleBits T).1 with
  | false => exact A.oriented_prefix h alt ori first
  | true =>
    have eq : (extractTheta2610PoleBits (reversed T)).1 = false := by
      rw [reversed_first,ori]; rfl
    exact A.reverseDarts.oriented_prefix h alt eq first

/-- In the original chart the turn at either pole determines the
turn at the other. The last two paths are listed in opposite order. -/
theorem matching_turns (alt : A.Alternating h) {m : Bool}
    (first : (A.system h).PoleTurn m 0 0 2 8) : (A.system h).TurnPoles m := by
  cases m
  · exact (A.prefix_of_first h alt first).1
  · have flipped := A.reflect_poleTurn h first
    have opposite := (A.reflect.prefix_of_first h (A.reflect_alternating h alt) flipped).1
    obtain ⟨b,hb⟩ := A.second_pole_dichotomy h
    have eq := A.reflect.poleTurn_unique h (A.reflect_poleTurn h hb) opposite.2
    have beq : b = true := by cases b <;> first | rfl | contradiction
    exact ⟨first, beq ▸ hb⟩

/-- The output chart is the original one or its reflection. -/
theorem normalized_prefix (alt : A.Alternating h) :
    ∃ B : PlaneFamily P, (B = A ∨ B = A.reflect) ∧
      ∃ b : B.Alternating h, (B.system h).TurnPoles false ∧
        PrefixModel (B.continuousPrimary h b) := by
  obtain ⟨B,eq,pole⟩ := A.choose_pole h
  have b : B.Alternating h := by
    rcases eq with rfl | rfl
    · exact alt
    · exact A.reflect_alternating h alt
  exact ⟨B,eq,b,B.prefix_of_first h b pole⟩

end PlaneFamily

/-- A geometric result for the original parameters, including the order
of all crossings before regularization. -/
def GeometricPrefix (P : ParameterizedEdges T) (h : ExactArcs T) : Prop :=
  ∃ A : PlaneFamily P, ∃ a : A.Alternating h, (A.system h).TurnPoles false ∧
    PrefixModel (A.continuousPrimary h a)

theorem prefix_of_alternating (A : PlaneFamily P) (h : ExactArcs T) (alt : A.Alternating h) :
    GeometricPrefix P h := by
  obtain ⟨B,_,ok⟩ := A.normalized_prefix h alt
  exact ⟨B,ok⟩

theorem SphereTransport.prefix (P : ParameterizedEdges T) (ψ : S.Point ≃ₜ Sphere)
    (h : ExactArcs T) (charts : SphereTransport.Charts P ψ) : GeometricPrefix P h := by
  obtain ⟨A⟩ := plane_family P ψ
  exact prefix_of_alternating A h (alternating P ψ h charts A)

namespace Concrete

/-- A drawing in the concrete sphere model is the only input. -/
theorem theta_prefix (U : TopologicalS2Thrackle model theta2610SimpleGraph) :
    GeometricPrefix (parameters U) (exactArcs U) := by
  obtain ⟨A⟩ := plane_family (parameters U) (Homeomorph.refl Sphere)
  exact prefix_of_alternating A (exactArcs U) (alternating A)

theorem theta_sat_prefix (U : TopologicalS2Thrackle model theta2610SimpleGraph) :
    ∃ g : Assign, archivedPrefix.eval g = true := by
  obtain ⟨_,_,_,g,_,sat,_⟩ := theta_prefix U
  exact ⟨g,sat⟩

end Concrete
end Db666.D2Geometry

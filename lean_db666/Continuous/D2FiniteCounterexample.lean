import D2Inversion
import ContinuousCrossingOrder
import Db666Verify.NonVacuityWitness
import Mathlib.Order.Interval.Set.Infinite

/-!
# The finite pentagram witness and continuous realizations

The combinatorial sphere model has just 22 points. No topology on this
carrier can supply a sphere chart or an injective unit-interval edge.
These obstructions concern the chosen finite model of the pentagram.
-/

open scoped unitInterval

namespace Db666.D2Geometry

open D2Plane ContinuousCrossingOrder

theorem c5_no_sphere_chart (τ : TopologicalSpace c5S2Model.Point) :
    letI := τ
    IsEmpty (c5S2Model.Point ≃ₜ Sphere) := by
  let _ := τ
  constructor
  intro ψ
  let _ : Finite c5S2Model.Point := inferInstanceAs (Finite (Fin 22))
  let _ := Finite.of_surjective ψ ψ.surjective
  exact (inferInstance : Infinite Sphere).false

theorem c5_no_parameterized_edges (τ : TopologicalSpace c5S2Model.Point) :
    letI := τ
    IsEmpty (ParameterizedEdges c5PentagramThrackle) := by
  let _ := τ
  constructor
  intro P
  let e : Fin c5SimpleGraph.numEdges := ⟨0, by decide⟩
  let _ : Finite c5S2Model.Point := inferInstanceAs (Finite (Fin 22))
  let _ := Finite.of_injective (P.edgePath e) (P.injective e)
  exact (show Infinite I from Set.Icc.infinite (zero_lt_one : (0 : ℝ) < 1)).false

end Db666.D2Geometry

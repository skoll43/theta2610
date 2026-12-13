import D2TerminalChord

/-!
The finite vectors at the ends of a straightened arm have unit speed.
Reversing the stored direction exchanges the two terminal times and
also reverses the horizontal parametrization.
-/

open scoped unitInterval

namespace Db666.D2Geometry.Straightening

open D2Incidence D2Plane ContinuousCrossingOrder

private theorem axis_zero (b : Bool) (s : ℝ) {z : I} (hz : z ≠ 0) :
    |(z : ℝ)|⁻¹ • (axis b s z - axis b s 0) =
      if b then ((1, 0) : Plane) else (-1, 0) := by
  have pos : 0 < (z : ℝ) := show (0 : I) < z from unitInterval.nonneg'.lt_of_ne hz.symm
  cases b <;> apply Prod.ext <;> simp [axis, abs_of_pos pos] <;> field_simp

private theorem axis_one (b : Bool) (s : ℝ) {z : I} (hz : z ≠ 1) :
    |(z : ℝ) - ((1 : I) : ℝ)|⁻¹ • (axis b s z - axis b s 1) =
      if b then ((-1, 0) : Plane) else (1, 0) := by
  have lt : (z : ℝ) < 1 := show z < (1 : I) from unitInterval.le_one'.lt_of_ne hz
  have neg := sub_neg.mpr lt
  cases b <;> apply Prod.ext <;> simp [axis, abs_of_neg neg] <;> field_simp
  ring

variable {S : S2JordanSchoenfliesModel} {G : SimpleGraphFin}
variable [TopologicalSpace S.Point] {T : TopologicalS2Thrackle S G}
variable {P : ParameterizedEdges T} {c : Cut G} {D : PlanarDrawing P}
variable (B : Straightening D c)

/-- A segment oriented from v to w leaves v to the right and w to the left. -/
theorem axis_vectors {v w : Fin G.numVerts} {e : Fin G.numEdges} {s : ℝ}
    (ends : Ends G e v w)
    (test : D.AtNodes B.word e (D2Orientation.forward (G.endpoints e) (v, w)) s) :
    B.vector v e = (1, 0) ∧ B.vector w e = (-1, 0) := by
  have hv := D.near_ne v e
  have hw := D.near_ne w e
  simp only [vector, B.at_nodes test]
  rcases ends with he | he
  · have ne : v ≠ w := by simpa [he] using G.no_loops e
    simp [terminalTime, he, ne.symm, D2Orientation.forward] at hv hw ⊢
    exact ⟨axis_zero true s hv, axis_one true s hw⟩
  · have ne : w ≠ v := by simpa [he] using G.no_loops e
    simp [terminalTime, he, ne, ne.symm, D2Orientation.forward] at hv hw ⊢
    exact ⟨axis_one false s hv, axis_zero false s hw⟩

theorem first_vector : B.vector c.v1 c.e1 = (1, 0) :=
  (B.axis_vectors c.ends1.symm B.left).1

theorem second_vector : B.vector c.v2 c.e2 = (-1, 0) :=
  (B.axis_vectors c.ends2 B.right).2

theorem hub_left : B.vector c.u c.e1 = (-1, 0) :=
  (B.axis_vectors c.ends1.symm B.left).2

theorem hub_right : B.vector c.u c.e2 = (1, 0) :=
  (B.axis_vectors c.ends2 B.right).1

end Db666.D2Geometry.Straightening

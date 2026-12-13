import KTripod
import KChart

/-!
# K1. Reading rotations on the boundary

The exterior tripod reverses the local clockwise order. Consequently a
counterclockwise list of three incidences at the pole gives a clockwise
triple of ports on the chart boundary.
-/

open scoped unitInterval

namespace Db666.D2Geometry.KChart

open D2Plane D2Incidence ContinuousCrossingOrder D2ThetaRotation

variable {S : S2JordanSchoenfliesModel} [TopologicalSpace S.Point] {r : ℝ} {s t u : I}

section General

variable {G : SimpleGraphFin} {T : TopologicalS2Thrackle S G} {P : ParameterizedEdges T}
variable {D : PlanarDrawing P} {e i j k : Fin G.numEdges} {v : Fin G.numVerts}

theorem leg_cw (A : KChart D e r) (ex : ExactArcs T)
    (a : KLegTime D e r v i s) (b : KLegTime D e r v j t) (c : KLegTime D e r v k u)
    (ij : i ≠ j) (jk : j ≠ k) (ki : k ≠ i) :
    A.cw (D.path i s) (D.path j t) (D.path k u) ↔
      CycleCW (D.chord v i) (D.chord v k) (D.chord v j) := by
  have result := A.exterior_cw (a.tripod c b ex ki.symm jk.symm ij.symm)
    a.path_exterior c.path_exterior b.path_exterior a.path_level c.path_level b.path_level
    a.path_toward c.path_toward b.path_toward
  rwa [a.path_end, b.path_end, c.path_end] at result

theorem leg_star (A : KChart D e r) (ex : ExactArcs T) {R : Rotations G}
    (real : D.Realizes R) (rot : R.star v = [i,j,k])
    (a : KLegTime D e r v i s) (b : KLegTime D e r v j t) (c : KLegTime D e r v k u) :
    A.cw (D.path i s) (D.path j t) (D.path k u) := by
  have nd := R.nodup v
  rw [rot] at nd
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at nd
  apply (A.leg_cw ex a b c nd.1.1 nd.2.1 (Ne.symm nd.1.2)).mpr
  have order := real v i ((R.incident v i).mpr a.inc)
  rw [rot] at order
  simpa [afterRefCCW, List.idxOf_cons] using order

end General

variable {T : TopologicalS2Thrackle S theta2610SimpleGraph} {P : ParameterizedEdges T}
variable {D : PlanarDrawing P} {e i j k : Fin 18} {v : Fin 17}

theorem leg_rotation (A : KChart D e r) (ex : ExactArcs T) (poles : D.Poles)
    (rot : rotation (extractTheta2610PoleBits T).1 v = [i,j,k])
    (a : KLegTime D e r v i s) (b : KLegTime D e r v j t) (c : KLegTime D e r v k u) :
    A.cw (D.path i s) (D.path j t) (D.path k u) :=
  A.leg_star ex (D.poles_iff.mp poles) rot a b c

private theorem list_three {α : Type} (l : List α) (bound : l.length ≤ 3)
    {i j k : Fin l.length} (ij : i < j) (jk : j < k) :
    l = [l.get i,l.get j,l.get k] := by
  apply List.ext_get (by simp; omega)
  intro n h₁ h₂
  rcases (show n = 0 ∨ n = 1 ∨ n = 2 by omega) with rfl | rfl | rfl
  · change l.get ⟨0,h₁⟩ = l.get i
    exact congrArg l.get (Fin.ext (by simp; omega))
  · change l.get ⟨1,h₁⟩ = l.get j
    exact congrArg l.get (Fin.ext (by simp; omega))
  · change l.get ⟨2,h₁⟩ = l.get k
    exact congrArg l.get (Fin.ext (by simp; omega))

theorem leg_indices (A : KChart D e r) (ex : ExactArcs T) (poles : D.Poles)
    {i j k : Fin (rotation (extractTheta2610PoleBits T).1 v).length} (ij : i < j) (jk : j < k)
    (a : KLegTime D e r v ((rotation (extractTheta2610PoleBits T).1 v).get i) s)
    (b : KLegTime D e r v ((rotation (extractTheta2610PoleBits T).1 v).get j) t)
    (c : KLegTime D e r v ((rotation (extractTheta2610PoleBits T).1 v).get k) u) :
    A.cw (D.path ((rotation (extractTheta2610PoleBits T).1 v).get i) s)
      (D.path ((rotation (extractTheta2610PoleBits T).1 v).get j) t)
      (D.path ((rotation (extractTheta2610PoleBits T).1 v).get k) u) := by
  have bound : (rotation (extractTheta2610PoleBits T).1 v).length ≤ 3 := by
    rw [rotation_length]
    split <;> decide
  exact A.leg_rotation ex poles (list_three _ bound ij jk) a b c

end Db666.D2Geometry.KChart

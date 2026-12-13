import K13Times
import K13Trim
import D2PairPaths

/-!
# Trimmed endpoints on the two supported arms

The original hit specifies the contact of the port. Its direction
is read in the original parameter of the residual edge.
-/

open Set
open scoped unitInterval

namespace Db666.K13

open Theta2610Encoder D2Incidence D2Geometry ContinuousCrossingOrder

variable {S : S2JordanSchoenfliesModel} [TopologicalSpace S.Point]
variable {T : TopologicalS2Thrackle S theta2610SimpleGraph} {P : ParameterizedEdges T}
variable {r : ℝ}

theorem trim_port {p : Bool} {i j k : Arm} {g : Edge} {v t : I} {lt : i < j}
    (D : PlanarDrawing P) (ex : ExactArcs T) (hg : isSpoke p g = false)
    (arm : k = i ∨ k = j)
    (tr : TrimEnd (D.band (twoCut p i j lt) ∘ P.edgePath g) r (hitTime P p g k) v t)
    (B : D.DirectBand (twoCut p i j lt) r) :
    ∃ X : BandPortAt D (twoCut p i j lt) r, X.f = g ∧ X.t = hitTime P p g k ∧
      X.z = t ∧ (X.t < X.z ↔ hitTime P p g k < v) := by
  have on : (twoCut p i j lt).OnPath T (P.edgePath g (hitTime P p g k)) := by
    rcases arm with rfl | rfl
    · exact .inl (hitTime_on P hg _).2
    · exact .inr (hitTime_on P hg _).2
  have low := ((D.band_axis ex _ _).mpr on).le.trans B.adapted.width.1.le
  obtain ⟨a,b,piece,mem,level,toward⟩ := tr.port low
  obtain ⟨s,eq⟩ := (D.on_spine ex _ _ _).mpr on
  refine ⟨⟨g,hitTime P p g k,t,s,⟨(clawInput p i j lt g hg).residual,level,on,
    a,b,piece,mem⟩,eq⟩,rfl,rfl,rfl,?_⟩
  change hitTime P p g k < t ↔ hitTime P p g k < v
  rcases toward with ⟨a,b⟩ | ⟨a,b⟩
  · exact iff_of_true a (a.trans b)
  · exact iff_of_false b.not_gt (a.trans b).not_gt

variable {D : PlanarDrawing P} {C : CrossBlocks D} {q : ChordInput}

/-- A third boundary position cannot be on the closed chord. Distinct
positions give distinct points by cyclic order on this triple. -/
theorem boundary_off (M : MiddleChord D r q) (X : BandPortAt D q.c r)
    (B : D.DirectBand q.c r) (A : ChordBoundary C q.c r)
    (left : A.p X ≠ A.p M.left) (right : A.p X ≠ A.p M.right) :
    X.point ∉ range M.path := by
  have ends : A.p M.left ≠ A.p M.right :=
    A.order.1.ne fun eq => (M.faces.order B q.off).2 (congrArg BandPortAt.z eq)
  have separate (Y Z : BandPortAt D q.c r) (xy : A.p X ≠ A.p Y)
      (xz : A.p X ≠ A.p Z) (yz : A.p Y ≠ A.p Z) : X.point ≠ Y.point := by
    have turn : A.chart.cw Z.point X.point Y.point ∨ A.chart.cw Z.point Y.point X.point := by
      rw [(A.order.2 Z X Y).1, (A.order.2 Z Y X).1, PortKey.cwStrictBetween_iff,
        PortKey.cwStrictBetween_iff]
      omega
    intro eq
    rw [eq, or_self] at turn
    exact A.chart.cw_asymm turn turn
  rintro ⟨s,eq⟩
  rcases eq_or_ne s 0 with rfl | h₀
  · exact separate _ _ left right ends (eq.symm.trans M.path_start)
  rcases eq_or_ne s 1 with rfl | h₁
  · exact separate _ _ right left ends.symm (eq.symm.trans M.path_end)
  have high := M.path_outside B ⟨unitInterval.pos_iff_ne_zero.mpr h₀,
    unitInterval.lt_one_iff_ne_one.mpr h₁⟩
  rw [eq, X.level] at high
  exact lt_irrefl _ high

end Db666.K13

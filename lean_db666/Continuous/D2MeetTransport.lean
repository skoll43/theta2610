import D2MeetReading
import D2Redraw

/-!
# D2-03. The crossing and the corresponding original subarc

Take the open subarc of the original edge with exactly the parameters
of the polygonal chord. Coincidence along the edge union is enough to
transfer membership. The disk remains on the polygonal representative.
-/
open Set Topology
open scoped unitInterval

namespace Db666.D2Geometry

open D2Plane

open D2Incidence D2Corners ContinuousCrossingOrder D2Orientation Theta2610Encoder KSignedSum

variable {S : S2JordanSchoenfliesModel} [TopologicalSpace S.Point]
variable {T : TopologicalS2Thrackle S theta2610SimpleGraph} {P : ParameterizedEdges T}
variable {D : PlanarDrawing P} {c : Cut theta2610SimpleGraph} {r : ℝ}
variable {C : CrossBlocks D} {fn : Assign}

variable {R : Redraw P} {D' : PlanarDrawing R.edges} {q : ChordInput}

namespace MiddleChord

variable (M : MiddleChord D' r q)

/-- Same parameter interval on the original continuous path. -/
noncomputable def originalRun (s : I) : S.Point :=
  P.edgePath q.f (chordTime M.left.z M.right.z s)

noncomputable def originalOpen : Set S.Point :=
  range M.originalRun \ {M.originalRun 0, M.originalRun 1}

theorem original_injective (B : D'.DirectBand q.c r) : Function.Injective M.originalRun :=
  (P.injective q.f).comp (chordTime_injective (M.faces.order B q.off).2)

theorem original_continuous : Continuous M.originalRun :=
  (P.edgePath q.f).continuous.comp (chordTime_continuous _ _)

/-- The correspondence works for every point on every edge of the graph. -/
theorem transport (e : Edge) (t : I) :
    R.edges.edgePath e t ∈ M.openArc ↔ P.edgePath e t ∈ M.originalOpen := by
  have eq (s : I) : M.run s = R.edges.edgePath e t ↔ M.originalRun s = P.edgePath e t :=
    R.draw_eq_iff q.f e (chordTime M.left.z M.right.z s) t
  have rev (s : I) : R.edges.edgePath e t = M.run s ↔ P.edgePath e t = M.originalRun s :=
    eq_comm.trans ((eq s).trans eq_comm)
  simp only [openArc,originalOpen,mem_sdiff,mem_range,mem_insert_iff,mem_singleton_iff,eq,rev]

end MiddleChord

namespace MeetInput

variable (p : MeetInput)

theorem time_redraw (R : Redraw P) : p.time R.edges = p.time P :=
  R.crossingParameter p.q.f p.g p.independent

theorem point_redraw (R : Redraw P) : p.point R.edges = R.ψ (p.point P) := by
  have hg := (S.transverse_in_interior _ _ _ (p.cross P)).2
  obtain ⟨u,hu⟩ := (P.range_eq p.g _).mpr (S.arc_interior_subset _ _ hg)
  unfold point
  rw [p.time_redraw]
  exact (R.fix p.q.f (p.time P) (.inr (.inr ⟨p.g,p.edge_ne,u,hu.symm⟩))).symm

theorem open_redraw (M : MiddleChord D' r p.q) :
    p.point R.edges ∈ M.openArc ↔ p.point P ∈ M.originalOpen := by
  unfold point
  rw [p.time_redraw,M.transport]

theorem original_iff {C' : CrossBlocks D'} (M : MiddleChord D' r p.q)
    (B : D'.DirectBand p.q.c r) (keep : Agrees 1939 C'.bandPrimary fn)
    {z : S.Point} (hz : OnEdge T p.q.f z ∧ OnEdge T p.g z) :
    p.value fn = true ↔ z ∈ M.originalOpen := by
  rw [(p.unique P z).mp hz, p.value_iff M B keep, p.open_redraw]

end MeetInput
end Db666.D2Geometry

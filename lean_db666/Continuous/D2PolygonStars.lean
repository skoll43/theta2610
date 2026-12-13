import D2AxisVectors
import D2CyclicWord

/-!
# From terminal chords to all cut rotations

The rotation test refers only to three original outgoing chords at a
time. In particular it does not refer to a cut, a chart, or a point on
a disk boundary. The same test works for all straightening words.
-/

open Set Filter Topology
open scoped unitInterval

namespace Db666.D2Geometry

open D2Incidence D2Plane ContinuousCrossingOrder

variable {S : S2JordanSchoenfliesModel} {G : SimpleGraphFin}
variable [TopologicalSpace S.Point] {T : TopologicalS2Thrackle S G}
variable {P : ParameterizedEdges T} {c : Cut G}

open D2Corners

/-- Read the other edges counterclockwise starting just after the reference. -/
def PlanarDrawing.Realizes (D : PlanarDrawing P) (R : Rotations G) : Prop :=
  ∀ v ref, ref ∈ R.star v → (afterRefCCW (R.star v) ref).Pairwise
    (fun i j => CycleCW (D.chord v ref) (D.chord v j) (D.chord v i))

variable {D : PlanarDrawing P} {R : Rotations G}

theorem PlanarDrawing.same_vertex (D : PlanarDrawing P) {v e f}
    (h : Incident G e v) (k : Incident G f v) :
    D.path e (terminalTime G v e) = D.path f (terminalTime G v f) := by
  apply OnePoint.coe_injective
  rw [← D.realize, ← D.realize, terminal_pos P h, terminal_pos P k]

namespace Straightening

variable (B : Straightening D c)

theorem vector_cycle {v ref j i} (hr : Incident G ref v) (hj : Incident G j v)
    (hi : Incident G i v) (cyc : CycleCW (D.chord v ref) (D.chord v j) (D.chord v i)) :
    CycleCW (B.vector v ref) (B.vector v j) (B.vector v i) := by
  have ej := D.same_vertex hj hr
  have ei := D.same_vertex hi hr
  have sj := B.safe_near v j
  have si := B.safe_near v i
  rw [ej] at sj
  rw [ei] at si
  unfold PlanarDrawing.chord at cyc
  rw [ej,ei] at cyc
  have img := B.word.cycle (B.safe_near v ref) sj si cyc
  unfold vector point
  rw [ej,ei]
  exact img.scale (D.factor_pos v ref) (D.factor_pos v j) (D.factor_pos v i)

private theorem incident_corner {v ref i} (hr : ref ∈ R.star v)
    (hi : i ∈ cornerListCW (R.star v) ref) : Incident G i v :=
  (R.incident v i).mp (((mem_corner_iff (R.nodup v) hr).mp hi).1)

theorem vector_order (rot : D.Realizes R) {v ref} (hr : ref ∈ R.star v) :
    (afterRefCCW (R.star v) ref).Pairwise
      (fun i j => CycleCW (B.vector v ref) (B.vector v j) (B.vector v i)) := by
  have member {i} (h : i ∈ afterRefCCW (R.star v) ref) : Incident G i v := by
    apply incident_corner hr
    rw [← afterRefCCW_reverse, List.mem_reverse]
    exact h
  apply (rot v ref hr).imp_of_mem
  intro i j hi hj h
  exact B.vector_cycle ((R.incident v ref).mp hr) (member hj) (member hi) h

/-- No order test is imposed on the transformed drawing. -/
noncomputable def stars (exactArcs : ExactArcs T) (rot : D.Realizes R) :
    StarDirections R (B.chart exactArcs) := by
  have l := R.first (B.chart exactArcs)
  have r := R.second (B.chart exactArcs)
  have hub := (R.incident c.u c.e1).mpr ((c.ends1.incident _).mpr (.inl rfl))
  refine {
    first := ⟨B.vector c.v1, fun e he => B.vector_ray exactArcs
      (incident_corner l.member he) l.location, ?_⟩
    second := ⟨B.vector c.v2, fun e he => B.vector_ray exactArcs
      (incident_corner r.member he) r.location, ?_⟩
    p := B.vector c.u
    left := B.hub_left
    right := B.hub_right
    ray := fun e he _ => B.vector_ray exactArcs ((R.incident _ _).mp he)
      (B.chart exactArcs).vertices.2.1
    ccw := ?_ }
  · apply (B.vector_order rot l.member).imp
    intro i j h
    rw [B.first_vector] at h
    simpa [capFrame] using h.right
  · apply (B.vector_order rot r.member).imp
    intro i j h
    rw [B.second_vector] at h
    simpa [capFrame, show (1 : ℝ) ≠ -1 by norm_num] using h.left
  · apply (B.vector_order rot hub).imp
    intro i j h
    rw [B.hub_left] at h
    exact h.left

end Straightening
end Db666.D2Geometry

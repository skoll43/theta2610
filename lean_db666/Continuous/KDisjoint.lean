import KMeets

/-!
# K2. Legs based at distinct vertices

The opposite legs of a single edge stop strictly on either side of
its contact with the cut. For two adjacent edges their only possible
meeting is a vertex, and each leg contains only its own base vertex.
Thus a meeting can occur only in the independent case tested by K2.
-/

open Set
open scoped unitInterval

namespace Db666.D2Geometry.KPortAt

open D2Plane D2Incidence ContinuousCrossingOrder Theta2610Encoder KSignedSum

variable {S : S2JordanSchoenfliesModel} [TopologicalSpace S.Point]

section General

variable {G : SimpleGraphFin} {T : TopologicalS2Thrackle S G} {P : ParameterizedEdges T}
variable {D : PlanarDrawing P} {e : Fin G.numEdges} {r : ℝ} (x y : KPortAt D e r)

theorem terminal_of_mem {w : Fin G.numVerts} (inc : Incident G x.f w)
    (mem : terminalTime G w x.f ∈ uIcc (terminalTime G x.v x.f) x.z) : w = x.v := by
  have eq : terminalTime G w x.f = terminalTime G x.v x.f := by
    rcases x.side with ⟨tail, left⟩ | ⟨head, right⟩
    · rw [tail, uIcc_of_le unitInterval.nonneg'] at mem
      rw [tail]
      exact (terminalTime_end G w x.f).resolve_right
        (mem.2.trans_lt (left.trans_le unitInterval.le_one')).ne
    · rw [head, uIcc_of_ge unitInterval.le_one'] at mem
      rw [head]
      exact (terminalTime_end G w x.f).resolve_left
        ((unitInterval.nonneg'.trans_lt right).trans_le mem.1).ne'
  apply T.vertexPos_inj
  rw [← terminal_pos P inc, eq, terminal_pos P x.leg.inc]

theorem vertex_edge_mem_iff (ex : ExactArcs T) {w : Fin G.numVerts} {g : Fin G.numEdges}
    (inc : Incident G g w) :
    D.proj (T.vertexPos w) ∈ range x.leg.path ↔ w = x.v := by
  refine ⟨fun h => ?_, fun eq => eq.symm ▸ ⟨0, x.leg.path_start⟩⟩
  rw [x.leg.path_range, ← terminal_pos P inc, D.proj_edge] at h
  obtain ⟨t, ht, eq⟩ := h
  have hit := D.path_eq.mp eq
  rw [terminal_pos P inc] at hit
  have here : Incident G x.f w :=
    (vertex_on_edge T x.f w).mp ((range_iff P ex x.f _).mp ⟨t, hit⟩)
  have time := P.injective x.f (hit.trans (terminal_pos P here).symm)
  exact x.terminal_of_mem here (time ▸ ht)

theorem same_edge_disjoint (ex : ExactArcs T) (v : x.v ≠ y.v) (edge : x.f = y.f) :
    Disjoint (range x.leg.path) (range y.leg.path) := by
  have contact : x.t = y.t :=
    (D.kTime_iff ex y.ne _).mp ⟨x.i, by rw [x.hit, edge]⟩
  have base : terminalTime G x.v x.f ≠ terminalTime G y.v y.f := by
    intro eq
    apply v
    apply T.vertexPos_inj
    rw [← terminal_pos P x.leg.inc, ← terminal_pos P y.leg.inc, eq, edge]
  rw [x.leg.path_range, y.leg.path_range]
  apply disjoint_left.mpr
  rintro p ⟨a, ha, rfl⟩ ⟨b, hb, eq⟩
  rw [edge] at eq
  obtain rfl := D.path_injective y.f eq
  rcases x.side with ⟨sx, left⟩ | ⟨sx, right⟩ <;>
    rcases y.side with ⟨sy, before⟩ | ⟨sy, after⟩
  · exact base (sx.trans sy.symm)
  · rw [sx, uIcc_of_le unitInterval.nonneg'] at ha
    rw [sy, uIcc_of_ge unitInterval.le_one'] at hb
    exact (ha.2.trans_lt left).not_ge ((contact.trans_lt after).trans_le hb.1).le
  · rw [sx, uIcc_of_ge unitInterval.le_one'] at ha
    rw [sy, uIcc_of_le unitInterval.nonneg'] at hb
    exact (hb.2.trans_lt before).not_ge ((contact.symm.trans_lt right).trans_le ha.1).le
  · exact base (sx.trans sy.symm)

theorem leg_disjoint (ex : ExactArcs T) (v : x.v ≠ y.v)
    (dep : G.mustCross x.f y.f = false) :
    Disjoint (range x.leg.path) (range y.leg.path) := by
  by_cases eq : x.f = y.f
  · exact x.same_edge_disjoint y ex v eq
  rcases P.kTime_cases eq with ⟨hc, _⟩ | ⟨w, ⟨first, second, _⟩, _⟩
  · rw [dep] at hc
    contradiction
  rw [x.leg.path_range, y.leg.path_range]
  apply disjoint_left.mpr
  rintro p ⟨a, ha, rfl⟩ ⟨b, hb, same⟩
  obtain ⟨ta, tb⟩ := (D.kTime_eq_iff ex eq a b).mp same.symm
  rw [ta, P.kTime_terminal eq first second] at ha
  rw [tb, P.kTime_terminal (Ne.symm eq) second first] at hb
  exact v ((x.terminal_of_mem first ha).symm.trans (y.terminal_of_mem second hb))

end General

variable {T : TopologicalS2Thrackle S theta2610SimpleGraph} {P : ParameterizedEdges T}
variable {D : PlanarDrawing P} {e : Edge} {r : ℝ} {C : CrossBlocks D} {fn : Assign}
variable (x y : KPortAt D e r)

/-- Every vertex in Θ is incident to an edge, hence its position is finite
in the plane chart. -/
theorem vertex_mem_iff (ex : ExactArcs T) (w : Fin 17) :
    D.proj (T.vertexPos w) ∈ range x.leg.path ↔ w = x.v := by
  have len : 0 < (D2ThetaRotation.rotation false w).length := by
    rw [D2ThetaRotation.rotation_length]
    split <;> decide
  exact x.vertex_edge_mem_iff ex ((D2ThetaRotation.mem_rotation_iff false w _).mp
    (List.getElem_mem len))

theorem meets_iff (B : D.KAdapted e r) (ex : ExactArcs T) (v : x.v ≠ y.v)
    (keep : Agrees 1939 C.bandPrimary fn) :
    (theta2610SimpleGraph.mustCross x.f y.f = true ∧
      (KCompare.meetsLeg e y.f x.label).eval fn = true ∧
      (KCompare.meetsLeg e x.f y.label).eval fn = true) ↔
    (range x.leg.path ∩ range y.leg.path).Nonempty := by
  cases hc : theta2610SimpleGraph.mustCross x.f y.f with
  | false =>
    exact iff_of_false (fun h => Bool.noConfusion h.1)
      (fun ⟨_, hx, hy⟩ => disjoint_left.mp (x.leg_disjoint y ex v hc) hx hy)
  | true =>
    exact (and_iff_right rfl).trans (x.legs_meet_iff y B ex hc keep)

theorem meets_bool_iff (B : D.KAdapted e r) (ex : ExactArcs T) (v : x.v ≠ y.v)
    (keep : Agrees 1939 C.bandPrimary fn) :
    (theta2610SimpleGraph.mustCross x.f y.f &&
      (KCompare.meetsLeg e y.f x.label).eval fn &&
      (KCompare.meetsLeg e x.f y.label).eval fn) = true ↔
    (range x.leg.path ∩ range y.leg.path).Nonempty := by
  rw [Bool.and_eq_true, Bool.and_eq_true, and_assoc]
  exact x.meets_iff y B ex v keep

end Db666.D2Geometry.KPortAt

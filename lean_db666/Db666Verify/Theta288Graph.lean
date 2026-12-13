import Db666Verify.ContinuousTopologyBridge

/-!
# Theta288Graph: Kernel-Verified Simple Graph Definition of $\Theta(2,8,8)$

Defines `theta288SimpleGraph : SimpleGraphFin` matching `make_theta(2, 8, 8, ...)`
in `tk_db666_proto.py` (`|V| = 17, |E| = 18, |X| = 132`, bipartite with two degree-3
poles `0, 1` and fifteen degree-2 internal vertices,
`|V^×| = 149, |E^×| = 282, |F^×| = 135, χ = 2`).
-/

namespace Db666

/-- Exact edge list of $\Theta(2,8,8)$ matching `make_theta(2, 8, 8)`. -/
def theta288Edges : Array (Nat × Nat) :=
  #[ (0, 2), (2, 1), (0, 3), (3, 4), (4, 5), (5, 6), (6, 7), (7, 8), (8, 9), (9, 1), (0, 10), (10, 11), (11, 12), (12, 13), (13, 14), (14, 15), (15, 16), (16, 1) ]

def theta288Endpoints (e : Fin 18) : Fin 17 × Fin 17 :=
  match e.val with
  | 0 => (⟨0, by decide⟩, ⟨2, by decide⟩)
  | 1 => (⟨2, by decide⟩, ⟨1, by decide⟩)
  | 2 => (⟨0, by decide⟩, ⟨3, by decide⟩)
  | 3 => (⟨3, by decide⟩, ⟨4, by decide⟩)
  | 4 => (⟨4, by decide⟩, ⟨5, by decide⟩)
  | 5 => (⟨5, by decide⟩, ⟨6, by decide⟩)
  | 6 => (⟨6, by decide⟩, ⟨7, by decide⟩)
  | 7 => (⟨7, by decide⟩, ⟨8, by decide⟩)
  | 8 => (⟨8, by decide⟩, ⟨9, by decide⟩)
  | 9 => (⟨9, by decide⟩, ⟨1, by decide⟩)
  | 10 => (⟨0, by decide⟩, ⟨10, by decide⟩)
  | 11 => (⟨10, by decide⟩, ⟨11, by decide⟩)
  | 12 => (⟨11, by decide⟩, ⟨12, by decide⟩)
  | 13 => (⟨12, by decide⟩, ⟨13, by decide⟩)
  | 14 => (⟨13, by decide⟩, ⟨14, by decide⟩)
  | 15 => (⟨14, by decide⟩, ⟨15, by decide⟩)
  | 16 => (⟨15, by decide⟩, ⟨16, by decide⟩)
  | 17 => (⟨16, by decide⟩, ⟨1, by decide⟩)
  | _ => (⟨0, by decide⟩, ⟨2, by decide⟩)

/-- The theta graph $\Theta(2,8,8)$ (`|V| = 17, |E| = 18, |X| = 132`). -/
def theta288SimpleGraph : SimpleGraphFin where
  numVerts := 17
  numEdges := 18
  endpoints := theta288Endpoints
  no_loops := by decide
  no_parallel := by decide

/-- 2-coloring witnessing that $\Theta(2,8,8)$ is bipartite (`0` and `1` have the same parity). -/
def theta288BipartiteColor (v : Fin 17) : Bool :=
  match v.val with
  | 0 | 1 | 4 | 6 | 8 | 11 | 13 | 15 => false
  | _ => true

theorem theta288_is_bipartite :
    ∀ e : Fin 18,
      theta288BipartiteColor (theta288SimpleGraph.endpoints e).1 ≠
      theta288BipartiteColor (theta288SimpleGraph.endpoints e).2 := by
  decide

theorem theta288_degree_sequence :
    theta288SimpleGraph.vertexDeg ⟨0, by decide⟩ = 3 ∧
    theta288SimpleGraph.vertexDeg ⟨1, by decide⟩ = 3 ∧
    (∀ v : Fin 17, 2 ≤ v.val → theta288SimpleGraph.vertexDeg v = 2) := by
  refine ⟨by decide, by decide, ?_⟩
  intro v hv
  have hall : (List.finRange 17).all (fun u => !(2 ≤ u.val) || theta288SimpleGraph.vertexDeg u == 2) = true := by
    decide
  have hmem := (List.all_eq_true.mp hall) v (List.mem_finRange v)
  simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, beq_iff_eq] at hmem
  rcases hmem with hnot | heq
  · exact absurd hv hnot
  · exact heq

set_option maxRecDepth 8192 in
theorem theta288_combinatorial_invariants :
    theta288SimpleGraph.numVerts = 17 ∧
    theta288SimpleGraph.numEdges = 18 ∧
    theta288SimpleGraph.allEdgePairs.length = 153 ∧
    theta288SimpleGraph.numAdjPairs = 21 ∧
    theta288SimpleGraph.numCrossings = 132 := by
  decide

/-- Any combinatorial thrackle planarization of $\Theta(2,8,8)$ has
    `|X| = 132, |V^×| = 149, |E^×| = 282, |F^×| = 135`. -/
theorem theta288_planarization_counts (P : ThracklePlanarization theta288SimpleGraph)
    (numFaces : Nat)
    (hEuler : ((theta288SimpleGraph.numVerts + P.numCrossVerts : Nat) : Int) -
              (P.numPlanarEdges : Int) + (numFaces : Int) = 2) :
    P.numCrossVerts = 132 ∧
    theta288SimpleGraph.numVerts + P.numCrossVerts = 149 ∧
    P.numPlanarEdges = 282 ∧
    numFaces = 135 := by
  have hinv := theta288_combinatorial_invariants
  have hx : P.numCrossVerts = 132 := by rw [P.thrackle_crossing_count, hinv.2.2.2.2]
  have hv : theta288SimpleGraph.numVerts + P.numCrossVerts = 149 := by
    rw [hinv.1, hx]
  have he : P.numPlanarEdges = 282 := by
    rw [P.thrackle_planar_edge_count, hinv.2.1, hx]
  have hf : numFaces = 135 := by
    rw [hv, he] at hEuler
    omega
  exact ⟨hx, hv, he, hf⟩

end Db666

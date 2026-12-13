import Db666Verify.ContinuousTopologyBridge

/-!
# Theta2610Graph: Kernel-Verified Simple Graph Definition of $\Theta(2,6,10)$

Defines `theta2610SimpleGraph : SimpleGraphFin` matching `make_theta(2, 6, 10, ...)`
in `tk_db666_proto.py` / `export_theta2610_cegar.py` (`|V| = 17, |E| = 18, |X| = 132`,
bipartite with two degree-3 poles `0, 1` and fifteen degree-2 internal vertices,
`|V^×| = 149, |E^×| = 282, |F^×| = 135, χ = 2`).
-/

namespace Db666

/-- Exact edge list of $\Theta(2,6,10)$ matching `make_theta(2, 6, 10)`. -/
def theta2610Edges : Array (Nat × Nat) :=
  #[ (0, 2), (2, 1), (0, 3), (3, 4), (4, 5), (5, 6), (6, 7), (7, 1), (0, 8), (8, 9), (9, 10), (10, 11), (11, 12), (12, 13), (13, 14), (14, 15), (15, 16), (16, 1) ]

def theta2610Endpoints (e : Fin 18) : Fin 17 × Fin 17 :=
  match e.val with
  | 0 => (⟨0, by decide⟩, ⟨2, by decide⟩)
  | 1 => (⟨2, by decide⟩, ⟨1, by decide⟩)
  | 2 => (⟨0, by decide⟩, ⟨3, by decide⟩)
  | 3 => (⟨3, by decide⟩, ⟨4, by decide⟩)
  | 4 => (⟨4, by decide⟩, ⟨5, by decide⟩)
  | 5 => (⟨5, by decide⟩, ⟨6, by decide⟩)
  | 6 => (⟨6, by decide⟩, ⟨7, by decide⟩)
  | 7 => (⟨7, by decide⟩, ⟨1, by decide⟩)
  | 8 => (⟨0, by decide⟩, ⟨8, by decide⟩)
  | 9 => (⟨8, by decide⟩, ⟨9, by decide⟩)
  | 10 => (⟨9, by decide⟩, ⟨10, by decide⟩)
  | 11 => (⟨10, by decide⟩, ⟨11, by decide⟩)
  | 12 => (⟨11, by decide⟩, ⟨12, by decide⟩)
  | 13 => (⟨12, by decide⟩, ⟨13, by decide⟩)
  | 14 => (⟨13, by decide⟩, ⟨14, by decide⟩)
  | 15 => (⟨14, by decide⟩, ⟨15, by decide⟩)
  | 16 => (⟨15, by decide⟩, ⟨16, by decide⟩)
  | 17 => (⟨16, by decide⟩, ⟨1, by decide⟩)
  | _ => (⟨0, by decide⟩, ⟨2, by decide⟩)

/-- The theta graph $\Theta(2,6,10)$ (`|V| = 17, |E| = 18, |X| = 132`). -/
def theta2610SimpleGraph : SimpleGraphFin where
  numVerts := 17
  numEdges := 18
  endpoints := theta2610Endpoints
  no_loops := by decide
  no_parallel := by decide

/-- 2-coloring witnessing that $\Theta(2,6,10)$ is bipartite (`0` and `1` have the same parity). -/
def theta2610BipartiteColor (v : Fin 17) : Bool :=
  match v.val with
  | 0 | 1 | 4 | 6 | 9 | 11 | 13 | 15 => false
  | _ => true

theorem theta2610_is_bipartite :
    ∀ e : Fin 18,
      theta2610BipartiteColor (theta2610SimpleGraph.endpoints e).1 ≠
      theta2610BipartiteColor (theta2610SimpleGraph.endpoints e).2 := by
  decide

theorem theta2610_degree_sequence :
    theta2610SimpleGraph.vertexDeg ⟨0, by decide⟩ = 3 ∧
    theta2610SimpleGraph.vertexDeg ⟨1, by decide⟩ = 3 ∧
    (∀ v : Fin 17, 2 ≤ v.val → theta2610SimpleGraph.vertexDeg v = 2) := by
  refine ⟨by decide, by decide, ?_⟩
  intro v hv
  have hall : (List.finRange 17).all (fun u => !(2 ≤ u.val) || theta2610SimpleGraph.vertexDeg u == 2) = true := by
    decide
  have hmem := (List.all_eq_true.mp hall) v (List.mem_finRange v)
  simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, beq_iff_eq] at hmem
  rcases hmem with hnot | heq
  · exact absurd hv hnot
  · exact heq

set_option maxRecDepth 8192 in
theorem theta2610_combinatorial_invariants :
    theta2610SimpleGraph.numVerts = 17 ∧
    theta2610SimpleGraph.numEdges = 18 ∧
    theta2610SimpleGraph.allEdgePairs.length = 153 ∧
    theta2610SimpleGraph.numAdjPairs = 21 ∧
    theta2610SimpleGraph.numCrossings = 132 := by
  decide

/-- Any combinatorial thrackle planarization of $\Theta(2,6,10)$ has
    `|X| = 132, |V^×| = 149, |E^×| = 282, |F^×| = 135`. -/
theorem theta2610_planarization_counts (P : ThracklePlanarization theta2610SimpleGraph)
    (numFaces : Nat)
    (hEuler : ((theta2610SimpleGraph.numVerts + P.numCrossVerts : Nat) : Int) -
              (P.numPlanarEdges : Int) + (numFaces : Int) = 2) :
    P.numCrossVerts = 132 ∧
    theta2610SimpleGraph.numVerts + P.numCrossVerts = 149 ∧
    P.numPlanarEdges = 282 ∧
    numFaces = 135 := by
  have hinv := theta2610_combinatorial_invariants
  have hx : P.numCrossVerts = 132 := by rw [P.thrackle_crossing_count, hinv.2.2.2.2]
  have hv : theta2610SimpleGraph.numVerts + P.numCrossVerts = 149 := by
    rw [hinv.1, hx]
  have he : P.numPlanarEdges = 282 := by
    rw [P.thrackle_planar_edge_count, hinv.2.1, hx]
  have hf : numFaces = 135 := by
    rw [hv, he] at hEuler
    omega
  exact ⟨hx, hv, he, hf⟩

end Db666

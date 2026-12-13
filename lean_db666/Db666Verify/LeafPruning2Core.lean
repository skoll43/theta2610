import Db666Verify.Factor6Discharging

/-!
# LeafPruning2Core: Constructive Iterative Leaf-Pruning to the 2-Core

Formalizes iterative deletion of isolated vertices (degree 0) and leaves (degree 1)
on finite simple undirected graphs in pure Lean 4 core (`0 sorry`, `0` custom axioms,
`0 native_decide`, `0 unsafe`, `0 partial def`, `0` warnings).

## Main Results
1. `FinGraph`: Finite simple undirected graph with duplicate-free vertex list
   `verts : List Nat` and canonical (`u < v`) duplicate-free edge list
   `edges : List (Nat × Nat)` with endpoints in `verts`, plus exact degree `deg G v`
   and induced subgraph predicate `IsInducedSubgraph H G`.
2. Single-step pruning lemmas (`deleteVertex_iso_counts`, `deleteVertex_leaf_counts`,
   `deleteVertex_leaf_unique_edge`, `deleteVertex_isInducedSubgraph`):
   - Deleting a degree-0 vertex removes 1 vertex and 0 edges, preserving graph validity.
   - Deleting a degree-1 vertex (leaf) and its unique incident edge removes 1 vertex
     and 1 edge, preserving graph validity.
3. `pruneTo2Core` and `exists_twoCore_decomposition`:
   Constructive 2-core reduction proved by strong induction on `G.verts.length`:
   every `FinGraph` `G` reduces to an induced subgraph `Gcore` with
   `∀ v ∈ Gcore.verts, Gcore.deg v ≥ 2`, together with `kLeaf kIso : Nat` satisfying
   `G.verts.length = Gcore.verts.length + kLeaf + kIso` and
   `G.edges.length = Gcore.edges.length + kLeaf`.
4. `forest_edges_le_verts`:
   If `Gcore.verts = []` (acyclic/forest), then `G.edges.length = kLeaf` and
   `G.edges.length ≤ G.verts.length`.
5. `factor6_restore_leaves_and_isolated` & `factor6_graph_bound_of_twoCore`:
   Restoring `kLeaf` leaves and `kIso` isolated vertices preserves
   `46 * m + c ≤ 57 * n`.
6. Concrete non-vacuous constructive witnesses (`witnessC6LeafIso` and
   `witnessForestP3Iso`).
-/

namespace Db666

/-! ## 1. Auxiliary List Lemmas (Pure Lean 4 Core) -/

private theorem nodup_filter_aux {α : Type} (p : α → Bool) :
    ∀ {l : List α}, l.Nodup → (l.filter p).Nodup
  | [], _ => List.nodup_nil
  | x :: xs, hnd => by
    rw [List.nodup_cons] at hnd
    cases hpx : p x
    · simp only [List.filter, hpx]
      exact nodup_filter_aux p hnd.2
    · simp only [List.filter, hpx]
      rw [List.nodup_cons]
      refine ⟨?_, nodup_filter_aux p hnd.2⟩
      intro hmem
      exact hnd.1 (List.mem_filter.mp hmem).1

private theorem length_filter_not_add_length_filter {α : Type} (p : α → Bool) :
    ∀ (l : List α), (l.filter (fun x => !p x)).length + (l.filter p).length = l.length
  | [] => rfl
  | x :: xs => by
    have ih := length_filter_not_add_length_filter p xs
    cases hpx : p x <;> simp [List.filter, hpx] <;> omega

private theorem filter_bne_eq_self_of_not_mem {α : Type} [DecidableEq α] [BEq α] [LawfulBEq α]
    (v : α) : ∀ {l : List α}, v ∉ l → l.filter (fun u => u != v) = l
  | [], _ => rfl
  | x :: xs, hnot => by
    have hxv : x ≠ v := fun h => hnot (h ▸ List.mem_cons_self)
    have hxs : v ∉ xs := fun h => hnot (List.mem_cons_of_mem x h)
    have hb : (x != v) = true := by simp [bne, hxv]
    simp only [List.filter, hb]
    exact congrArg (x :: ·) (filter_bne_eq_self_of_not_mem v hxs)

private theorem length_filter_bne_add_one {α : Type} [DecidableEq α] [BEq α] [LawfulBEq α]
    (v : α) : ∀ {l : List α}, l.Nodup → v ∈ l → (l.filter (fun u => u != v)).length + 1 = l.length
  | [], _, hmem => absurd hmem List.not_mem_nil
  | x :: xs, hnd, hmem => by
    rw [List.nodup_cons] at hnd
    by_cases hxv : x = v
    · subst hxv
      have hb : (x != x) = false := by simp [bne]
      simp only [List.filter, hb]
      rw [filter_bne_eq_self_of_not_mem x hnd.1]
      rfl
    · have hb : (x != v) = true := by simp [bne, hxv]
      have hvxs : v ∈ xs := by
        rcases List.mem_cons.mp hmem with rfl | h
        · exact absurd rfl hxv
        · exact h
      simp only [List.filter, hb, List.length_cons]
      have ih := length_filter_bne_add_one v hnd.2 hvxs
      omega

private theorem list_eq_singleton_of_length_one {α : Type} :
    ∀ {l : List α}, l.length = 1 → ∃ e, l = [e]
  | [], h => by simp at h
  | [e], _ => ⟨e, rfl⟩
  | _ :: _ :: _, h => by simp at h

/-! ## 2. Finite Simple Undirected Graph (`FinGraph`) -/

/-- A finite simple undirected graph `G = (V, E)` represented by a duplicate-free
    vertex list `verts : List Nat` and a duplicate-free list of canonical
    undirected edges `edges : List (Nat × Nat)` with `u < v` and `u, v ∈ verts`. -/
structure FinGraph where
  verts : List Nat
  edges : List (Nat × Nat)
  verts_nodup : verts.Nodup
  edges_nodup : edges.Nodup
  edges_canon : ∀ e ∈ edges, e.1 < e.2
  edges_mem_verts : ∀ e ∈ edges, e.1 ∈ verts ∧ e.2 ∈ verts

namespace FinGraph

/-- Boolean incidence test: edge `e = (u, w)` is incident to vertex `v`. -/
def edgeIncident (v : Nat) (e : Nat × Nat) : Bool :=
  e.1 == v || e.2 == v

/-- List of all edges in `G` incident to vertex `v`. -/
def incidentEdges (G : FinGraph) (v : Nat) : List (Nat × Nat) :=
  G.edges.filter (edgeIncident v)

/-- Degree of vertex `v` in `G`: exact count of incident edges in `G.edges`. -/
def deg (G : FinGraph) (v : Nat) : Nat :=
  (G.incidentEdges v).length

/-- Every edge of a `FinGraph` is irreflexive (`u ≠ v`). -/
theorem edges_irrefl (G : FinGraph) {e : Nat × Nat} (he : e ∈ G.edges) : e.1 ≠ e.2 :=
  Nat.ne_of_lt (G.edges_canon e he)

/-- If `G` has no vertices, then `G` has no edges. -/
theorem empty_verts_edges_nil (G : FinGraph) (hV : G.verts = []) : G.edges = [] := by
  cases hE : G.edges with
  | nil => rfl
  | cons e rest =>
    have hmem : e ∈ G.edges := hE ▸ List.mem_cons_self
    have hv : e.1 ∈ G.verts := (G.edges_mem_verts e hmem).1
    rw [hV] at hv
    exact absurd hv List.not_mem_nil

/-- `H` is an induced subgraph of `G`: `H.verts ⊆ G.verts` and `H.edges` consists
    of exactly those edges of `G` with both endpoints in `H.verts`. -/
def IsInducedSubgraph (H G : FinGraph) : Prop :=
  (∀ v ∈ H.verts, v ∈ G.verts) ∧
  (∀ e, e ∈ H.edges ↔ e ∈ G.edges ∧ e.1 ∈ H.verts ∧ e.2 ∈ H.verts)

theorem isInducedSubgraph_refl (G : FinGraph) : IsInducedSubgraph G G := by
  refine ⟨fun _ hv => hv, fun e => ?_⟩
  constructor
  · intro he
    exact ⟨he, (G.edges_mem_verts e he).1, (G.edges_mem_verts e he).2⟩
  · intro h
    exact h.1

theorem isInducedSubgraph_trans {K H G : FinGraph}
    (hKH : IsInducedSubgraph K H) (hHG : IsInducedSubgraph H G) :
    IsInducedSubgraph K G := by
  refine ⟨fun v hv => hHG.1 v (hKH.1 v hv), fun e => ?_⟩
  rw [hKH.2 e, hHG.2 e]
  constructor
  · rintro ⟨⟨heG, _, _⟩, h1, h2⟩
    exact ⟨heG, h1, h2⟩
  · rintro ⟨heG, h1, h2⟩
    exact ⟨⟨heG, hKH.1 e.1 h1, hKH.1 e.2 h2⟩, h1, h2⟩

/-! ## 3. Single-Step Vertex Deletion & Pruning Lemmas -/

/-- Delete vertex `v` and all edges incident to `v` from `G`, preserving all
    `FinGraph` invariants. -/
def deleteVertex (G : FinGraph) (v : Nat) : FinGraph where
  verts := G.verts.filter (fun u => u != v)
  edges := G.edges.filter (fun e => !edgeIncident v e)
  verts_nodup := nodup_filter_aux (fun u => u != v) G.verts_nodup
  edges_nodup := nodup_filter_aux (fun e => !edgeIncident v e) G.edges_nodup
  edges_canon := by
    intro e he
    exact G.edges_canon e (List.mem_filter.mp he).1
  edges_mem_verts := by
    intro e he
    obtain ⟨heG, hnotinc⟩ := List.mem_filter.mp he
    obtain ⟨h1, h2⟩ := G.edges_mem_verts e heG
    simp only [edgeIncident, Bool.not_eq_true', Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hnotinc
    exact ⟨List.mem_filter.mpr ⟨h1, by simp [bne, hnotinc.1]⟩,
           List.mem_filter.mpr ⟨h2, by simp [bne, hnotinc.2]⟩⟩

/-- Deleting a vertex produces an induced subgraph of `G`. -/
theorem deleteVertex_isInducedSubgraph (G : FinGraph) (v : Nat) :
    IsInducedSubgraph (G.deleteVertex v) G := by
  refine ⟨?_, ?_⟩
  · intro u hu
    exact (List.mem_filter.mp hu).1
  · intro e
    simp only [deleteVertex, List.mem_filter, edgeIncident, Bool.not_eq_true',
      Bool.or_eq_false_iff, beq_eq_false_iff_ne, bne_iff_ne]
    constructor
    · rintro ⟨heG, h1, h2⟩
      obtain ⟨hv1, hv2⟩ := G.edges_mem_verts e heG
      exact ⟨heG, ⟨hv1, h1⟩, ⟨hv2, h2⟩⟩
    · rintro ⟨heG, ⟨_, h1⟩, ⟨_, h2⟩⟩
      exact ⟨heG, h1, h2⟩

/-- Deleting a vertex `v ∈ G.verts` removes exactly 1 vertex. -/
theorem deleteVertex_verts_length (G : FinGraph) {v : Nat} (hv : v ∈ G.verts) :
    (G.deleteVertex v).verts.length + 1 = G.verts.length :=
  length_filter_bne_add_one v G.verts_nodup hv

/-- Deleting any vertex `v` removes exactly `G.deg v` edges. -/
theorem deleteVertex_edges_length (G : FinGraph) (v : Nat) :
    (G.deleteVertex v).edges.length + G.deg v = G.edges.length :=
  length_filter_not_add_length_filter (edgeIncident v) G.edges

/-- **Single-Step Isolated-Vertex Pruning**:
    Deleting a degree-0 vertex `v ∈ G.verts` removes 1 vertex and 0 edges,
    producing an induced subgraph. -/
theorem deleteVertex_iso_counts (G : FinGraph) {v : Nat}
    (hv : v ∈ G.verts) (hdeg : G.deg v = 0) :
    IsInducedSubgraph (G.deleteVertex v) G ∧
    (G.deleteVertex v).verts.length + 1 = G.verts.length ∧
    (G.deleteVertex v).edges.length = G.edges.length := by
  have hE := G.deleteVertex_edges_length v
  rw [hdeg, Nat.add_zero] at hE
  exact ⟨G.deleteVertex_isInducedSubgraph v, G.deleteVertex_verts_length hv, hE⟩

/-- **Single-Step Leaf Pruning**:
    Deleting a degree-1 vertex (leaf) `v ∈ G.verts` removes 1 vertex and 1 edge,
    producing an induced subgraph. -/
theorem deleteVertex_leaf_counts (G : FinGraph) {v : Nat}
    (hv : v ∈ G.verts) (hdeg : G.deg v = 1) :
    IsInducedSubgraph (G.deleteVertex v) G ∧
    (G.deleteVertex v).verts.length + 1 = G.verts.length ∧
    (G.deleteVertex v).edges.length + 1 = G.edges.length := by
  have hE := G.deleteVertex_edges_length v
  rw [hdeg] at hE
  exact ⟨G.deleteVertex_isInducedSubgraph v, G.deleteVertex_verts_length hv, hE⟩

/-- A degree-1 vertex `v` has a unique incident edge `e` in `G.edges`, which is
    the sole edge removed by `G.deleteVertex v`. -/
theorem deleteVertex_leaf_unique_edge (G : FinGraph) {v : Nat} (hdeg : G.deg v = 1) :
    ∃ e, G.incidentEdges v = [e] ∧
         e ∈ G.edges ∧
         e ∉ (G.deleteVertex v).edges ∧
         ∀ e' ∈ G.edges, e' ≠ e → e' ∈ (G.deleteVertex v).edges := by
  obtain ⟨e, heq⟩ := list_eq_singleton_of_length_one hdeg
  have heInc : e ∈ G.incidentEdges v := by rw [heq]; exact List.mem_cons_self
  obtain ⟨heG, hinc⟩ := List.mem_filter.mp heInc
  refine ⟨e, heq, heG, ?_, ?_⟩
  · intro hmem
    have hnot := (List.mem_filter.mp hmem).2
    rw [hinc] at hnot
    cases hnot
  · intro e' he'G hne
    apply List.mem_filter.mpr
    refine ⟨he'G, ?_⟩
    cases hinc' : edgeIncident v e' with
    | false => rfl
    | true =>
      have hmem' : e' ∈ G.incidentEdges v := List.mem_filter.mpr ⟨he'G, hinc'⟩
      rw [heq, List.mem_singleton] at hmem'
      exact absurd hmem' hne

/-! ## 4. Constructive 2-Core Pruning & Strong Induction Theorem -/

/-- First vertex in `G.verts` of degree `< 2`, if any exists. -/
def findLowDegVertex (G : FinGraph) : Option Nat :=
  G.verts.find? (fun v => decide (G.deg v < 2))

private theorem findLowDegVertex_some {G : FinGraph} {v : Nat}
    (h : G.findLowDegVertex = some v) : v ∈ G.verts ∧ G.deg v < 2 := by
  unfold findLowDegVertex at h
  have hmem := List.mem_of_find?_eq_some h
  have hpred := List.find?_some h
  exact ⟨hmem, of_decide_eq_true hpred⟩

private theorem findLowDegVertex_none {G : FinGraph}
    (h : G.findLowDegVertex = none) : ∀ v ∈ G.verts, G.deg v ≥ 2 := by
  unfold findLowDegVertex at h
  intro v hv
  have hnot : ¬decide (G.deg v < 2) = true := List.find?_eq_none.mp h v hv
  have hnotlt : ¬(G.deg v < 2) := fun hlt => hnot (decide_eq_true hlt)
  omega

/-- Structurally recursive fueled 2-core pruning loop: repeatedly deletes a
    vertex of degree `0` or `1`, tracking `(Gcore, kLeaf, kIso)`. -/
def pruneLoop : Nat → FinGraph → FinGraph × Nat × Nat
  | 0, G => (G, 0, 0)
  | fuel + 1, G =>
    match G.findLowDegVertex with
    | none => (G, 0, 0)
    | some v =>
      let (Gcore, kLeaf, kIso) := pruneLoop fuel (G.deleteVertex v)
      if G.deg v = 0 then
        (Gcore, kLeaf, kIso + 1)
      else
        (Gcore, kLeaf + 1, kIso)

/-- Constructive 2-core reduction of a finite simple graph `G`, returning
    `(Gcore, kLeaf, kIso)`. -/
def pruneTo2Core (G : FinGraph) : FinGraph × Nat × Nat :=
  pruneLoop G.verts.length G

/-- Strong induction invariant for `pruneLoop`: for every `n : Nat` and every
    `FinGraph` `G` with `G.verts.length ≤ n`, `pruneLoop n G` produces a valid
    2-core induced subgraph with exact vertex and edge accounting. -/
theorem pruneLoop_spec : ∀ (n : Nat) (G : FinGraph), G.verts.length ≤ n →
    let res := pruneLoop n G
    IsInducedSubgraph res.1 G ∧
    (∀ v ∈ res.1.verts, res.1.deg v ≥ 2) ∧
    G.verts.length = res.1.verts.length + res.2.1 + res.2.2 ∧
    G.edges.length = res.1.edges.length + res.2.1
  | 0, G, hlen => by
    have hV : G.verts = [] := List.eq_nil_of_length_eq_zero (Nat.le_zero.mp hlen)
    simp only [pruneLoop]
    refine ⟨isInducedSubgraph_refl G, ?_, by omega, by omega⟩
    intro v hv
    rw [hV] at hv
    exact absurd hv List.not_mem_nil
  | n + 1, G, hlen => by
    unfold pruneLoop
    cases hfind : G.findLowDegVertex with
    | none =>
      dsimp only
      exact ⟨isInducedSubgraph_refl G, findLowDegVertex_none hfind, by omega, by omega⟩
    | some v =>
      dsimp only
      obtain ⟨hvMem, hvDeg⟩ := findLowDegVertex_some hfind
      have hVlen : (G.deleteVertex v).verts.length + 1 = G.verts.length :=
        G.deleteVertex_verts_length hvMem
      have hG'le : (G.deleteVertex v).verts.length ≤ n := by omega
      have ih := pruneLoop_spec n (G.deleteVertex v) hG'le
      rcases hrec : pruneLoop n (G.deleteVertex v) with ⟨Gcore, kLeaf, kIso⟩
      rw [hrec] at ih
      dsimp only at ih
      obtain ⟨hInd', hCore', hV', hE'⟩ := ih
      have hInd : IsInducedSubgraph Gcore G :=
        isInducedSubgraph_trans hInd' (G.deleteVertex_isInducedSubgraph v)
      have hEdel : (G.deleteVertex v).edges.length + G.deg v = G.edges.length :=
        G.deleteVertex_edges_length v
      by_cases h0 : G.deg v = 0
      · simp only [h0, ↓reduceIte]
        refine ⟨hInd, hCore', ?_, ?_⟩ <;> omega
      · have h1 : G.deg v = 1 := by omega
        simp only [h0, ↓reduceIte]
        refine ⟨hInd, hCore', ?_, ?_⟩ <;> omega

end FinGraph

/-- **2-Core Decomposition Theorem (`exists_twoCore_decomposition`)**:
    Every finite simple graph `G` reduces to an induced subgraph `Gcore`
    (its 2-core, where `∀ v ∈ Gcore.verts, Gcore.deg v ≥ 2`) together with
    `kLeaf kIso : Nat` such that:
    - `G.verts.length = Gcore.verts.length + kLeaf + kIso`
    - `G.edges.length = Gcore.edges.length + kLeaf`. -/
theorem exists_twoCore_decomposition (G : FinGraph) :
    ∃ (Gcore : FinGraph) (kLeaf kIso : Nat),
      FinGraph.IsInducedSubgraph Gcore G ∧
      (∀ v ∈ Gcore.verts, Gcore.deg v ≥ 2) ∧
      G.verts.length = Gcore.verts.length + kLeaf + kIso ∧
      G.edges.length = Gcore.edges.length + kLeaf := by
  have hspec := FinGraph.pruneLoop_spec G.verts.length G (Nat.le_refl _)
  exact ⟨(FinGraph.pruneTo2Core G).1, (FinGraph.pruneTo2Core G).2.1, (FinGraph.pruneTo2Core G).2.2, hspec⟩

/-- **Forest Edge Bound Corollary (`forest_edges_le_verts`)**:
    If the 2-core of `G` is empty (`Gcore.verts = []`), then `G` is a forest
    with `G.edges.length = kLeaf` and `G.edges.length ≤ G.verts.length`. -/
theorem forest_edges_le_verts (G Gcore : FinGraph) (kLeaf kIso : Nat)
    (hEmpty : Gcore.verts = [])
    (hV : G.verts.length = Gcore.verts.length + kLeaf + kIso)
    (hE : G.edges.length = Gcore.edges.length + kLeaf) :
    G.edges.length = kLeaf ∧ G.edges.length ≤ G.verts.length := by
  have hEcore : Gcore.edges = [] := Gcore.empty_verts_edges_nil hEmpty
  have hV0 : Gcore.verts.length = 0 := by rw [hEmpty]; rfl
  have hE0 : Gcore.edges.length = 0 := by rw [hEcore]; rfl
  omega

/-! ## 5. Factor-6 Leaf & Isolated-Vertex Restoration Theorem -/

/-- **Factor-6 Leaf & Isolated-Vertex Restoration Theorem**:
    Restoring `kLeaf` pruned leaves and `kIso` isolated vertices to a 2-core
    satisfying `46 * mCore + c ≤ 57 * nCore` preserves `46 * m + c ≤ 57 * n`
    (each leaf adds `+11` slack and each isolated vertex adds `+57` slack). -/
theorem factor6_restore_leaves_and_isolated
    (n m nCore mCore kLeaf kIso c : Nat)
    (hCore : 46 * mCore + c ≤ 57 * nCore)
    (hn : n = nCore + kLeaf + kIso)
    (hm : m = mCore + kLeaf) :
    46 * m + c ≤ 57 * n := by
  have hLeaf := factor6_leaf_restore nCore mCore kLeaf c hCore
  omega

/-- Graph-level lifting of the Factor-6 bound from a `FinGraph`'s 2-core back
    to the full graph `G`. -/
theorem factor6_graph_bound_of_twoCore (G : FinGraph) (c : Nat)
    (hCore : ∀ Gcore : FinGraph,
      FinGraph.IsInducedSubgraph Gcore G →
      (∀ v ∈ Gcore.verts, Gcore.deg v ≥ 2) →
      46 * Gcore.edges.length + c ≤ 57 * Gcore.verts.length) :
    46 * G.edges.length + c ≤ 57 * G.verts.length := by
  obtain ⟨Gcore, kLeaf, kIso, hInd, hMinDeg, hV, hE⟩ :=
    exists_twoCore_decomposition G
  exact factor6_restore_leaves_and_isolated
    G.verts.length G.edges.length Gcore.verts.length Gcore.edges.length kLeaf kIso c
    (hCore Gcore hInd hMinDeg) hV hE

/-! ## 6. Constructive Non-Vacuity Test Witnesses -/

/-- Concrete test graph: 6-cycle `0-1-2-3-4-5-0` with pending leaf `(5, 6)`
    and isolated vertex `7` (`|V| = 8`, `|E| = 7`). -/
def witnessC6LeafIso : FinGraph where
  verts := [0, 1, 2, 3, 4, 5, 6, 7]
  edges := [(0, 1), (1, 2), (2, 3), (3, 4), (4, 5), (0, 5), (5, 6)]
  verts_nodup := by decide
  edges_nodup := by decide
  edges_canon := by decide
  edges_mem_verts := by decide

/-- Constructive verification that `pruneTo2Core witnessC6LeafIso` yields the
    exact 6-cycle 2-core with `kLeaf = 1` and `kIso = 1`. -/
theorem witnessC6LeafIso_twoCore_exact :
    (FinGraph.pruneTo2Core witnessC6LeafIso).1.verts = [0, 1, 2, 3, 4, 5] ∧
    (FinGraph.pruneTo2Core witnessC6LeafIso).1.edges =
      [(0, 1), (1, 2), (2, 3), (3, 4), (4, 5), (0, 5)] ∧
    (FinGraph.pruneTo2Core witnessC6LeafIso).2.1 = 1 ∧
    (FinGraph.pruneTo2Core witnessC6LeafIso).2.2 = 1 := by
  decide

/-- Concrete instantiation of `exists_twoCore_decomposition` on `witnessC6LeafIso`. -/
theorem witnessC6LeafIso_decomposition :
    ∃ (Gcore : FinGraph) (kLeaf kIso : Nat),
      FinGraph.IsInducedSubgraph Gcore witnessC6LeafIso ∧
      (∀ v ∈ Gcore.verts, Gcore.deg v ≥ 2) ∧
      Gcore.verts.length = 6 ∧
      Gcore.edges.length = 6 ∧
      kLeaf = 1 ∧
      kIso = 1 ∧
      witnessC6LeafIso.verts.length = Gcore.verts.length + kLeaf + kIso ∧
      witnessC6LeafIso.edges.length = Gcore.edges.length + kLeaf := by
  have hspec := FinGraph.pruneLoop_spec witnessC6LeafIso.verts.length witnessC6LeafIso (Nat.le_refl _)
  have hexact := witnessC6LeafIso_twoCore_exact
  refine ⟨(FinGraph.pruneTo2Core witnessC6LeafIso).1,
          (FinGraph.pruneTo2Core witnessC6LeafIso).2.1,
          (FinGraph.pruneTo2Core witnessC6LeafIso).2.2,
          hspec.1, hspec.2.1, ?_, ?_, hexact.2.2.1, hexact.2.2.2, hspec.2.2.1, hspec.2.2.2⟩
  · rw [hexact.1]; rfl
  · rw [hexact.2.1]; rfl

/-- Concrete forest witness: 3-vertex path `0-1-2` plus isolated vertex `3`
    (`|V| = 4`, `|E| = 2`), whose 2-core is empty (`kLeaf = 2`, `kIso = 2`). -/
def witnessForestP3Iso : FinGraph where
  verts := [0, 1, 2, 3]
  edges := [(0, 1), (1, 2)]
  verts_nodup := by decide
  edges_nodup := by decide
  edges_canon := by decide
  edges_mem_verts := by decide

theorem witnessForestP3Iso_empty_core :
    (FinGraph.pruneTo2Core witnessForestP3Iso).1.verts = [] ∧
    (FinGraph.pruneTo2Core witnessForestP3Iso).1.edges = [] ∧
    (FinGraph.pruneTo2Core witnessForestP3Iso).2.1 = 2 ∧
    (FinGraph.pruneTo2Core witnessForestP3Iso).2.2 = 2 := by
  decide

end Db666

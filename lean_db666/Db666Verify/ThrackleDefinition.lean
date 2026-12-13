import Db666Verify.ThrackleGraph
import Db666Verify.CombMapInvariants

/-!
# ThrackleDefinition: General Finite Simple Graphs & Combinatorial Thrackle Planarizations

Formalizes from first principles in pure Lean 4 core (`0 sorry`, `0` custom axioms,
`0 native_decide`, `0` warnings):

1. **Finite Cardinality Primitives (`fin_injective_le`, `fin_bijective_eq`)**:
   Constructive pigeonhole and bijection-cardinality theorems on `Fin n` (zero Mathlib).
2. **Finite Simple Graph (`SimpleGraphFin`)**:
   General structure with vertex set `Fin numVerts`, edge set `Fin numEdges`,
   endpoint incidence map `endpoints`, no self-loops, no parallel edges,
   computable adjacency (`edgesAdj`) and mandatory-crossing (`mustCross`) relations,
   and exact pair partition `allEdgePairs.length = numAdjPairs + numCrossings`.
3. **Combinatorial Thrackle Planarization (`ThracklePlanarization G`)**:
   Formalizes the genus-0 planarization combinatorial map $G^\times = (V^\times, E^\times, \sigma, \alpha)$
   of a thrackle drawing of any finite simple graph `G`:
   - **Thrackle Intersection Axiom**: distinct adjacent edges have 0 interior crossings;
     distinct disjoint edges have **exactly 1** interior crossing point $x_{e_1,e_2} \in X$,
     with no triple crossings (exact bijection between `X` and unordered disjoint edge pairs).
   - **Transverse Crossing Axiom**: every crossing vertex $x \in X$ has exact degree 4
     with strictly alternating cyclic order $(e_1^-, e_2^-, e_1^+, e_2^+)$ under the
     vertex rotation $\sigma$ (forbidding tangent touches and triple crossings).
   - **Universal Planarization Counting Identities** (proved for ANY `SimpleGraphFin G`):
     - `thrackle_crossing_count`: $|X| = \text{numCrossings}(G)$
     - `thrackle_planar_vertex_count`: $|V^\times| = |V| + |X|$
     - `thrackle_planar_edge_count`: $|E^\times| = |E| + 2|X|$
     - `thrackle_euler_forced_faces`: under $\chi = V^\times - E^\times + F^\times = 2$,
       $F^\times = 2 + |E| + |X| - |V|$.
4. **Kernel-Verified Instantiations**:
   - `db666SimpleGraph` (matching `db666Edges`, `db666EdgesAdj`, `db666MustCross` from `ThrackleGraph.lean`):
     $|V| = 17, |E| = 18, |X| = 132, |V^\times| = 149, |E^\times| = 282, |F^\times| = 135$.
   - `c6SimpleGraph` (the 6-cycle subgraph $C_6$ of $\mathrm{DB}(6,6,6)$):
     $|V| = 6, |E| = 6, |X| = 9, |V^\times| = 15, |E^\times| = 24, |F^\times| = 11$.
-/

namespace Db666

/-! ## 1. Constructive Finite Bijection Cardinality (`Fin n`) -/

/-- Transposition swapping `a` and `b` on `Fin n`. -/
def finSwap {n : Nat} (a b x : Fin n) : Fin n :=
  if x = a then b else if x = b then a else x

theorem finSwap_involutive {n : Nat} (a b x : Fin n) :
    finSwap a b (finSwap a b x) = x := by
  unfold finSwap
  by_cases hxa : x = a
  · subst hxa
    by_cases hab : x = b
    · subst hab; simp
    · have hba : b ≠ x := fun h => hab h.symm
      simp [hba]
  · by_cases hxb : x = b
    · subst hxb
      simp [hxa]
    · simp [hxa, hxb]

theorem finSwap_injective {n : Nat} (a b : Fin n) :
    ∀ x y : Fin n, finSwap a b x = finSwap a b y → x = y := by
  intro x y h
  have h2 := congrArg (finSwap a b) h
  rw [finSwap_involutive, finSwap_involutive] at h2
  exact h2

theorem finSwap_left {n : Nat} (a b : Fin n) : finSwap a b a = b := by
  unfold finSwap; simp

/-- Constructive pigeonhole principle: an injection `Fin n → Fin m` implies `n ≤ m`. -/
theorem fin_injective_le : ∀ {n m : Nat} (f : Fin n → Fin m),
    (∀ x y, f x = f y → x = y) → n ≤ m
  | 0, _, _, _ => Nat.zero_le _
  | n + 1, 0, f, _ => Fin.elim0 (f ⟨0, Nat.zero_lt_succ n⟩)
  | n + 1, m + 1, f, hinj => by
    let lastN : Fin (n + 1) := ⟨n, Nat.lt_succ_self n⟩
    let lastM : Fin (m + 1) := ⟨m, Nat.lt_succ_self m⟩
    let g : Fin (n + 1) → Fin (m + 1) := fun x => finSwap (f lastN) lastM (f x)
    have hg_inj : ∀ x y, g x = g y → x = y := fun x y h =>
      hinj x y (finSwap_injective (f lastN) lastM (f x) (f y) h)
    have hg_last : g lastN = lastM := finSwap_left (f lastN) lastM
    have hlt : ∀ x : Fin n, (g ⟨x.val, Nat.lt_succ_of_lt x.isLt⟩).val < m := by
      intro x
      have hne : g ⟨x.val, Nat.lt_succ_of_lt x.isLt⟩ ≠ lastM := by
        intro heq
        have hxeq : (⟨x.val, Nat.lt_succ_of_lt x.isLt⟩ : Fin (n + 1)) = lastN :=
          hg_inj _ _ (heq.trans hg_last.symm)
        have hval : x.val = n := congrArg (fun z : Fin (n + 1) => z.val) hxeq
        omega
      have hval_ne : (g ⟨x.val, Nat.lt_succ_of_lt x.isLt⟩).val ≠ m := by
        intro hv
        exact hne (Fin.ext hv)
      have hle := (g ⟨x.val, Nat.lt_succ_of_lt x.isLt⟩).isLt
      omega
    let f' : Fin n → Fin m := fun x => ⟨(g ⟨x.val, Nat.lt_succ_of_lt x.isLt⟩).val, hlt x⟩
    have hf'_inj : ∀ x y, f' x = f' y → x = y := by
      intro x y hxy
      have hgv : (g ⟨x.val, Nat.lt_succ_of_lt x.isLt⟩).val =
                 (g ⟨y.val, Nat.lt_succ_of_lt y.isLt⟩).val :=
        congrArg (fun z : Fin m => z.val) hxy
      have hge : g ⟨x.val, Nat.lt_succ_of_lt x.isLt⟩ = g ⟨y.val, Nat.lt_succ_of_lt y.isLt⟩ :=
        Fin.ext hgv
      have hxy' : (⟨x.val, Nat.lt_succ_of_lt x.isLt⟩ : Fin (n + 1)) =
                  ⟨y.val, Nat.lt_succ_of_lt y.isLt⟩ := hg_inj _ _ hge
      exact Fin.ext (congrArg (fun z : Fin (n + 1) => z.val) hxy')
    exact Nat.succ_le_succ (fin_injective_le f' hf'_inj)

/-- Two finite types `Fin n` and `Fin m` with mutually inverse maps have equal cardinality. -/
theorem fin_bijective_eq {n m : Nat} (f : Fin n → Fin m) (g : Fin m → Fin n)
    (hfg : ∀ x, g (f x) = x) (hgf : ∀ y, f (g y) = y) : n = m := by
  have h1 : n ≤ m := fin_injective_le f (fun x y h => by
    have := congrArg g h; rw [hfg, hfg] at this; exact this)
  have h2 : m ≤ n := fin_injective_le g (fun x y h => by
    have := congrArg f h; rw [hgf, hgf] at this; exact this)
  exact Nat.le_antisymm h1 h2

/-! ## 2. Constructive List Indexing Helpers for Duplicate-Free Lists -/

/-- Find the index of an element known to be in a list (constructive, zero `Classical.choice`). -/
def listFindIdx {α : Type} [DecidableEq α] (a : α) : (l : List α) → a ∈ l → Fin l.length
  | [], h => absurd h List.not_mem_nil
  | x :: xs, h =>
    if hax : a = x then
      ⟨0, Nat.zero_lt_succ xs.length⟩
    else
      have hmem : a ∈ xs := by
        cases h with
        | head => exact absurd rfl hax
        | tail _ h' => exact h'
      let idx := listFindIdx a xs hmem
      ⟨idx.val + 1, Nat.succ_lt_succ idx.isLt⟩

theorem listFindIdx_getElem {α : Type} [DecidableEq α] (a : α) :
    ∀ (l : List α) (h : a ∈ l), l[(listFindIdx a l h).val]'(listFindIdx a l h).isLt = a
  | [], h => absurd h List.not_mem_nil
  | x :: xs, h => by
    unfold listFindIdx
    split
    · rename_i hax
      simp [hax]
    · rename_i hax
      simpa using listFindIdx_getElem a xs _

theorem nodup_getElem_inj {α : Type} :
    ∀ {l : List α}, l.Nodup →
      ∀ (i j : Fin l.length), l[i.val]'i.isLt = l[j.val]'j.isLt → i = j
  | [], _, i, _, _ => Fin.elim0 i
  | x :: xs, hnd, ⟨0, _⟩, ⟨0, _⟩, _ => rfl
  | x :: xs, hnd, ⟨0, _⟩, ⟨j + 1, hj⟩, heq => by
    rw [List.nodup_cons] at hnd
    have hmem : xs[j]'(Nat.lt_of_succ_lt_succ hj) ∈ xs := List.getElem_mem _
    have hx : x = xs[j]'(Nat.lt_of_succ_lt_succ hj) := heq
    exact absurd (hx ▸ hmem) hnd.1
  | x :: xs, hnd, ⟨i + 1, hi⟩, ⟨0, _⟩, heq => by
    rw [List.nodup_cons] at hnd
    have hmem : xs[i]'(Nat.lt_of_succ_lt_succ hi) ∈ xs := List.getElem_mem _
    have hx : xs[i]'(Nat.lt_of_succ_lt_succ hi) = x := heq
    exact absurd (hx ▸ hmem) hnd.1
  | x :: xs, hnd, ⟨i + 1, hi⟩, ⟨j + 1, hj⟩, heq => by
    rw [List.nodup_cons] at hnd
    have hsub := nodup_getElem_inj hnd.2 ⟨i, Nat.lt_of_succ_lt_succ hi⟩
      ⟨j, Nat.lt_of_succ_lt_succ hj⟩ heq
    exact Fin.ext (congrArg (· + 1) (congrArg Fin.val hsub))

theorem nodup_listFindIdx_getElem {α : Type} [DecidableEq α] {l : List α} (hnd : l.Nodup)
    (i : Fin l.length) (hmem : l[i.val]'i.isLt ∈ l) :
    listFindIdx (l[i.val]'i.isLt) l hmem = i :=
  nodup_getElem_inj hnd _ i (listFindIdx_getElem _ l hmem)

theorem length_filter_add_filter_not {α : Type} (p : α → Bool) :
    ∀ (l : List α), (l.filter p).length + (l.filter (fun x => !p x)).length = l.length
  | [] => rfl
  | x :: xs => by
    have ih := length_filter_add_filter_not p xs
    cases hpx : p x <;> simp [List.filter, hpx] <;> omega

theorem nodup_filter_of_nodup {α : Type} (p : α → Bool) :
    ∀ {l : List α}, l.Nodup → (l.filter p).Nodup
  | [], _ => List.nodup_nil
  | x :: xs, hnd => by
    rw [List.nodup_cons] at hnd
    cases hpx : p x
    · simp only [List.filter, hpx]
      exact nodup_filter_of_nodup p hnd.2
    · simp only [List.filter, hpx]
      rw [List.nodup_cons]
      refine ⟨?_, nodup_filter_of_nodup p hnd.2⟩
      intro hmem
      exact hnd.1 (List.mem_filter.mp hmem).1

theorem nodup_map_of_inj {α β : Type} {f : α → β} (hinj : ∀ x y, f x = f y → x = y) :
    ∀ {l : List α}, l.Nodup → (l.map f).Nodup
  | [], _ => List.nodup_nil
  | x :: xs, hnd => by
    rw [List.nodup_cons] at hnd
    rw [List.map_cons, List.nodup_cons]
    refine ⟨?_, nodup_map_of_inj hinj hnd.2⟩
    intro hmem
    rw [List.mem_map] at hmem
    obtain ⟨y, hy, hfy⟩ := hmem
    exact hnd.1 (hinj y x hfy ▸ hy)

theorem nodup_append_of_disjoint {α : Type} :
    ∀ {l1 l2 : List α}, l1.Nodup → l2.Nodup → (∀ x, x ∈ l1 → x ∉ l2) → (l1 ++ l2).Nodup
  | [], _, _, h2, _ => h2
  | x :: xs, l2, h1, h2, hdisj => by
    rw [List.nodup_cons] at h1
    rw [List.cons_append, List.nodup_cons]
    refine ⟨?_, nodup_append_of_disjoint h1.2 h2 (fun y hy => hdisj y (List.mem_cons_of_mem x hy))⟩
    intro hmem
    rw [List.mem_append] at hmem
    cases hmem with
    | inl h => exact h1.1 h
    | inr h => exact hdisj x List.mem_cons_self h

theorem nodup_flatMap_pair {α β : Type} (g : α → List β)
    (hg : ∀ a, (g a).Nodup) :
    ∀ {l : List α}, l.Nodup → (l.flatMap fun a => (g a).map fun b => (a, b)).Nodup
  | [], _ => List.nodup_nil
  | a :: as, hnd => by
    rw [List.nodup_cons] at hnd
    rw [List.flatMap_cons]
    apply nodup_append_of_disjoint
    · exact nodup_map_of_inj (fun _ _ h => (Prod.mk.inj h).2) (hg a)
    · exact nodup_flatMap_pair g hg hnd.2
    · intro p hp hmem
      rw [List.mem_map] at hp
      obtain ⟨b, _, rfl⟩ := hp
      rw [List.mem_flatMap] at hmem
      obtain ⟨a', ha', hpair⟩ := hmem
      rw [List.mem_map] at hpair
      obtain ⟨b', _, heq⟩ := hpair
      have haa : a' = a := (Prod.mk.inj heq).1
      exact hnd.1 (haa ▸ ha')

/-- Convert a Boolean `all` check over `List.finRange n` into a universal quantifier over `Fin n`. -/
theorem forall_fin_of_all {n : Nat} (p : Fin n → Bool)
    (h : (List.finRange n).all p = true) : ∀ i : Fin n, p i = true :=
  fun i => List.all_eq_true.mp h i (List.mem_finRange i)

/-! ## 3. General Finite Simple Graph (`SimpleGraphFin`) -/

/--
A finite simple undirected graph `G = (V, E)` with vertex set `V = Fin numVerts`,
edge set `E = Fin numEdges`, and endpoint map `endpoints : Fin numEdges → Fin numVerts × Fin numVerts`
having no self-loops and no parallel edges.
-/
structure SimpleGraphFin where
  numVerts  : Nat
  numEdges  : Nat
  endpoints : Fin numEdges → Fin numVerts × Fin numVerts
  no_loops  : ∀ e : Fin numEdges, (endpoints e).1 ≠ (endpoints e).2
  no_parallel : ∀ e1 e2 : Fin numEdges, e1 ≠ e2 →
    ¬((endpoints e1).1 = (endpoints e2).1 ∧ (endpoints e1).2 = (endpoints e2).2) ∧
    ¬((endpoints e1).1 = (endpoints e2).2 ∧ (endpoints e1).2 = (endpoints e2).1)

namespace SimpleGraphFin

/-- Two distinct edges `e1, e2` of `G` are adjacent iff they share an endpoint. -/
def edgesAdj (G : SimpleGraphFin) (e1 e2 : Fin G.numEdges) : Bool :=
  let (a1, b1) := G.endpoints e1
  let (a2, b2) := G.endpoints e2
  (e1.val != e2.val) &&
  (a1.val == a2.val || a1.val == b2.val || b1.val == a2.val || b1.val == b2.val)

/-- Two distinct edges `e1, e2` of `G` are disjoint (must cross in a thrackle) iff non-adjacent. -/
def mustCross (G : SimpleGraphFin) (e1 e2 : Fin G.numEdges) : Bool :=
  (e1.val != e2.val) && !G.edgesAdj e1 e2

theorem edgesAdj_irrefl (G : SimpleGraphFin) (e : Fin G.numEdges) :
    G.edgesAdj e e = false := by
  simp [edgesAdj]

theorem edgesAdj_symm (G : SimpleGraphFin) (e1 e2 : Fin G.numEdges) :
    G.edgesAdj e1 e2 = G.edgesAdj e2 e1 := by
  apply Bool.eq_iff_iff.mpr
  unfold edgesAdj
  rcases G.endpoints e1 with ⟨a1, b1⟩
  rcases G.endpoints e2 with ⟨a2, b2⟩
  simp only [Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, beq_iff_eq]
  omega

theorem mustCross_irrefl (G : SimpleGraphFin) (e : Fin G.numEdges) :
    G.mustCross e e = false := by
  simp [mustCross]

theorem mustCross_symm (G : SimpleGraphFin) (e1 e2 : Fin G.numEdges) :
    G.mustCross e1 e2 = G.mustCross e2 e1 := by
  unfold mustCross
  rw [edgesAdj_symm]
  by_cases he : e1.val = e2.val
  · simp [he]
  · have h1 : (e1.val != e2.val) = true := by simp [bne, he]
    have h2 : (e2.val != e1.val) = true := by simp [bne, Ne.symm he]
    rw [h1, h2]

/-- Every pair of distinct edges is either adjacent or must cross (mutually exclusive). -/
theorem distinct_edges_adj_xor_mustCross (G : SimpleGraphFin) {e1 e2 : Fin G.numEdges}
    (hne : e1 ≠ e2) :
    G.mustCross e1 e2 = !G.edgesAdj e1 e2 := by
  unfold mustCross
  have hv : e1.val ≠ e2.val := fun h => hne (Fin.ext h)
  have hb : (e1.val != e2.val) = true := by simp [bne, hv]
  rw [hb, Bool.true_and]

/-- Canonical list of all unordered edge pairs `(e1, e2)` with `e1.val < e2.val`. -/
def allEdgePairs (G : SimpleGraphFin) : List (Fin G.numEdges × Fin G.numEdges) :=
  (List.finRange G.numEdges).flatMap fun e1 =>
    ((List.finRange G.numEdges).filter fun e2 => decide (e1.val < e2.val)).map fun e2 => (e1, e2)

/-- Canonical list of all unordered adjacent edge pairs of `G`. -/
def adjPairList (G : SimpleGraphFin) : List (Fin G.numEdges × Fin G.numEdges) :=
  G.allEdgePairs.filter fun p => G.edgesAdj p.1 p.2

/-- Canonical list of all unordered mandatory-crossing edge pairs of `G`. -/
def crossingList (G : SimpleGraphFin) : List (Fin G.numEdges × Fin G.numEdges) :=
  G.allEdgePairs.filter fun p => G.mustCross p.1 p.2

/-- Number of unordered adjacent edge pairs of `G`. -/
def numAdjPairs (G : SimpleGraphFin) : Nat := G.adjPairList.length

/-- Number of mandatory thrackle crossings `|X|` of `G` (disjoint edge pairs). -/
def numCrossings (G : SimpleGraphFin) : Nat := G.crossingList.length

theorem mem_allEdgePairs_iff (G : SimpleGraphFin) (p : Fin G.numEdges × Fin G.numEdges) :
    p ∈ G.allEdgePairs ↔ p.1.val < p.2.val := by
  rcases p with ⟨e1, e2⟩
  unfold allEdgePairs
  rw [List.mem_flatMap]
  constructor
  · rintro ⟨a, _, hm⟩
    rw [List.mem_map] at hm
    obtain ⟨b, hb, heq⟩ := hm
    rw [List.mem_filter] at hb
    have h1 : a = e1 := (Prod.mk.inj heq).1
    have h2 : b = e2 := (Prod.mk.inj heq).2
    subst h1; subst h2
    exact of_decide_eq_true hb.2
  · intro hlt
    refine ⟨e1, List.mem_finRange e1, ?_⟩
    rw [List.mem_map]
    refine ⟨e2, ?_, rfl⟩
    rw [List.mem_filter]
    exact ⟨List.mem_finRange e2, decide_eq_true hlt⟩

theorem allEdgePairs_nodup (G : SimpleGraphFin) : G.allEdgePairs.Nodup := by
  unfold allEdgePairs
  apply nodup_flatMap_pair
  · intro e1
    exact nodup_filter_of_nodup _ (List.nodup_finRange G.numEdges)
  · exact List.nodup_finRange G.numEdges

theorem crossingList_nodup (G : SimpleGraphFin) : G.crossingList.Nodup :=
  nodup_filter_of_nodup _ G.allEdgePairs_nodup

theorem mem_crossingList_iff (G : SimpleGraphFin) (p : Fin G.numEdges × Fin G.numEdges) :
    p ∈ G.crossingList ↔ p.1.val < p.2.val ∧ G.mustCross p.1 p.2 = true := by
  unfold crossingList
  rw [List.mem_filter, mem_allEdgePairs_iff]

/-- Every unordered edge pair of `G` is either adjacent or a mandatory crossing. -/
theorem total_edge_pairs_eq_adj_plus_crossings (G : SimpleGraphFin) :
    G.allEdgePairs.length = G.numAdjPairs + G.numCrossings := by
  unfold numAdjPairs numCrossings adjPairList crossingList
  have hfilt : G.allEdgePairs.filter (fun p => G.mustCross p.1 p.2) =
      G.allEdgePairs.filter (fun p => !G.edgesAdj p.1 p.2) := by
    apply List.filter_congr
    intro p hp
    have hlt : p.1.val < p.2.val := (G.mem_allEdgePairs_iff p).mp hp
    have hne : p.1 ≠ p.2 := fun h => Nat.ne_of_lt hlt (congrArg Fin.val h)
    exact G.distinct_edges_adj_xor_mustCross hne
  rw [hfilt]
  exact (length_filter_add_filter_not (fun p => G.edgesAdj p.1 p.2) G.allEdgePairs).symm

end SimpleGraphFin

/-! ## 4. Combinatorial Thrackle Planarization (`ThracklePlanarization G`) -/

/--
A **Combinatorial Thrackle Planarization** of a finite simple graph `G = (V, E)`:
the planarized combinatorial map $G^\times = (V^\times, E^\times, \sigma, \alpha)$ obtained
by replacing every interior edge-crossing with a degree-4 crossing vertex in $X$.

Encodes:
1. **Planarized Vertex Partition**: `V^\times ≅ V ⊔ X` via explicit bijection `vertToSum` / `sumToVert`.
2. **Thrackle Intersection Axiom**:
   - Adjacent or identical edges have **0** interior crossings (`crossingOf e1 e2 = none`).
   - Distinct disjoint edges have **exactly 1** interior crossing $x_{e_1,e_2} \in X$
     (`crossingOf e1 e2 = some x`), symmetric in `(e1, e2)`.
   - No triple crossings: `crossingPair : Fin numCrossVerts → Fin G.numEdges × Fin G.numEdges`
     establishes a 1-to-1 correspondence between $X$ and unordered disjoint edge pairs.
3. **Combinatorial Map & Dart Labels**:
   - `2 * numPlanarEdges` darts with bijective vertex rotation `sigma` (and twin involution `alphaFin`).
   - Every dart `d` has an origin vertex `dartVert d : Fin G.numVerts ⊕ Fin numCrossVerts`
     preserved by `sigma`, an underlying original edge `dartEdge d : Fin G.numEdges`, and
     a half-edge traversal sign `dartDir d : Bool` (`false` = incoming `e⁻`, `true` = outgoing `e⁺`).
4. **Original Endpoint Darts**:
   - Darts incident to original vertices `Sum.inl v` are in 1-to-1 correspondence with the
     `2 * |E|` edge endpoints `Fin G.numEdges × Bool`.
5. **Transverse Crossing Axiom**:
   - Every crossing vertex $x \in X$ (crossing `e1` and `e2`) has **exact degree 4** with
     four distinct darts `(d1_in, d2_in, d1_out, d2_out)` whose cyclic rotation order is
     strictly alternating: `σ(e1⁻) = e2⁻`, `σ(e2⁻) = e1⁺`, `σ(e1⁺) = e2⁺`, `σ(e2⁺) = e1⁻`.
   - This simultaneously forbids **tangent touches** (adjacent half-edges of the same edge)
     and **triple crossings** (degree > 4 or a third edge at `x`).
-/
structure ThracklePlanarization (G : SimpleGraphFin) where
  /-- Number of interior crossing vertices `|X|`. -/
  numCrossVerts  : Nat
  /-- Total number of planarized vertices `|V^\times|`. -/
  numPlanarVerts : Nat
  /-- Total number of planarized edges `|E^\times|`. -/
  numPlanarEdges : Nat

  /-- Bijection `V^\times ≃ V ⊔ X`. -/
  vertToSum : Fin numPlanarVerts → Fin G.numVerts ⊕ Fin numCrossVerts
  sumToVert : Fin G.numVerts ⊕ Fin numCrossVerts → Fin numPlanarVerts
  vert_left_inv  : ∀ v, sumToVert (vertToSum v) = v
  vert_right_inv : ∀ s, vertToSum (sumToVert s) = s

  /-- Thrackle intersection map: `some x` iff `e1` and `e2` cross at `x ∈ X`. -/
  crossingOf   : Fin G.numEdges → Fin G.numEdges → Option (Fin numCrossVerts)
  /-- Unique unordered disjoint edge pair `(e1 < e2)` meeting at crossing vertex `x ∈ X`. -/
  crossingPair : Fin numCrossVerts → Fin G.numEdges × Fin G.numEdges

  /-- **Thrackle Intersection Axiom (Symmetry)**: crossing is symmetric in `(e1, e2)`. -/
  crossing_symm : ∀ e1 e2, crossingOf e1 e2 = crossingOf e2 e1
  /-- **Thrackle Intersection Axiom (0 crossings for adjacent/identical edges)**. -/
  adj_no_crossing : ∀ e1 e2, G.mustCross e1 e2 = false → crossingOf e1 e2 = none
  /-- **Thrackle Intersection Axiom (Exactly 1 crossing for disjoint edges)**. -/
  disjoint_one_crossing : ∀ e1 e2, G.mustCross e1 e2 = true → ∃ x, crossingOf e1 e2 = some x
  /-- Every crossing vertex `x ∈ X` corresponds to an ordered disjoint pair `(e1 < e2)`. -/
  crossingPair_valid : ∀ x,
    (crossingPair x).1.val < (crossingPair x).2.val ∧
    G.mustCross (crossingPair x).1 (crossingPair x).2 = true
  /-- Left inverse: `crossingOf` on `crossingPair x` returns `some x`. -/
  crossingOf_crossingPair : ∀ x, crossingOf (crossingPair x).1 (crossingPair x).2 = some x
  /-- Right inverse (no triple crossings): `crossingOf e1 e2 = some x` determines `(e1, e2)`. -/
  crossingPair_crossingOf : ∀ e1 e2 x, e1.val < e2.val →
    crossingOf e1 e2 = some x → crossingPair x = (e1, e2)

  /-- Vertex rotation permutation `σ` on the `2 * |E^\times|` darts of `G^\times`. -/
  sigma : Fin (2 * numPlanarEdges) → Fin (2 * numPlanarEdges)
  sigma_bijective : IsBijective sigma

  /-- Origin vertex in `V ⊔ X` of each dart, invariant under `σ`. -/
  dartVert : Fin (2 * numPlanarEdges) → Fin G.numVerts ⊕ Fin numCrossVerts
  dartVert_sigma : ∀ d, dartVert (sigma d) = dartVert d

  /-- Underlying original edge `e ∈ E` and direction (`false` = `e⁻`, `true` = `e⁺`) of each dart. -/
  dartEdge : Fin (2 * numPlanarEdges) → Fin G.numEdges
  dartDir  : Fin (2 * numPlanarEdges) → Bool

  /-- Original-vertex endpoint darts: bijection between `Fin G.numEdges × Bool` and `V`-incident darts. -/
  endpointDart    : Fin G.numEdges → Bool → Fin (2 * numPlanarEdges)
  endpointDartInv : (d : Fin (2 * numPlanarEdges)) → (∃ v, dartVert d = Sum.inl v) →
                    Fin G.numEdges × Bool
  endpointDart_vert : ∀ e b,
    dartVert (endpointDart e b) = Sum.inl (if b then (G.endpoints e).2 else (G.endpoints e).1)
  endpointDart_edge : ∀ e b, dartEdge (endpointDart e b) = e
  endpointDart_left_inv : ∀ e b,
    endpointDartInv (endpointDart e b) ⟨_, endpointDart_vert e b⟩ = (e, b)
  endpointDart_right_inv : ∀ d (h : ∃ v, dartVert d = Sum.inl v),
    endpointDart (endpointDartInv d h).1 (endpointDartInv d h).2 = d

  /--
  **Transverse Crossing Axiom**:
  For each crossing vertex `x ∈ X` with crossing pair `(e1, e2) = crossingPair x`,
  `crossDart x k` (`k ∈ Fin 4`) lists the 4 darts around `x` in cyclic order:
  `k = 0 ↦ e1⁻`, `k = 1 ↦ e2⁻`, `k = 2 ↦ e1⁺`, `k = 3 ↦ e2⁺`.
  -/
  crossDart : Fin numCrossVerts → Fin 4 → Fin (2 * numPlanarEdges)
  /-- All 4 darts of `crossDart x` are incident to `x`. -/
  crossDart_vert : ∀ x k, dartVert (crossDart x k) = Sum.inr x
  /-- All 4 darts of `crossDart x` are pairwise distinct (exact degree 4). -/
  crossDart_inj  : ∀ x k1 k2, crossDart x k1 = crossDart x k2 → k1 = k2
  /-- Exhaustiveness (no extra darts / no triple crossings): every dart at `x` is one of the 4. -/
  crossDart_surj : ∀ x d, dartVert d = Sum.inr x → ∃ k, crossDart x k = d
  /-- Strictly alternating cyclic rotation order `σ(k) = (k + 1) mod 4`. -/
  crossDart_sigma : ∀ x (k : Fin 4),
    sigma (crossDart x k) = crossDart x ⟨(k.val + 1) % 4, Nat.mod_lt _ (by decide)⟩
  /-- Strictly alternating edge labels: `k ∈ {0, 2} ↦ e1`, `k ∈ {1, 3} ↦ e2`. -/
  crossDart_edge : ∀ x (k : Fin 4),
    dartEdge (crossDart x k) = if k.val % 2 = 0 then (crossingPair x).1 else (crossingPair x).2
  /-- Half-edge signs: `k ∈ {0, 1} ↦ false (⁻)`, `k ∈ {2, 3} ↦ true (⁺)`. -/
  crossDart_dir : ∀ x (k : Fin 4),
    dartDir (crossDart x k) = decide (k.val ≥ 2)

namespace ThracklePlanarization

/-! ### 4.1 Consequences of the Transverse Crossing Axiom -/

/--
**Theorem (Transversality Forbids Tangent Touches):**
At every crossing vertex `x ∈ X`, for every dart `d` incident to `x`, the next dart `σ(d)`
around `x` belongs to a **different** original edge (`dartEdge (σ d) ≠ dartEdge d`).
Thus no edge can touch another edge tangentially with two consecutive half-edges.
-/
theorem transverse_forbids_tangent {G : SimpleGraphFin} (P : ThracklePlanarization G)
    (x : Fin P.numCrossVerts) (d : Fin (2 * P.numPlanarEdges))
    (hd : P.dartVert d = Sum.inr x) :
    P.dartEdge (P.sigma d) ≠ P.dartEdge d := by
  obtain ⟨k, rfl⟩ := P.crossDart_surj x d hd
  rw [P.crossDart_sigma, P.crossDart_edge, P.crossDart_edge]
  have hlt := (P.crossingPair_valid x).1
  have hne : (P.crossingPair x).1 ≠ (P.crossingPair x).2 :=
    fun h => Nat.ne_of_lt hlt (congrArg Fin.val h)
  rcases k with ⟨kv, hkv⟩
  have hcases : kv = 0 ∨ kv = 1 ∨ kv = 2 ∨ kv = 3 := by omega
  rcases hcases with rfl | rfl | rfl | rfl
  · simp [hne.symm]
  · simp [hne]
  · simp [hne.symm]
  · simp [hne]

/--
**Theorem (Transversality Forbids Triple Crossings & Forces Exact 4-Cycles):**
At every crossing vertex `x ∈ X`, every incident dart `d` belongs to one of the two
edges `(crossingPair x).1` or `(crossingPair x).2`, and satisfies `σ⁴(d) = d`.
-/
theorem transverse_forbids_triple_crossing {G : SimpleGraphFin} (P : ThracklePlanarization G)
    (x : Fin P.numCrossVerts) (d : Fin (2 * P.numPlanarEdges))
    (hd : P.dartVert d = Sum.inr x) :
    (P.dartEdge d = (P.crossingPair x).1 ∨ P.dartEdge d = (P.crossingPair x).2) ∧
    P.sigma (P.sigma (P.sigma (P.sigma d))) = d := by
  obtain ⟨k, rfl⟩ := P.crossDart_surj x d hd
  constructor
  · rw [P.crossDart_edge]
    split
    · exact Or.inl rfl
    · exact Or.inr rfl
  · rw [P.crossDart_sigma, P.crossDart_sigma, P.crossDart_sigma, P.crossDart_sigma]
    congr 1
    apply Fin.ext
    rcases k with ⟨kv, hkv⟩
    dsimp only
    omega

/--
**Theorem (Face Permutation Bijectivity for Every Thrackle Planarization):**
Reuses `facePerm_bijective` from `CombMapInvariants.lean`: the induced face permutation
`φ = σ ∘ α` on the `2 * |E^\times|` darts of `G^\times` is bijective.
-/
theorem facePerm_bijective_planar {G : SimpleGraphFin} (P : ThracklePlanarization G) :
    IsBijective (P.sigma ∘ @alphaFin P.numPlanarEdges) :=
  facePerm_bijective P.sigma P.sigma_bijective

/-! ### 4.2 Universal Planarization Counting Identities (Any Finite Simple Graph `G`) -/

/-- Constructive extraction of the unique crossing vertex for a mandatory-crossing pair. -/
def crossingOfSome {G : SimpleGraphFin} (P : ThracklePlanarization G)
    (e1 e2 : Fin G.numEdges) (h : G.mustCross e1 e2 = true) : Fin P.numCrossVerts :=
  match hm : P.crossingOf e1 e2 with
  | some x => x
  | none =>
    absurd hm (by
      obtain ⟨x, hx⟩ := P.disjoint_one_crossing e1 e2 h
      rw [hx]
      intro hc
      cases hc)

theorem crossingOf_eq_some_crossingOfSome {G : SimpleGraphFin} (P : ThracklePlanarization G)
    (e1 e2 : Fin G.numEdges) (h : G.mustCross e1 e2 = true) :
    P.crossingOf e1 e2 = some (P.crossingOfSome e1 e2 h) := by
  unfold crossingOfSome
  split
  · rename_i x hx
    exact hx
  · rename_i hnone
    obtain ⟨x, hx⟩ := P.disjoint_one_crossing e1 e2 h
    rw [hx] at hnone
    cases hnone

/--
**Theorem 1 (Exact Crossing Vertex Count `|X| = numCrossings G`):**
For ANY finite simple graph `G` and ANY combinatorial thrackle planarization `P` of `G`,
the number of interior crossing vertices `|X|` equals `G.numCrossings`.
-/
theorem thrackle_crossing_count {G : SimpleGraphFin} (P : ThracklePlanarization G) :
    P.numCrossVerts = G.numCrossings := by
  let f : Fin P.numCrossVerts → Fin G.numCrossings := fun x =>
    listFindIdx (P.crossingPair x) G.crossingList
      ((G.mem_crossingList_iff (P.crossingPair x)).mpr (P.crossingPair_valid x))
  let g : Fin G.numCrossings → Fin P.numCrossVerts := fun i =>
    let p := G.crossingList[i.val]'i.isLt
    let hp := (G.mem_crossingList_iff p).mp (List.getElem_mem i.isLt)
    P.crossingOfSome p.1 p.2 hp.2
  apply fin_bijective_eq f g
  · intro x
    dsimp only [f, g]
    let idx := listFindIdx (P.crossingPair x) G.crossingList
      ((G.mem_crossingList_iff (P.crossingPair x)).mpr (P.crossingPair_valid x))
    have hget : G.crossingList[idx.val]'idx.isLt = P.crossingPair x :=
      listFindIdx_getElem (P.crossingPair x) G.crossingList _
    have hp : (G.crossingList[idx.val]'idx.isLt).1.val < (G.crossingList[idx.val]'idx.isLt).2.val ∧
        G.mustCross (G.crossingList[idx.val]'idx.isLt).1 (G.crossingList[idx.val]'idx.isLt).2 = true :=
      (G.mem_crossingList_iff _).mp (List.getElem_mem idx.isLt)
    have hsome := P.crossingOf_eq_some_crossingOfSome
      (G.crossingList[idx.val]'idx.isLt).1 (G.crossingList[idx.val]'idx.isLt).2 hp.2
    have hpair : P.crossingOf
        (G.crossingList[idx.val]'idx.isLt).1 (G.crossingList[idx.val]'idx.isLt).2 = some x := by
      rw [hget]
      exact P.crossingOf_crossingPair x
    rw [hpair] at hsome
    exact (Option.some.inj hsome).symm
  · intro i
    dsimp only [f, g]
    have hp := (G.mem_crossingList_iff (G.crossingList[i.val]'i.isLt)).mp (List.getElem_mem i.isLt)
    have hsome := P.crossingOf_eq_some_crossingOfSome
      (G.crossingList[i.val]'i.isLt).1 (G.crossingList[i.val]'i.isLt).2 hp.2
    have hpair : P.crossingPair (P.crossingOfSome
        (G.crossingList[i.val]'i.isLt).1 (G.crossingList[i.val]'i.isLt).2 hp.2) =
        G.crossingList[i.val]'i.isLt :=
      P.crossingPair_crossingOf _ _ _ hp.1 hsome
    have heq : ∀ (p : Fin G.numEdges × Fin G.numEdges) (h1 : p ∈ G.crossingList),
        p = G.crossingList[i.val]'i.isLt → listFindIdx p G.crossingList h1 = i := by
      intro p h1 hpeq
      subst hpeq
      exact nodup_listFindIdx_getElem G.crossingList_nodup i h1
    exact heq _ _ hpair

/-- Constructive bijection `Fin a ⊕ Fin b → Fin (a + b)`. -/
def sumToFinAdd {a b : Nat} : Fin a ⊕ Fin b → Fin (a + b)
  | Sum.inl x => ⟨x.val, Nat.lt_of_lt_of_le x.isLt (Nat.le_add_right a b)⟩
  | Sum.inr y => ⟨a + y.val, Nat.add_lt_add_left y.isLt a⟩

/-- Constructive inverse `Fin (a + b) → Fin a ⊕ Fin b`. -/
def finAddToSum {a b : Nat} (z : Fin (a + b)) : Fin a ⊕ Fin b :=
  if h : z.val < a then
    Sum.inl ⟨z.val, h⟩
  else
    Sum.inr ⟨z.val - a, by omega⟩

theorem finAddToSum_sumToFinAdd {a b : Nat} (s : Fin a ⊕ Fin b) :
    finAddToSum (sumToFinAdd s) = s := by
  cases s with
  | inl x =>
    unfold sumToFinAdd finAddToSum
    simp [x.isLt]
  | inr y =>
    unfold sumToFinAdd finAddToSum
    have hnot : ¬(a + y.val < a) := by omega
    simp [hnot]

theorem sumToFinAdd_finAddToSum {a b : Nat} (z : Fin (a + b)) :
    sumToFinAdd (finAddToSum z) = z := by
  unfold finAddToSum
  split
  · rfl
  · rename_i h
    apply Fin.ext
    dsimp [sumToFinAdd]
    omega

/--
**Theorem 2 (Planarized Vertex Count `|V^\times| = |V| + |X|`):**
For ANY finite simple graph `G` and ANY combinatorial thrackle planarization `P` of `G`,
`|V^\times| = |V| + |X|` (and equivalently `|V^\times| = |V| + numCrossings G`).
-/
theorem thrackle_planar_vertex_count {G : SimpleGraphFin} (P : ThracklePlanarization G) :
    P.numPlanarVerts = G.numVerts + P.numCrossVerts := by
  apply fin_bijective_eq (fun v => sumToFinAdd (P.vertToSum v))
    (fun z => P.sumToVert (finAddToSum z))
  · intro v
    rw [finAddToSum_sumToFinAdd, P.vert_left_inv]
  · intro z
    rw [P.vert_right_inv, sumToFinAdd_finAddToSum]

theorem thrackle_planar_vertex_count_eq {G : SimpleGraphFin} (P : ThracklePlanarization G) :
    P.numPlanarVerts = G.numVerts + G.numCrossings := by
  rw [P.thrackle_planar_vertex_count, P.thrackle_crossing_count]

/-- Find the unique index `k : Fin 4` of a dart `d` incident to crossing vertex `x` (constructive). -/
def findCrossIdx {G : SimpleGraphFin} (P : ThracklePlanarization G)
    (x : Fin P.numCrossVerts) (d : Fin (2 * P.numPlanarEdges)) : Fin 4 :=
  if P.crossDart x 0 = d then 0
  else if P.crossDart x 1 = d then 1
  else if P.crossDart x 2 = d then 2
  else 3

theorem crossDart_findCrossIdx {G : SimpleGraphFin} (P : ThracklePlanarization G)
    (x : Fin P.numCrossVerts) (d : Fin (2 * P.numPlanarEdges))
    (hd : P.dartVert d = Sum.inr x) :
    P.crossDart x (P.findCrossIdx x d) = d := by
  unfold findCrossIdx
  by_cases h0 : P.crossDart x 0 = d
  · simp [h0]
  · by_cases h1 : P.crossDart x 1 = d
    · simp [h0, h1]
    · by_cases h2 : P.crossDart x 2 = d
      · simp [h0, h1, h2]
      · simp only [h0, h1, h2, ↓reduceIte]
        obtain ⟨⟨kv, hkv⟩, hk⟩ := P.crossDart_surj x d hd
        have hcases : kv = 0 ∨ kv = 1 ∨ kv = 2 ∨ kv = 3 := by omega
        rcases hcases with rfl | rfl | rfl | rfl
        · exact absurd hk h0
        · exact absurd hk h1
        · exact absurd hk h2
        · exact hk

theorem findCrossIdx_crossDart {G : SimpleGraphFin} (P : ThracklePlanarization G)
    (x : Fin P.numCrossVerts) (k : Fin 4) :
    P.findCrossIdx x (P.crossDart x k) = k :=
  P.crossDart_inj x _ k (P.crossDart_findCrossIdx x (P.crossDart x k) (P.crossDart_vert x k))

/--
**Theorem 3 (Planarized Edge Count `|E^\times| = |E| + 2|X|`):**
For ANY finite simple graph `G` and ANY combinatorial thrackle planarization `P` of `G`,
each crossing splits two edges into 4 half-edges (adding 4 darts = 2 planarized edges), so
`|E^\times| = |E| + 2|X|` (and equivalently `|E^\times| = |E| + 2 * numCrossings G`).
-/
theorem thrackle_planar_edge_count {G : SimpleGraphFin} (P : ThracklePlanarization G) :
    P.numPlanarEdges = G.numEdges + 2 * P.numCrossVerts := by
  let N := 2 * G.numEdges + 4 * P.numCrossVerts
  -- Forward map: dart `d` ↦ slot in `Fin (2*|E| + 4*|X|)`
  let f : Fin (2 * P.numPlanarEdges) → Fin N := fun d =>
    match h : P.dartVert d with
    | Sum.inl v =>
      let eb := P.endpointDartInv d ⟨v, h⟩
      ⟨2 * eb.1.val + (if eb.2 then 1 else 0), by
        have hlt := eb.1.isLt
        cases eb.2 <;> dsimp <;> omega⟩
    | Sum.inr x =>
      let k := P.findCrossIdx x d
      ⟨2 * G.numEdges + 4 * x.val + k.val, by
        have hx := x.isLt
        have hk := k.isLt
        omega⟩
  -- Inverse map: slot in `Fin (2*|E| + 4*|X|)` ↦ dart `d`
  let g : Fin N → Fin (2 * P.numPlanarEdges) := fun z =>
    if hz : z.val < 2 * G.numEdges then
      P.endpointDart ⟨z.val / 2, by omega⟩ (decide (z.val % 2 = 1))
    else
      let rem := z.val - 2 * G.numEdges
      P.crossDart ⟨rem / 4, by omega⟩ ⟨rem % 4, Nat.mod_lt _ (by decide)⟩
  have h2eq : 2 * P.numPlanarEdges = N := by
    apply fin_bijective_eq f g
    · intro d
      dsimp only [f, g]
      split
      · rename_i v hv
        have hlt : 2 * (P.endpointDartInv d ⟨v, hv⟩).1.val +
            (if (P.endpointDartInv d ⟨v, hv⟩).2 = true then 1 else 0) < 2 * G.numEdges := by
          have := (P.endpointDartInv d ⟨v, hv⟩).1.isLt
          cases (P.endpointDartInv d ⟨v, hv⟩).2 <;> dsimp <;> omega
        simp only [hlt, ↓reduceDIte]
        have hdiv : (⟨(2 * (P.endpointDartInv d ⟨v, hv⟩).1.val +
            (if (P.endpointDartInv d ⟨v, hv⟩).2 = true then 1 else 0)) / 2, by omega⟩ :
            Fin G.numEdges) = (P.endpointDartInv d ⟨v, hv⟩).1 := by
          apply Fin.ext
          dsimp only
          cases (P.endpointDartInv d ⟨v, hv⟩).2 <;> dsimp <;> omega
        have hmod : decide ((2 * (P.endpointDartInv d ⟨v, hv⟩).1.val +
            (if (P.endpointDartInv d ⟨v, hv⟩).2 = true then 1 else 0)) % 2 = 1) =
            (P.endpointDartInv d ⟨v, hv⟩).2 := by
          cases (P.endpointDartInv d ⟨v, hv⟩).2 <;> simp <;> omega
        rw [hdiv, hmod]
        exact P.endpointDart_right_inv d ⟨v, hv⟩
      · rename_i x hx
        have hnot : ¬(2 * G.numEdges + 4 * x.val + (P.findCrossIdx x d).val < 2 * G.numEdges) := by
          omega
        simp only [hnot, ↓reduceDIte]
        have hx' : (⟨(2 * G.numEdges + 4 * x.val + (P.findCrossIdx x d).val - 2 * G.numEdges) / 4,
            by omega⟩ : Fin P.numCrossVerts) = x := by
          apply Fin.ext; dsimp only; have hk := (P.findCrossIdx x d).isLt; omega
        have hk' : (⟨(2 * G.numEdges + 4 * x.val + (P.findCrossIdx x d).val - 2 * G.numEdges) % 4,
            Nat.mod_lt _ (by decide)⟩ : Fin 4) = P.findCrossIdx x d := by
          apply Fin.ext; dsimp only; have hk := (P.findCrossIdx x d).isLt; omega
        rw [hx', hk']
        exact P.crossDart_findCrossIdx x d hx
    · intro z
      by_cases hz : z.val < 2 * G.numEdges
      · have hgz : g z = P.endpointDart ⟨z.val / 2, by omega⟩ (decide (z.val % 2 = 1)) := by
          simp only [g, hz, ↓reduceDIte]
        rw [hgz]
        dsimp only [f]
        split
        · rename_i v hv
          apply Fin.ext
          dsimp only
          rw [P.endpointDart_left_inv ⟨z.val / 2, by omega⟩ (decide (z.val % 2 = 1))]
          dsimp only
          by_cases hodd : z.val % 2 = 1 <;> simp [hodd] <;> omega
        · rename_i x hx
          rw [P.endpointDart_vert] at hx
          cases hx
      · have hgz : g z = P.crossDart ⟨(z.val - 2 * G.numEdges) / 4, by omega⟩
            ⟨(z.val - 2 * G.numEdges) % 4, Nat.mod_lt _ (by decide)⟩ := by
          simp only [g, hz, ↓reduceDIte]
        rw [hgz]
        dsimp only [f]
        split
        · rename_i v hv
          rw [P.crossDart_vert] at hv
          cases hv
        · rename_i x hx
          rw [P.crossDart_vert] at hx
          have hxeq : (⟨(z.val - 2 * G.numEdges) / 4, by omega⟩ : Fin P.numCrossVerts) = x :=
            Sum.inr.inj hx
          subst hxeq
          have hidx := P.findCrossIdx_crossDart ⟨(z.val - 2 * G.numEdges) / 4, by omega⟩
            ⟨(z.val - 2 * G.numEdges) % 4, Nat.mod_lt _ (by decide)⟩
          apply Fin.ext
          dsimp only
          rw [hidx]
          dsimp only
          omega
  omega

theorem thrackle_planar_edge_count_eq {G : SimpleGraphFin} (P : ThracklePlanarization G) :
    P.numPlanarEdges = G.numEdges + 2 * G.numCrossings := by
  rw [P.thrackle_planar_edge_count, P.thrackle_crossing_count]

/--
**Theorem 4 (Forced Face Count Under Euler Planarity `χ = V^\times - E^\times + F^\times = 2`):**
For ANY finite simple graph `G` and ANY combinatorial thrackle planarization `P` of `G`,
if `F` faces realize spherical planarity `V^\times - E^\times + F = 2`, then:
- in `Int`: `(F : Int) = 2 + G.numEdges + P.numCrossVerts - G.numVerts`
- in `Nat`: `F = 2 + G.numEdges + G.numCrossings - G.numVerts`
  (and `G.numVerts ≤ 2 + G.numEdges + G.numCrossings`).
-/
theorem thrackle_euler_forced_faces {G : SimpleGraphFin} (P : ThracklePlanarization G)
    (F : Nat)
    (hEuler : (P.numPlanarVerts : Int) - (P.numPlanarEdges : Int) + (F : Int) = 2) :
    (F : Int) = 2 + (G.numEdges : Int) + (P.numCrossVerts : Int) - (G.numVerts : Int) ∧
    F = 2 + G.numEdges + G.numCrossings - G.numVerts := by
  have hV := P.thrackle_planar_vertex_count
  have hE := P.thrackle_planar_edge_count
  have hX := P.thrackle_crossing_count
  omega

end ThracklePlanarization

/-! ## 5. Instantiation & Exact Planarization Parameters for $\mathrm{DB}(6,6,6)$ and $C_6$ -/

/-- Fast kernel-verified bridge: `(l.filter p).length` equals a tail-recursive `foldl` counter. -/
theorem filter_length_eq_foldl {α : Type} (p : α → Bool) (l : List α) (init : Nat) :
    l.foldl (fun acc x => if p x then acc + 1 else acc) init = init + (l.filter p).length := by
  induction l generalizing init with
  | nil => simp
  | cons x xs ih =>
    cases hpx : p x <;> simp [List.foldl, List.filter, hpx, ih] <;> omega

/-- Exact endpoint function of $\mathrm{DB}(6,6,6)$ directly backed by `db666Edges` from `ThrackleGraph.lean`. -/
def db666Endpoints (e : Fin 18) : Fin 17 × Fin 17 :=
  let (a, b) := db666Edges[e.val]!
  (⟨a % 17, Nat.mod_lt _ (by decide)⟩, ⟨b % 17, Nat.mod_lt _ (by decide)⟩)

private theorem db666_no_loops_aux :
    (List.finRange 18).all (fun e => decide ((db666Endpoints e).1 ≠ (db666Endpoints e).2)) = true := by
  decide

private theorem db666_no_parallel_aux :
    (List.finRange 18).all (fun e1 =>
      (List.finRange 18).all (fun e2 =>
        if e1 == e2 then true
        else decide (
          ¬((db666Endpoints e1).1 = (db666Endpoints e2).1 ∧
            (db666Endpoints e1).2 = (db666Endpoints e2).2) ∧
          ¬((db666Endpoints e1).1 = (db666Endpoints e2).2 ∧
            (db666Endpoints e1).2 = (db666Endpoints e2).1)))) = true := by
  decide

/-- $\mathrm{DB}(6,6,6)$ instantiated as a general `SimpleGraphFin` (`17` vertices, `18` edges). -/
def db666SimpleGraph : SimpleGraphFin where
  numVerts    := 17
  numEdges    := 18
  endpoints   := db666Endpoints
  no_loops    := fun e => of_decide_eq_true (forall_fin_of_all _ db666_no_loops_aux e)
  no_parallel := fun e1 e2 hne => by
    have h1 := forall_fin_of_all _ db666_no_parallel_aux e1
    have h2 := forall_fin_of_all _ h1 e2
    have hbeq : (e1 == e2) = false := beq_false_of_ne hne
    rw [hbeq] at h2
    exact of_decide_eq_true h2

private theorem db666_matches_aux :
    (List.finRange 18).all (fun e =>
      decide (((db666SimpleGraph.endpoints e).1.val, (db666SimpleGraph.endpoints e).2.val) =
        db666Edges[e.val]!)) = true ∧
    (List.finRange 18).all (fun e1 =>
      (List.finRange 18).all (fun e2 =>
        decide (db666SimpleGraph.edgesAdj e1 e2 = db666EdgesAdj e1.val e2.val))) = true ∧
    (List.finRange 18).all (fun e1 =>
      (List.finRange 18).all (fun e2 =>
        decide (db666SimpleGraph.mustCross e1 e2 = db666MustCross e1.val e2.val))) = true := by
  decide

/--
**Theorem 5 (Exact Correspondence of `db666SimpleGraph` with `ThrackleGraph.lean`):**
Every endpoint, adjacency bit `edgesAdj`, and mandatory-crossing bit `mustCross` of
`db666SimpleGraph` agrees bit-for-bit with `db666Edges`, `db666EdgesAdj`, and `db666MustCross`.
-/
theorem db666SimpleGraph_matches_ThrackleGraph :
    (∀ e : Fin 18,
      ((db666SimpleGraph.endpoints e).1.val, (db666SimpleGraph.endpoints e).2.val) = db666Edges[e.val]!) ∧
    (∀ e1 e2 : Fin 18, db666SimpleGraph.edgesAdj e1 e2 = db666EdgesAdj e1.val e2.val) ∧
    (∀ e1 e2 : Fin 18, db666SimpleGraph.mustCross e1 e2 = db666MustCross e1.val e2.val) := by
  refine ⟨?_, ?_, ?_⟩
  · intro e
    exact of_decide_eq_true (forall_fin_of_all _ db666_matches_aux.1 e)
  · intro e1 e2
    exact of_decide_eq_true (forall_fin_of_all _ (forall_fin_of_all _ db666_matches_aux.2.1 e1) e2)
  · intro e1 e2
    exact of_decide_eq_true (forall_fin_of_all _ (forall_fin_of_all _ db666_matches_aux.2.2 e1) e2)

/-- Bridge `SimpleGraphFin.allEdgePairs` filter length to a `Nat` nested `foldl` over `List.range`. -/
private theorem foldl_add_shift {α : Type} (f : α → Nat) (l : List α) (init : Nat) :
    l.foldl (fun acc x => acc + f x) init = init + l.foldl (fun acc x => acc + f x) 0 := by
  induction l generalizing init with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl]
    rw [ih (init + f x), ih (0 + f x)]
    omega

private theorem length_flatMap_eq_foldl {α β : Type} (g : α → List β) (l : List α) :
    (l.flatMap g).length = l.foldl (fun acc x => acc + (g x).length) 0 := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.flatMap_cons, List.length_append, List.foldl, Nat.zero_add]
    rw [foldl_add_shift, ih]

private theorem finRange_map_val (n : Nat) :
    (List.finRange n).map Fin.val = List.range n := by
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp

private theorem foldl_map_eq {α β γ : Type} (f : α → β) (g : γ → β → γ) (l : List α) (init : γ) :
    (l.map f).foldl g init = l.foldl (fun acc x => g acc (f x)) init := by
  induction l generalizing init with
  | nil => rfl
  | cons x xs ih => simp [List.map, List.foldl, ih]

/-- General bridge: count pairs in `G.allEdgePairs` via a `Nat` predicate matching `p`. -/
theorem SimpleGraphFin.count_allEdgePairs_filter_eq
    (G : SimpleGraphFin) (p : Fin G.numEdges → Fin G.numEdges → Bool)
    (q : Nat → Nat → Bool)
    (hpq : ∀ e1 e2 : Fin G.numEdges, p e1 e2 = q e1.val e2.val) :
    (G.allEdgePairs.filter fun pr => p pr.1 pr.2).length =
      (List.range G.numEdges).foldl (fun acc1 e1 =>
        acc1 + (List.range G.numEdges).foldl (fun acc2 e2 =>
          if e1 < e2 && q e1 e2 then acc2 + 1 else acc2) 0) 0 := by
  unfold SimpleGraphFin.allEdgePairs
  rw [List.filter_flatMap, length_flatMap_eq_foldl]
  rw [← finRange_map_val G.numEdges, foldl_map_eq]
  congr 1
  funext acc1 e1
  congr 1
  rw [List.filter_map, List.length_map, List.filter_filter]
  dsimp only [Function.comp]
  have hfilt : ((List.finRange G.numEdges).filter fun e2 =>
      (p e1 e2 && decide (e1.val < e2.val))) =
      ((List.finRange G.numEdges).filter fun e2 =>
      (decide (e1.val < e2.val) && q e1.val e2.val)) := by
    apply List.filter_congr
    intro e2 _
    rw [hpq e1 e2, Bool.and_comm]
  rw [hfilt]
  have h1 := filter_length_eq_foldl (fun e2 : Fin G.numEdges => decide (e1.val < e2.val) && q e1.val e2.val)
    (List.finRange G.numEdges) 0
  rw [Nat.zero_add] at h1
  rw [← h1, foldl_map_eq]

/--
**Theorem 6 (Kernel-Verified Graph & Crossing Counts for $\mathrm{DB}(6,6,6)$):**
Directly reuses `db666_thrackle_crossing_counts` from `ThrackleGraph.lean` via the general
pair-count bridge:
- `|V| = 17`, `|E| = 18`
- Total unordered edge pairs `= 153`, adjacent pairs `= 21`, mandatory crossings `|X| = 132`.
-/
theorem db666_simpleGraph_counts :
    db666SimpleGraph.numVerts = 17 ∧
    db666SimpleGraph.numEdges = 18 ∧
    db666SimpleGraph.allEdgePairs.length = 153 ∧
    db666SimpleGraph.numAdjPairs = 21 ∧
    db666SimpleGraph.numCrossings = 132 := by
  have hAdj : db666SimpleGraph.numAdjPairs = countEdgePairs db666EdgesAdj := by
    unfold SimpleGraphFin.numAdjPairs SimpleGraphFin.adjPairList countEdgePairs
    exact db666SimpleGraph.count_allEdgePairs_filter_eq
      db666SimpleGraph.edgesAdj db666EdgesAdj db666SimpleGraph_matches_ThrackleGraph.2.1
  have hCross : db666SimpleGraph.numCrossings = countEdgePairs db666MustCross := by
    unfold SimpleGraphFin.numCrossings SimpleGraphFin.crossingList countEdgePairs
    exact db666SimpleGraph.count_allEdgePairs_filter_eq
      db666SimpleGraph.mustCross db666MustCross db666SimpleGraph_matches_ThrackleGraph.2.2
  have hAdj21 : db666SimpleGraph.numAdjPairs = 21 := by
    rw [hAdj, db666_thrackle_crossing_counts.2.1]
  have hCross132 : db666SimpleGraph.numCrossings = 132 := by
    rw [hCross, db666_thrackle_crossing_counts.2.2.1]
  have hTot : db666SimpleGraph.allEdgePairs.length = 153 := by
    rw [db666SimpleGraph.total_edge_pairs_eq_adj_plus_crossings, hAdj21, hCross132]
  exact ⟨rfl, rfl, hTot, hAdj21, hCross132⟩

/--
**Theorem 7 (Exact Forced Planarization Parameters for ANY Thrackle of $\mathrm{DB}(6,6,6)$):**
For any combinatorial thrackle planarization `P` of `db666SimpleGraph` with Euler planarity
`χ = V^\times - E^\times + F^\times = 2`:
- `|V| = 17`, `|E| = 18`, `|X| = 132`
- `|V^\times| = 149`
- `|E^\times| = 282` (`564` darts)
- Forced `|F^\times| = 135`.
-/
theorem db666_thrackle_planarization_params
    (P : ThracklePlanarization db666SimpleGraph)
    (F : Nat)
    (hEuler : (P.numPlanarVerts : Int) - (P.numPlanarEdges : Int) + (F : Int) = 2) :
    db666SimpleGraph.numVerts = 17 ∧
    db666SimpleGraph.numEdges = 18 ∧
    P.numCrossVerts = 132 ∧
    P.numPlanarVerts = 149 ∧
    P.numPlanarEdges = 282 ∧
    F = 135 := by
  have hX : P.numCrossVerts = 132 := by
    rw [P.thrackle_crossing_count, db666_simpleGraph_counts.2.2.2.2]
  have hV : P.numPlanarVerts = 149 := by
    rw [P.thrackle_planar_vertex_count, hX]; rfl
  have hE : P.numPlanarEdges = 282 := by
    rw [P.thrackle_planar_edge_count, hX]; rfl
  have hF : F = 135 := by
    have := (P.thrackle_euler_forced_faces F hEuler).2
    rw [db666_simpleGraph_counts.2.2.2.2] at this
    exact this
  exact ⟨rfl, rfl, hX, hV, hE, hF⟩

/-! ### 5.2 The 6-Cycle Subgraph $C_6$ (`edges 0..5` of $\mathrm{DB}(6,6,6)$) -/

/-- Exact endpoint function of the 6-cycle subgraph $C_6$ (`db666Edges[0..5]`). -/
def c6Endpoints (e : Fin 6) : Fin 6 × Fin 6 :=
  let (a, b) := db666Edges[e.val]!
  (⟨a % 6, Nat.mod_lt _ (by decide)⟩, ⟨b % 6, Nat.mod_lt _ (by decide)⟩)

private theorem c6_no_loops_aux :
    (List.finRange 6).all (fun e => decide ((c6Endpoints e).1 ≠ (c6Endpoints e).2)) = true := by
  decide

private theorem c6_no_parallel_aux :
    (List.finRange 6).all (fun e1 =>
      (List.finRange 6).all (fun e2 =>
        if e1 == e2 then true
        else decide (
          ¬((c6Endpoints e1).1 = (c6Endpoints e2).1 ∧
            (c6Endpoints e1).2 = (c6Endpoints e2).2) ∧
          ¬((c6Endpoints e1).1 = (c6Endpoints e2).2 ∧
            (c6Endpoints e1).2 = (c6Endpoints e2).1)))) = true := by
  decide

/-- The 6-cycle subgraph $C_6$ instantiated as a general `SimpleGraphFin` (`6` vertices, `6` edges). -/
def c6SimpleGraph : SimpleGraphFin where
  numVerts    := 6
  numEdges    := 6
  endpoints   := c6Endpoints
  no_loops    := fun e => of_decide_eq_true (forall_fin_of_all _ c6_no_loops_aux e)
  no_parallel := fun e1 e2 hne => by
    have h1 := forall_fin_of_all _ c6_no_parallel_aux e1
    have h2 := forall_fin_of_all _ h1 e2
    have hbeq : (e1 == e2) = false := beq_false_of_ne hne
    rw [hbeq] at h2
    exact of_decide_eq_true h2

private theorem c6_matches_aux :
    (List.finRange 6).all (fun e =>
      decide (((c6SimpleGraph.endpoints e).1.val, (c6SimpleGraph.endpoints e).2.val) =
        db666Edges[e.val]!)) = true ∧
    (List.finRange 6).all (fun e1 =>
      (List.finRange 6).all (fun e2 =>
        decide (c6SimpleGraph.edgesAdj e1 e2 = db666EdgesAdj e1.val e2.val))) = true ∧
    (List.finRange 6).all (fun e1 =>
      (List.finRange 6).all (fun e2 =>
        decide (c6SimpleGraph.mustCross e1 e2 = db666MustCross e1.val e2.val))) = true := by
  decide

/--
**Theorem 8 ($C_6$ Matches the First 6 Edges of $\mathrm{DB}(6,6,6)$):**
`c6SimpleGraph` is the exact induced subgraph on vertices `0..5` and edges `0..5` of `db666Edges`.
-/
theorem c6SimpleGraph_matches_db666_C1 :
    (∀ e : Fin 6,
      ((c6SimpleGraph.endpoints e).1.val, (c6SimpleGraph.endpoints e).2.val) = db666Edges[e.val]!) ∧
    (∀ e1 e2 : Fin 6, c6SimpleGraph.edgesAdj e1 e2 = db666EdgesAdj e1.val e2.val) ∧
    (∀ e1 e2 : Fin 6, c6SimpleGraph.mustCross e1 e2 = db666MustCross e1.val e2.val) := by
  refine ⟨?_, ?_, ?_⟩
  · intro e
    exact of_decide_eq_true (forall_fin_of_all _ c6_matches_aux.1 e)
  · intro e1 e2
    exact of_decide_eq_true (forall_fin_of_all _ (forall_fin_of_all _ c6_matches_aux.2.1 e1) e2)
  · intro e1 e2
    exact of_decide_eq_true (forall_fin_of_all _ (forall_fin_of_all _ c6_matches_aux.2.2 e1) e2)

/--
**Theorem 9 (Kernel-Verified Graph & Crossing Counts for $C_6$):**
- `|V| = 6`, `|E| = 6`
- Total unordered edge pairs `= 15`, adjacent pairs `= 6`, mandatory crossings `|X| = 9`.
-/
theorem c6_simpleGraph_counts :
    c6SimpleGraph.numVerts = 6 ∧
    c6SimpleGraph.numEdges = 6 ∧
    c6SimpleGraph.allEdgePairs.length = 15 ∧
    c6SimpleGraph.numAdjPairs = 6 ∧
    c6SimpleGraph.numCrossings = 9 := by
  have hAdj : c6SimpleGraph.numAdjPairs = 6 := by
    unfold SimpleGraphFin.numAdjPairs SimpleGraphFin.adjPairList
    rw [c6SimpleGraph.count_allEdgePairs_filter_eq
      c6SimpleGraph.edgesAdj db666EdgesAdj c6SimpleGraph_matches_db666_C1.2.1]
    decide
  have hCross : c6SimpleGraph.numCrossings = 9 := by
    unfold SimpleGraphFin.numCrossings SimpleGraphFin.crossingList
    rw [c6SimpleGraph.count_allEdgePairs_filter_eq
      c6SimpleGraph.mustCross db666MustCross c6SimpleGraph_matches_db666_C1.2.2]
    decide
  have hTot : c6SimpleGraph.allEdgePairs.length = 15 := by
    rw [c6SimpleGraph.total_edge_pairs_eq_adj_plus_crossings, hAdj, hCross]
  exact ⟨rfl, rfl, hTot, hAdj, hCross⟩

/--
**Theorem 10 (Exact Forced Planarization Parameters for ANY Thrackle of $C_6$):**
For any combinatorial thrackle planarization `P` of `c6SimpleGraph` with Euler planarity
`χ = V^\times - E^\times + F^\times = 2`:
- `|V| = 6`, `|E| = 6`, `|X| = 9`
- `|V^\times| = 15`
- `|E^\times| = 24` (`48` darts)
- Forced `|F^\times| = 11`.
-/
theorem c6_thrackle_planarization_params
    (P : ThracklePlanarization c6SimpleGraph)
    (F : Nat)
    (hEuler : (P.numPlanarVerts : Int) - (P.numPlanarEdges : Int) + (F : Int) = 2) :
    c6SimpleGraph.numVerts = 6 ∧
    c6SimpleGraph.numEdges = 6 ∧
    P.numCrossVerts = 9 ∧
    P.numPlanarVerts = 15 ∧
    P.numPlanarEdges = 24 ∧
    F = 11 := by
  have hX : P.numCrossVerts = 9 := by
    rw [P.thrackle_crossing_count, c6_simpleGraph_counts.2.2.2.2]
  have hV : P.numPlanarVerts = 15 := by
    rw [P.thrackle_planar_vertex_count, hX]; rfl
  have hE : P.numPlanarEdges = 24 := by
    rw [P.thrackle_planar_edge_count, hX]; rfl
  have hF : F = 11 := by
    have := (P.thrackle_euler_forced_faces F hEuler).2
    rw [c6_simpleGraph_counts.2.2.2.2] at this
    exact this
  exact ⟨rfl, rfl, hX, hV, hE, hF⟩

end Db666

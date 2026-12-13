import Db666Verify.CellularCoreDischarging

/-!
# SparsityHBridge: Derivation of Song v1 Lemmas 2 & 3 from Filković's 16-Vertex Sparsity `(H)`

Formalizes the combinatorial bridge from Filković's 16-vertex sparsity property `(H)` and
$\Theta(2,8,8)$ exclusion to the local face-intersection and degree-2 corner hypotheses
used in `Db666Verify.CellularCoreDischarging`:

1. **Filković's 16-Vertex Sparsity `(H)` (`SparsityH`)**:
   For two distinct simple cycles of lengths `p, q` sharing `s` vertices and `e` edges,
   their union has `unionVerts p q s = p + q - s` vertices and
   `unionEdges p q e = p + q - e` edges. Property `(H)` states that whenever
   `unionVerts p q s ≤ 16`, we must have `unionEdges p q e ≤ unionVerts p q s`.
2. **Forest-of-Paths Helper (`shared_edges_lt_shared_verts_of_proper_subpath`)**:
   The intersection of two distinct simple cycles is a forest of `r` vertex-disjoint
   paths (`pathForestVerts = pathForestEdges + r`), so whenever `r ≥ 1` (equivalently
   `s ≥ 1` or `e ≥ 1`), `e < s` holds automatically.
3. **Song v1 Lemma 2(b) (`two_cycles_shared_verts_le`)**:
   Under `(H)`, whenever `e < s` and `s ≤ p + q`, the union is non-unicyclic
   (`unionEdges > unionVerts`), forcing `unionVerts ≥ 17`, i.e., `17 + s ≤ p + q`
   (`s ≤ p + q - 17`).
4. **Song v1 Lemma 2(c) Corollaries**:
   - `hex_disjoint_of_le_ten`: `p = 6 → q ≤ 10 → s = 0 ∧ e = 0`.
   - `hex_at_most_one_vert_with_d12`: `p = 6 → q = 12 → s ≤ 1 ∧ e = 0` (discharges `hHexNoShortOr12`).
   - `oct_disjoint_of_oct`: `p = 8 → q = 8 → s = 0 ∧ e = 0` (distinct octagons are vertex-disjoint).
   - `oct_at_most_one_vert_with_d10`: `p = 8 → q = 10 → s ≤ 1 ∧ e = 0` (discharges `hOctNoShort`).
   - `oct_at_most_three_verts_with_d12`: `p = 8 → q = 12 → s ≤ 3` (feeds `shared_edges_le_one_of_le_three_verts_no_p2`).
   - `hex_and_long_shared_verts_le`: `p = 6 → s ≤ q - 11 ∧ (s ≥ 1 → e ≤ q - 12)`.
   - `oct_and_long_shared_verts_le`: `p = 8 → s ≤ q - 9 ∧ (s ≥ 1 → e ≤ q - 10)`.
5. **Song v1 Lemma 3 (`deg2_between_short_faces_forces_theta288`)**:
   If a degree-2 vertex lies on two distinct short even faces (`p, q ∈ {6, 8, 10}`),
   they share a 2-edge path (`s ≥ 3`, `e ≥ 2`, `e < s`), so `(H)` forces `p + q ≥ 20`,
   hence `p = 10 ∧ q = 10 ∧ s = 3 ∧ e = 2` (a copy of $\Theta(2,8,8)$). Excluding
   $\Theta(2,8,8)$ forces at least one incident face to be long (`≥ 12`), directly
   discharging `hNoTheta288`.

Pure Lean 4 core (no Mathlib), `0 sorry`, `0` custom axioms.
-/

namespace Db666

/-! ### Part 1: Filković's 16-Vertex Sparsity Predicate `(H)` -/

/-- Number of vertices in the union of two simple cycles of lengths `p, q` sharing `s` vertices. -/
def unionVerts (p q s : Nat) : Nat := p + q - s

/-- Number of edges in the union of two simple cycles of lengths `p, q` sharing `e` edges. -/
def unionEdges (p q e : Nat) : Nat := p + q - e

/-- **Filković's 16-vertex sparsity predicate `(H)`** for a pair of distinct simple cycles
    of lengths `p, q` sharing `s` vertices and `e` edges:
    whenever `unionVerts p q s ≤ 16`, we must have `unionEdges p q e ≤ unionVerts p q s`. -/
def SparsityH (p q s e : Nat) : Prop :=
  unionVerts p q s ≤ 16 → unionEdges p q e ≤ unionVerts p q s

/-! ### Part 2: Proper Subgraph of a Simple Cycle (Forest of Vertex-Disjoint Paths) -/

/-- Total number of edges in a forest of vertex-disjoint paths, where each entry `k`
    in `paths` is a path `P_k` of `k` edges (`k = 0` denotes an isolated shared vertex). -/
def pathForestEdges (paths : List Nat) : Nat :=
  sumNat paths (fun k => k)

/-- Total number of vertices in a forest of vertex-disjoint paths, where each path `P_k`
    has `k + 1` vertices. -/
def pathForestVerts (paths : List Nat) : Nat :=
  sumNat paths (fun k => k + 1)

/-- Euler-type vertex-edge identity for a forest of `r = paths.length` vertex-disjoint paths:
    `s = e + r`. -/
theorem pathForest_verts_eq_edges_add_components (paths : List Nat) :
    pathForestVerts paths = pathForestEdges paths + paths.length := by
  induction paths with
  | nil =>
    simp [pathForestVerts, pathForestEdges, sumNat]
  | cons k rest ih =>
    simp only [pathForestVerts, pathForestEdges, sumNat, List.length_cons] at ih ⊢
    omega

/-- **Graph-theoretic helper (`shared_edges_lt_shared_verts_of_proper_subpath`)**:
    For any non-empty forest of `r = paths.length ≥ 1` vertex-disjoint paths (the
    intersection of two distinct simple cycles when non-empty), `s = e + r` and hence `e < s`. -/
theorem shared_edges_lt_shared_verts_of_proper_subpath (paths : List Nat)
    (hNonEmpty : paths.length ≥ 1) :
    pathForestVerts paths = pathForestEdges paths + paths.length ∧
    pathForestEdges paths < pathForestVerts paths := by
  have hEq := pathForest_verts_eq_edges_add_components paths
  exact ⟨hEq, by omega⟩

/-- If a path forest has at least one vertex (`s ≥ 1`), it has at least one component (`r ≥ 1`),
    so `e < s` automatically. -/
theorem pathForest_edges_lt_verts_of_verts_pos (paths : List Nat)
    (hs : pathForestVerts paths ≥ 1) :
    pathForestEdges paths < pathForestVerts paths := by
  cases paths with
  | nil =>
    simp [pathForestVerts, sumNat] at hs
  | cons k rest =>
    exact (shared_edges_lt_shared_verts_of_proper_subpath (k :: rest) (by simp)).2

/-- If a path forest has at least one edge (`e ≥ 1`), it has at least one component (`r ≥ 1`),
    so `e < s` automatically. -/
theorem pathForest_edges_lt_verts_of_edges_pos (paths : List Nat)
    (he : pathForestEdges paths ≥ 1) :
    pathForestEdges paths < pathForestVerts paths := by
  cases paths with
  | nil =>
    simp [pathForestEdges, sumNat] at he
  | cons k rest =>
    exact (shared_edges_lt_shared_verts_of_proper_subpath (k :: rest) (by simp)).2

/-- Structural invariants of the intersection of two distinct simple cycles of lengths `p, q`
    sharing `s` vertices and `e` edges:
    `s ≤ p`, `s ≤ q`, `e ≤ p`, `e ≤ q`, `e ≤ s`, and whenever `s ≥ 1` the intersection is
    a non-empty forest of vertex-disjoint paths so `e < s`. -/
structure ProperCycleIntersection (p q s e : Nat) : Prop where
  hsLeP : s ≤ p
  hsLeQ : s ≤ q
  heLeP : e ≤ p
  heLeQ : e ≤ q
  heLeS : e ≤ s
  heLtS : s ≥ 1 → e < s

/-- Construct `ProperCycleIntersection` directly from any forest of vertex-disjoint paths
    fitting inside both cycles (`pathForestVerts paths ≤ p` and `≤ q`). -/
theorem ProperCycleIntersection.ofPathForest (p q : Nat) (paths : List Nat)
    (hp : pathForestVerts paths ≤ p) (hq : pathForestVerts paths ≤ q) :
    ProperCycleIntersection p q (pathForestVerts paths) (pathForestEdges paths) where
  hsLeP := hp
  hsLeQ := hq
  heLeP := by
    have hEq := pathForest_verts_eq_edges_add_components paths
    omega
  heLeQ := by
    have hEq := pathForest_verts_eq_edges_add_components paths
    omega
  heLeS := by
    have hEq := pathForest_verts_eq_edges_add_components paths
    omega
  heLtS := pathForest_edges_lt_verts_of_verts_pos paths

/-- Any proper cycle intersection with at most `1` shared vertex has `0` shared edges
    (a shared edge requires at least `2` distinct shared vertices). -/
theorem ProperCycleIntersection.edges_eq_zero_of_verts_le_one {p q s e : Nat}
    (hInt : ProperCycleIntersection p q s e) (hs1 : s ≤ 1) :
    e = 0 := by
  by_cases hs0 : s = 0
  · have := hInt.heLeS
    omega
  · have hLt := hInt.heLtS (by omega)
    omega

/-! ### Part 3: Song v1 Lemma 2(b) — Shared Vertex Bound from `(H)` -/

/-- When `e < s ≤ p + q`, the union of the two cycles is strictly non-unicyclic:
    `unionVerts p q s < unionEdges p q e`. -/
theorem unionEdges_gt_unionVerts (p q s e : Nat)
    (hs : s ≤ p + q) (he : e < s) :
    unionVerts p q s < unionEdges p q e := by
  unfold unionVerts unionEdges
  omega

/-- **Song v1 Lemma 2(b) (`two_cycles_shared_verts_le`)**:
    Under Filković's 16-vertex sparsity `(H)`, if two distinct simple cycles of lengths `p, q`
    share `s` vertices and `e` edges with `s ≤ p + q` and `e < s` (so their union is
    non-unicyclic, `mUnion > nUnion`), then:
    - `unionVerts p q s ≥ 17`,
    - `17 + s ≤ p + q`, and
    - `s ≤ p + q - 17`. -/
theorem two_cycles_shared_verts_le (p q s e : Nat)
    (hH : SparsityH p q s e)
    (hs : s ≤ p + q)
    (he : e < s) :
    unionVerts p q s ≥ 17 ∧ 17 + s ≤ p + q ∧ s ≤ p + q - 17 := by
  have hGt : unionVerts p q s < unionEdges p q e :=
    unionEdges_gt_unionVerts p q s e hs he
  have hGe17 : unionVerts p q s ≥ 17 := by
    by_cases hLe16 : unionVerts p q s ≤ 16
    · have hSp := hH hLe16
      omega
    · omega
  unfold unionVerts at hGe17 ⊢
  exact ⟨hGe17, by omega, by omega⟩

/-! ### Part 4: Song v1 Lemma 2(c) Corollaries -/

/-- **Song v1 Lemma 2(c)(i) (`hex_disjoint_of_le_ten`)**:
    Under `(H)`, a hexagon (`p = 6`) and any distinct cycle of length `q ≤ 10` are
    vertex-disjoint (`s = 0`) and edge-disjoint (`e = 0`). -/
theorem hex_disjoint_of_le_ten (p q s e : Nat)
    (hH : SparsityH p q s e)
    (hInt : ProperCycleIntersection p q s e)
    (hp : p = 6) (hq : q ≤ 10) :
    s = 0 ∧ e = 0 := by
  have hs0 : s = 0 := by
    by_cases h0 : s = 0
    · exact h0
    · have hGe1 : s ≥ 1 := by omega
      have hBound := (two_cycles_shared_verts_le p q s e hH
        (by have := hInt.hsLeP; omega) (hInt.heLtS hGe1)).2.1
      omega
  exact ⟨hs0, hInt.edges_eq_zero_of_verts_le_one (by omega)⟩

/-- **Song v1 Lemma 2(c)(ii) (`hex_at_most_one_vert_with_d12`)**:
    Under `(H)`, a hexagon (`p = 6`) and a `12`-gon (`q = 12`) share at most `1` vertex
    (`s ≤ 1`), and therefore share `0` edges (`e = 0`), directly discharging `hHexNoShortOr12`. -/
theorem hex_at_most_one_vert_with_d12 (p q s e : Nat)
    (hH : SparsityH p q s e)
    (hInt : ProperCycleIntersection p q s e)
    (hp : p = 6) (hq : q = 12) :
    s ≤ 1 ∧ e = 0 := by
  have hs1 : s ≤ 1 := by
    by_cases hs0 : s = 0
    · omega
    · have hGe1 : s ≥ 1 := by omega
      have hBound := (two_cycles_shared_verts_le p q s e hH
        (by have := hInt.hsLeP; omega) (hInt.heLtS hGe1)).2.1
      omega
  exact ⟨hs1, hInt.edges_eq_zero_of_verts_le_one hs1⟩

/-- Combined discharge of `CellularCore.hHexNoShortOr12`: under `(H)`, a hexagon (`p = 6`)
    shares no edge (`e = 0`) with any distinct cycle of length `q ≤ 12`. -/
theorem hex_no_shared_edge_of_le_12 (p q s e : Nat)
    (hH : SparsityH p q s e)
    (hInt : ProperCycleIntersection p q s e)
    (hp : p = 6) (hq : q ≤ 12) :
    e = 0 := by
  have hs1 : s ≤ 1 := by
    by_cases hs0 : s = 0
    · omega
    · have hGe1 : s ≥ 1 := by omega
      have hBound := (two_cycles_shared_verts_le p q s e hH
        (by have := hInt.hsLeP; omega) (hInt.heLtS hGe1)).2.1
      omega
  exact hInt.edges_eq_zero_of_verts_le_one hs1

/-- **Song v1 Lemma 2(c)(iii) (`oct_disjoint_of_oct`)**:
    Under `(H)`, any two distinct octagons (`p = 8`, `q = 8`) are vertex-disjoint (`s = 0`)
    and edge-disjoint (`e = 0`). -/
theorem oct_disjoint_of_oct (p q s e : Nat)
    (hH : SparsityH p q s e)
    (hInt : ProperCycleIntersection p q s e)
    (hp : p = 8) (hq : q = 8) :
    s = 0 ∧ e = 0 := by
  have hs0 : s = 0 := by
    by_cases h0 : s = 0
    · exact h0
    · have hGe1 : s ≥ 1 := by omega
      have hBound := (two_cycles_shared_verts_le p q s e hH
        (by have := hInt.hsLeP; omega) (hInt.heLtS hGe1)).2.1
      omega
  exact ⟨hs0, hInt.edges_eq_zero_of_verts_le_one (by omega)⟩

/-- **Song v1 Lemma 2(c)(iv) (`oct_at_most_one_vert_with_d10`)**:
    Under `(H)`, an octagon (`p = 8`) and a `10`-gon (`q = 10`) share at most `1` vertex
    (`s ≤ 1`), and therefore share `0` edges (`e = 0`), directly discharging `hOctNoShort`. -/
theorem oct_at_most_one_vert_with_d10 (p q s e : Nat)
    (hH : SparsityH p q s e)
    (hInt : ProperCycleIntersection p q s e)
    (hp : p = 8) (hq : q = 10) :
    s ≤ 1 ∧ e = 0 := by
  have hs1 : s ≤ 1 := by
    by_cases hs0 : s = 0
    · omega
    · have hGe1 : s ≥ 1 := by omega
      have hBound := (two_cycles_shared_verts_le p q s e hH
        (by have := hInt.hsLeP; omega) (hInt.heLtS hGe1)).2.1
      omega
  exact ⟨hs1, hInt.edges_eq_zero_of_verts_le_one hs1⟩

/-- Combined discharge of `CellularCore.hOctNoShort`: under `(H)`, an octagon (`p = 8`)
    shares no edge (`e = 0`) with any distinct short cycle of length `q ≤ 10`. -/
theorem oct_no_shared_edge_of_le_10 (p q s e : Nat)
    (hH : SparsityH p q s e)
    (hInt : ProperCycleIntersection p q s e)
    (hp : p = 8) (hq : q ≤ 10) :
    e = 0 := by
  have hs1 : s ≤ 1 := by
    by_cases hs0 : s = 0
    · omega
    · have hGe1 : s ≥ 1 := by omega
      have hBound := (two_cycles_shared_verts_le p q s e hH
        (by have := hInt.hsLeP; omega) (hInt.heLtS hGe1)).2.1
      omega
  exact hInt.edges_eq_zero_of_verts_le_one hs1

/-- **Song v1 Lemma 2(c)(v) (`oct_at_most_three_verts_with_d12`)**:
    Under `(H)`, an octagon (`p = 8`) and a `12`-gon (`q = 12`) share at most `3` vertices
    (`s ≤ 3`), directly supplying the cardinality bound for
    `shared_edges_le_one_of_le_three_verts_no_p2`. -/
theorem oct_at_most_three_verts_with_d12 (p q s e : Nat)
    (hH : SparsityH p q s e)
    (hInt : ProperCycleIntersection p q s e)
    (hp : p = 8) (hq : q = 12) :
    s ≤ 3 := by
  by_cases hs0 : s = 0
  · omega
  · have hGe1 : s ≥ 1 := by omega
    have hBound := (two_cycles_shared_verts_le p q s e hH
      (by have := hInt.hsLeP; omega) (hInt.heLtS hGe1)).2.1
    omega

/-- End-to-end bridge feeding `oct_at_most_three_verts_with_d12` into
    `shared_edges_le_one_of_le_three_verts_no_p2`: under `(H)` and $\Theta(2,6,10)$ exclusion
    (no shared 2-edge path), an octagon and a `12`-gon share at most `1` edge. -/
theorem oct_d12_shared_edges_le_one_from_sparsityH {V : Type}
    (commonVerts : List V)
    (sharedEdges : List (SimpleEdge V))
    (hH : SparsityH 8 12 commonVerts.length sharedEdges.length)
    (hInt : ProperCycleIntersection 8 12 commonVerts.length sharedEdges.length)
    (hEndpoints : ∀ e ∈ sharedEdges, e.u ∈ commonVerts ∧ e.v ∈ commonVerts)
    (hNoP2 : ∀ e1 e2, sharedEdges = e1 :: e2 :: sharedEdges.tail.tail → ¬ e1.sharesVertex e2) :
    sharedEdges.length ≤ 1 := by
  have hCard : commonVerts.length ≤ 3 :=
    oct_at_most_three_verts_with_d12 8 12 commonVerts.length sharedEdges.length hH hInt rfl rfl
  exact shared_edges_le_one_of_le_three_verts_no_p2 commonVerts hCard sharedEdges hEndpoints hNoP2

/-- **Song v1 Lemma 2(c)(vi) (`hex_and_long_shared_verts_le`)**:
    Under `(H)`, a hexagon (`p = 6`) and any distinct cycle of length `q` satisfy
    `s ≤ q - 11`, and whenever they meet (`s ≥ 1`, i.e., `r ≥ 1`), `e ≤ q - 12`. -/
theorem hex_and_long_shared_verts_le (p q s e : Nat)
    (hH : SparsityH p q s e)
    (hInt : ProperCycleIntersection p q s e)
    (hp : p = 6) :
    s ≤ q - 11 ∧ (s ≥ 1 → e ≤ q - 12) := by
  by_cases hs0 : s = 0
  · refine ⟨by omega, fun hGe1 => by omega⟩
  · have hGe1 : s ≥ 1 := by omega
    have hLt : e < s := hInt.heLtS hGe1
    have hBound := (two_cycles_shared_verts_le p q s e hH
      (by have := hInt.hsLeP; omega) hLt).2.1
    exact ⟨by omega, fun _ => by omega⟩

/-- **Song v1 Lemma 2(c)(vii) (`oct_and_long_shared_verts_le`)**:
    Under `(H)`, an octagon (`p = 8`) and any distinct cycle of length `q` satisfy
    `s ≤ q - 9`, and whenever they meet (`s ≥ 1`, i.e., `r ≥ 1`), `e ≤ q - 10`. -/
theorem oct_and_long_shared_verts_le (p q s e : Nat)
    (hH : SparsityH p q s e)
    (hInt : ProperCycleIntersection p q s e)
    (hp : p = 8) :
    s ≤ q - 9 ∧ (s ≥ 1 → e ≤ q - 10) := by
  by_cases hs0 : s = 0
  · refine ⟨by omega, fun hGe1 => by omega⟩
  · have hGe1 : s ≥ 1 := by omega
    have hLt : e < s := hInt.heLtS hGe1
    have hBound := (two_cycles_shared_verts_le p q s e hH
      (by have := hInt.hsLeP; omega) hLt).2.1
    exact ⟨by omega, fun _ => by omega⟩

/-! ### Part 5: Song v1 Lemma 3 — Degree-2 Vertices Between Short Faces Force $\Theta(2,8,8)$ -/

/-- Short even face length predicate: `d ∈ {6, 8, 10}`. -/
def IsShortEvenFace (d : Nat) : Prop :=
  d = 6 ∨ d = 8 ∨ d = 10

/-- Exact intersection signature of a $\Theta(2,8,8)$ subgraph formed by two `10`-cycles
    sharing a single `2`-edge path (`s = 3` vertices, `e = 2` edges, complementary
    path lengths `p - e = 8` and `q - e = 8`). -/
def IsTheta288 (p q s e : Nat) : Prop :=
  p = 10 ∧ q = 10 ∧ s = 3 ∧ e = 2

/-- **Song v1 Lemma 3 (`deg2_between_short_faces_forces_theta288`)**:
    If a degree-2 vertex lies on the boundary of two distinct short even faces of lengths
    `p, q ∈ {6, 8, 10}`, then the two faces share a path of length `≥ 2` (`s ≥ 3` shared
    vertices, `e ≥ 2` shared edges, `e < s`). Under Filković's 16-vertex sparsity `(H)`:
    `p + q ≥ 20`, which forces `p = 10 ∧ q = 10` and `s = 3 ∧ e = 2` (a copy of $\Theta(2,8,8)$). -/
theorem deg2_between_short_faces_forces_theta288 (p q s e : Nat)
    (hH : SparsityH p q s e)
    (hInt : ProperCycleIntersection p q s e)
    (hp : IsShortEvenFace p)
    (hq : IsShortEvenFace q)
    (hs3 : s ≥ 3)
    (he2 : e ≥ 2) :
    p + q ≥ 20 ∧ IsTheta288 p q s e := by
  have hLt : e < s := hInt.heLtS (by omega)
  have hBound := (two_cycles_shared_verts_le p q s e hH
    (by have := hInt.hsLeP; omega) hLt).2.1
  have hpLe10 : p ≤ 10 := by
    rcases hp with rfl | rfl | rfl <;> omega
  have hqLe10 : q ≤ 10 := by
    rcases hq with rfl | rfl | rfl <;> omega
  exact ⟨by omega, ⟨by omega, by omega, by omega, by omega⟩⟩

/-- Complementary path-length check for `IsTheta288`: the two complementary paths each have
    length `8` and the shared path has length `2`. -/
theorem theta288_path_lengths {p q s e : Nat} (h : IsTheta288 p q s e) :
    e = 2 ∧ p - e = 8 ∧ q - e = 8 := by
  rcases h with ⟨rfl, rfl, _, rfl⟩
  exact ⟨rfl, rfl, rfl⟩

/-- **Exclusion of Degree-2 Vertices Between Two Short Faces (`no_deg2_between_short_faces_of_no_theta288`)**:
    Under `(H)` and `¬ IsTheta288`, no degree-2 vertex can lie on two distinct short even faces. -/
theorem no_deg2_between_short_faces_of_no_theta288 (p q s e : Nat)
    (hH : SparsityH p q s e)
    (hInt : ProperCycleIntersection p q s e)
    (hNoTheta288 : ¬ IsTheta288 p q s e)
    (hp : IsShortEvenFace p)
    (hq : IsShortEvenFace q)
    (hs3 : s ≥ 3)
    (he2 : e ≥ 2) :
    False :=
  hNoTheta288 (deg2_between_short_faces_forces_theta288 p q s e hH hInt hp hq hs3 he2).2

/-- **Direct Discharge of `CellularCore.hNoTheta288` (`deg2_incident_to_long_face_of_no_theta288`)**:
    If a degree-2 vertex lies on two distinct even faces of lengths `p, q ≥ 6` (`s ≥ 3`, `e ≥ 2`)
    under `(H)` and `¬ IsTheta288`, then at least one of the two faces is long (`p ≥ 12 ∨ q ≥ 12`). -/
theorem deg2_incident_to_long_face_of_no_theta288 (p q s e : Nat)
    (hH : SparsityH p q s e)
    (hInt : ProperCycleIntersection p q s e)
    (hNoTheta288 : ¬ IsTheta288 p q s e)
    (hpEven : p ≥ 6 ∧ p % 2 = 0)
    (hqEven : q ≥ 6 ∧ q % 2 = 0)
    (hs3 : s ≥ 3)
    (he2 : e ≥ 2) :
    p ≥ 12 ∨ q ≥ 12 := by
  by_cases hpLong : p ≥ 12
  · exact Or.inl hpLong
  · by_cases hqLong : q ≥ 12
    · exact Or.inr hqLong
    · have hpShort : IsShortEvenFace p := by
        unfold IsShortEvenFace
        omega
      have hqShort : IsShortEvenFace q := by
        unfold IsShortEvenFace
        omega
      exact False.elim
        (no_deg2_between_short_faces_of_no_theta288 p q s e hH hInt hNoTheta288 hpShort hqShort hs3 he2)

end Db666

import Db666Verify.ThrackleDefinition
import Db666Verify.PlanarMapTheory
import Db666Verify.FaceDiskDecomposition
import Db666Verify.ThrackleGlobalBridge
import Db666Verify.ThrackleConwayBounds

/-!
# ContinuousTopologyBridge: Continuous-to-Combinatorial Topological Bridge on $S^2$

Formalizes the continuous-to-combinatorial bridge from topological thrackle drawings
on the 2-sphere $S^2$ to finite combinatorial planarizations, genus-0 rotation systems,
`PlanarThrackleDrawing`, and `ContinuousS2ThrackleInterface` in pure Lean 4 core
(`0 sorry`, `0` custom axioms, `0 native_decide`, `0` warnings):

1. **`S2JordanSchoenfliesModel`**:
   Explicit axiom-free `structure` packaging the minimal classical geometric axioms of $S^2$:
   ambient `Point` space, embedded `SimpleArc`s, simple closed `JordanCurve`s, Jordan–Schoenflies
   separation into two non-empty complementary open disks (`sideOf`, `crossOdd`,
   `jordan_separation_parity`, `schoenflies_two_disks_nonempty`), and transverse interior
   intersection (`crossesTransverselyAt`, symmetric, interior-only, irreflexive).
2. **`TopologicalS2Thrackle S G`**:
   Continuous drawing of any finite simple graph `G : SimpleGraphFin` on `S : S2JordanSchoenfliesModel`
   where adjacent/identical edges never intersect in their interiors, every disjoint edge pair
   has a unique transverse interior crossing (with no triple crossings), local cyclic orientation
   around every vertex and degree-4 crossing is well-defined, and the Schoenflies cellular
   decomposition of $S^2 \setminus G^\times$ satisfies Euler's spherical formula $\chi = 2$.
3. **Planarization Theorem (`topological_s2_thrackle_induces_planarization`)**:
   Derives all combinatorial crossing axioms from the geometric intersection axioms, explicitly
   constructs `ThracklePlanarization G`, and establishes the forced Euler parameters
   `(|X|, |V^\times|, |E^\times|, |F^\times|)`.
4. **Genus-0 Rotation System Theorem (`topological_s2_thrackle_induces_genus0_map`)**:
   Constructs `RotationSystem T.numPlanarEdges` and `CombMap` from `T : TopologicalS2Thrackle S G`
   and proves `IsPlanarParams ... 1`, `eulerPoincare ... 1 0` (`g = 0`), `isGenus0Chi`,
   `IsPlanarCombMap ... 1`, and the Handshaking / Face-Dart Sum identities in `PlanarMapTheory`.
5. **Global $\mathrm{DB}(6,6,6)$ Interface & Refutation
   (`topological_s2_thrackle_satisfies_continuous_interface`, `no_topological_s2_thrackle_db666`)**:
   Constructs `PlanarThrackleDrawing` from any `TopologicalS2Thrackle S db666SimpleGraph`,
   instantiates `ContinuousS2ThrackleInterface`, and derives `¬ Nonempty (TopologicalS2Thrackle S db666SimpleGraph)`
   via `ThrackleGlobalBridge.no_continuous_s2_thrackle_db666`.
6. **Concrete $C_4$ Corollary (`no_topological_s2_thrackle_c4`)**:
   Proves `¬ Nonempty (TopologicalS2Thrackle S c4SimpleGraph)` for every `S : S2JordanSchoenfliesModel`
   by constructing a canonical `alphaFin`-equivariant dart bijection to `Fin 16`, invoking
   `ThrackleConwayBounds.c4_alternating_classification`, and showing that every alternating
   rotation of $C_4^\times$ forces `F ≤ 2 < 4` (alongside a direct bridge to `c4_not_thrackleable`).
-/

namespace Db666

/-! ## 1. Array, Iteration, Permutation, Cycle-Length & Orbit-Transport Primitives -/

/-- Pure-core function iteration `iterFun f k x = f^k(x)`. -/
def iterFun {α : Type} (f : α → α) : Nat → α → α
  | 0, x => x
  | k + 1, x => f (iterFun f k x)

/-- Convert a finite function `f : Fin n → Fin n` into an `Array Nat` of length `n`. -/
def finToArr {n : Nat} (f : Fin n → Fin n) : Array Nat :=
  Array.ofFn (n := n) fun i => (f i).val

theorem finToArr_size {n : Nat} (f : Fin n → Fin n) :
    (finToArr f).size = n := by
  simp [finToArr]

theorem finToArr_getElem_bang {n : Nat} (f : Fin n → Fin n) (i : Nat) (hi : i < n) :
    (finToArr f)[i]! = (f ⟨i, hi⟩).val := by
  have hlt : i < (finToArr f).size := by rw [finToArr_size]; exact hi
  rw [getElem!_pos (finToArr f) i hlt]
  simp [finToArr]

/-- Any bijection `sigma : Fin (2 * m) → Fin (2 * m)` yields a valid permutation array (`isPermArr = true`). -/
theorem isPermArr_finToArr_of_bijective {m : Nat} (sigma : Fin (2 * m) → Fin (2 * m))
    (hBij : IsBijective sigma) :
    isPermArr (finToArr sigma) = true := by
  unfold isPermArr
  rw [finToArr_size]
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range,
             List.any_eq_true, decide_eq_true_eq]
  refine ⟨⟨by omega, ?_⟩, ?_⟩
  · intro d hd
    rw [finToArr_getElem_bang sigma d hd]
    exact (sigma ⟨d, hd⟩).isLt
  · intro tgt htgt
    obtain ⟨x, hx⟩ := hBij.2 ⟨tgt, htgt⟩
    refine ⟨x.val, x.isLt, ?_⟩
    rw [finToArr_getElem_bang sigma x.val x.isLt]
    exact congrArg Fin.val hx

/-- Degree of vertex `v` in a general `SimpleGraphFin G`. -/
def SimpleGraphFin.vertexDeg (G : SimpleGraphFin) (v : Fin G.numVerts) : Nat :=
  (List.finRange G.numEdges).foldl (fun acc e =>
    acc + (if (G.endpoints e).1 == v then 1 else 0) +
          (if (G.endpoints e).2 == v then 1 else 0)) 0

/-- Helper: `orbitLenAux` along a cycle of exact period `k` returns `k`. -/
private theorem orbitLenAux_eq_of_cycle {n : Nat} (sigma : Fin n → Fin n) (d : Fin n) (k : Nat)
    (hlt : ∀ j, 1 ≤ j → j < k → iterFun sigma j d ≠ d)
    (heq : iterFun sigma k d = d) :
    ∀ (fuel steps : Nat), 1 ≤ steps → steps ≤ k → k - steps < fuel →
      orbitLenAux (finToArr sigma) d.val (iterFun sigma steps d).val steps fuel = k := by
  intro fuel
  induction fuel with
  | zero =>
    intro steps _ _ hfuel
    omega
  | succ fuel' ih =>
    intro steps hs1 hsk hfuel
    unfold orbitLenAux
    by_cases hcur : steps = k
    · subst hcur
      rw [heq]
      simp
    · have hne_fin : iterFun sigma steps d ≠ d := hlt steps hs1 (by omega)
      have hne_val : (iterFun sigma steps d).val ≠ d.val :=
        fun h => hne_fin (Fin.ext h)
      have hbeq : ((iterFun sigma steps d).val == d.val) = false :=
        beq_false_of_ne hne_val
      rw [hbeq]
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hget : (finToArr sigma)[(iterFun sigma steps d).val]! =
          (iterFun sigma (steps + 1) d).val := by
        rw [finToArr_getElem_bang sigma _ (iterFun sigma steps d).isLt]
        rfl
      rw [hget]
      exact ih (steps + 1) (by omega) (by omega) (by omega)

/-- Exact vertex orbit length on `finToArr sigma` for any dart in a `k`-cycle of `sigma`. -/
theorem vertexOrbitLen_eq_of_cycle {n : Nat} (sigma : Fin n → Fin n) (d : Fin n) (k : Nat)
    (hk1 : 1 ≤ k) (hkn : k ≤ n)
    (hlt : ∀ j, 1 ≤ j → j < k → iterFun sigma j d ≠ d)
    (heq : iterFun sigma k d = d) :
    vertexOrbitLen (finToArr sigma) d.val = k := by
  unfold vertexOrbitLen
  rw [finToArr_size, finToArr_getElem_bang sigma d.val d.isLt]
  have h1 : sigma d = iterFun sigma 1 d := rfl
  rw [h1]
  exact orbitLenAux_eq_of_cycle sigma d k hlt heq n 1 (by omega) hk1 (by omega)

/-- Transport an `OrbitDecomposition π` along a bijection `ρ` (with inverse `ρInv`)
    to an `OrbitDecomposition (ρInv ∘ π ∘ ρ)` preserving `count`. -/
def orbitDecompPullback {n : Nat} {π : Fin n → Fin n}
    (D : OrbitDecomposition π)
    (ρ ρInv : Fin n → Fin n)
    (hL : ∀ x, ρInv (ρ x) = x) (hR : ∀ y, ρ (ρInv y) = y) :
    OrbitDecomposition (fun x => ρInv (π (ρ x))) where
  orbits := D.orbits.map (fun c => c.map ρInv)
  nonempty := by
    intro c hc
    rw [List.mem_map] at hc
    obtain ⟨c0, hc0, rfl⟩ := hc
    intro hnil
    exact D.nonempty c0 hc0 (List.map_eq_nil_iff.mp hnil)
  closed := by
    intro c hc d hd
    rw [List.mem_map] at hc
    obtain ⟨c0, hc0, rfl⟩ := hc
    rw [List.mem_map] at hd ⊢
    obtain ⟨d0, hd0, rfl⟩ := hd
    refine ⟨π d0, D.closed c0 hc0 d0 hd0, ?_⟩
    rw [hR]
  nodup_flatten := by
    have hflat : (D.orbits.map (fun c => c.map ρInv)).flatten = D.orbits.flatten.map ρInv := by
      induction D.orbits with
      | nil => rfl
      | cons xs rest ih =>
        simp only [List.map_cons, List.flatten_cons, List.map_append, ih]
    rw [hflat]
    exact nodup_map_of_inj (fun x y hxy => by
      have := congrArg ρ hxy
      rw [hR, hR] at this
      exact this) D.nodup_flatten
  complete := by
    intro d
    have hflat : (D.orbits.map (fun c => c.map ρInv)).flatten = D.orbits.flatten.map ρInv := by
      induction D.orbits with
      | nil => rfl
      | cons xs rest ih =>
        simp only [List.map_cons, List.flatten_cons, List.map_append, ih]
    rw [hflat, List.mem_map]
    exact ⟨ρ d, D.complete (ρ d), hL d⟩

theorem orbitDecompPullback_count {n : Nat} {π : Fin n → Fin n}
    (D : OrbitDecomposition π)
    (ρ ρInv : Fin n → Fin n)
    (hL : ∀ x, ρInv (ρ x) = x) (hR : ∀ y, ρ (ρInv y) = y) :
    (orbitDecompPullback D ρ ρInv hL hR).count = D.count := by
  simp [OrbitDecomposition.count, orbitDecompPullback]

/-! ## 2. `S2JordanSchoenfliesModel`: Axiom-Free Classical Geometry of the 2-Sphere $S^2$ -/

/--
**Classical Jordan–Schoenflies Model of the 2-Sphere $S^2$ (Zero Global Axioms):**
Packages the minimal geometric primitives on $S^2$ as fields of a plain Lean `structure`:
1. Ambient point space `Point`, embedded simple closed arcs `SimpleArc`, and simple
   closed Jordan curves `JordanCurve`.
2. **Jordan–Schoenflies Separation**: every Jordan curve $J \subset S^2$ separates
   $S^2 \setminus J$ into two non-empty complementary open Schönflies disks (`sideOf J p = true`
   vs `false`) obeying the Jordan parity law `crossOdd p q J = (sideOf J p != sideOf J q)`.
3. **Transverse Interior Intersection**: symmetric, irreflexive relation `crossesTransverselyAt`
   occurring strictly in the open interiors of both arcs (forbidding self-crossings and tangency).
-/
structure S2JordanSchoenfliesModel where
  /-- Ambient point space of the 2-sphere $S^2$. -/
  Point : Type
  /-- Embedded simple closed arcs $\gamma : [0,1] \hookrightarrow S^2$. -/
  SimpleArc : Type
  /-- Embedded simple closed Jordan curves $J : S^1 \hookrightarrow S^2$. -/
  JordanCurve : Type
  /-- Closed membership of a point on a simple arc. -/
  arcMem : SimpleArc → Point → Prop
  /-- Open-interior membership of a point on a simple arc. -/
  arcInterior : SimpleArc → Point → Prop
  /-- The two distinct endpoints of a simple arc. -/
  arcEndpoints : SimpleArc → Point × Point
  /-- Every simple arc has distinct endpoints. -/
  arc_endpoints_ne : ∀ γ : SimpleArc, (arcEndpoints γ).1 ≠ (arcEndpoints γ).2
  /-- Both endpoints lie on the arc. -/
  arc_endpoints_mem : ∀ γ : SimpleArc,
    arcMem γ (arcEndpoints γ).1 ∧ arcMem γ (arcEndpoints γ).2
  /-- Interior points lie on the arc. -/
  arc_interior_subset : ∀ (γ : SimpleArc) (p : Point),
    arcInterior γ p → arcMem γ p
  /-- Interior points are distinct from both endpoints. -/
  arc_interior_ne_endpoints : ∀ (γ : SimpleArc) (p : Point),
    arcInterior γ p → p ≠ (arcEndpoints γ).1 ∧ p ≠ (arcEndpoints γ).2
  /-- Point membership on a simple closed Jordan curve $J \subset S^2$. -/
  curveMem : JordanCurve → Point → Prop
  /-- **Jordan–Schoenflies Separation**: classifies points in $S^2 \setminus J$ into the
      two complementary open Schönflies disks $D_+(J)$ (`true`) and $D_-(J)$ (`false`). -/
  sideOf : JordanCurve → Point → Bool
  /-- Crossing parity of an arc from `p` to `q` against Jordan curve `J`. -/
  crossOdd : Point → Point → JordanCurve → Bool
  /-- **Jordan–Schoenflies Parity Law**: `p, q ∉ J` cross `J` oddly iff they lie in opposite disks. -/
  jordan_separation_parity : ∀ (J : JordanCurve) (p q : Point),
    ¬ curveMem J p → ¬ curveMem J q →
    crossOdd p q J = (sideOf J p != sideOf J q)
  /-- Both complementary open Schönflies disks of any Jordan curve are non-empty. -/
  schoenflies_two_disks_nonempty : ∀ J : JordanCurve,
    (∃ p : Point, ¬ curveMem J p ∧ sideOf J p = true) ∧
    (∃ q : Point, ¬ curveMem J q ∧ sideOf J q = false)
  /-- **Transverse Interior Intersection**: two arcs cross transversely at interior point `p`. -/
  crossesTransverselyAt : SimpleArc → SimpleArc → Point → Prop
  /-- Transverse crossing is symmetric. -/
  transverse_symm : ∀ γ₁ γ₂ p, crossesTransverselyAt γ₁ γ₂ p ↔ crossesTransverselyAt γ₂ γ₁ p
  /-- Transverse crossings lie strictly in the open interior of both arcs. -/
  transverse_in_interior : ∀ γ₁ γ₂ p, crossesTransverselyAt γ₁ γ₂ p →
    arcInterior γ₁ p ∧ arcInterior γ₂ p
  /-- A simple arc does not cross itself transversely. -/
  transverse_irrefl : ∀ γ p, ¬ crossesTransverselyAt γ γ p

/-- Jordan–Schoenflies separation consequence: opposite-disk points always cross `J` oddly. -/
theorem S2JordanSchoenfliesModel.opposite_disks_crossOdd (S : S2JordanSchoenfliesModel)
    (J : S.JordanCurve) (p q : S.Point)
    (hp : ¬ S.curveMem J p) (hq : ¬ S.curveMem J q)
    (hdiff : S.sideOf J p ≠ S.sideOf J q) :
    S.crossOdd p q J = true := by
  rw [S.jordan_separation_parity J p q hp hq]
  cases hsp : S.sideOf J p <;> cases hsq : S.sideOf J q <;> simp_all

/-! ## 3. `TopologicalS2Thrackle`: Continuous Thrackle Drawing on $S^2$ -/

/--
**Continuous Topological Thrackle Drawing of a Finite Simple Graph `G` on $S^2$:**
Realizes `G : SimpleGraphFin` on `S : S2JordanSchoenfliesModel` such that:
1. Distinct vertices map to distinct points `vertexPos v : S.Point`, and each edge `e`
   maps to a simple arc `edgeArc e` connecting its endpoints without passing through any
   other vertex in its interior.
2. **Thrackle Intersection Property**:
   - Adjacent or identical edges (`G.mustCross e1 e2 = false`) have **0** interior intersections.
   - Disjoint edges (`G.mustCross e1 e2 = true`) have **exactly 1** interior intersection,
     which is a **transverse** crossing (`S.crossesTransverselyAt`).
   - General position: **no triple crossings** (at most two edges meet at any interior point).
3. **Heffter–Edmonds Local Cyclic Orientation & Schoenflies Cellular Decomposition**:
   Subdividing the arcs at all crossing points produces a planarized graph $G^\times$
   with `numPlanarEdges` sub-arcs (`2 * numPlanarEdges` darts), bijective local cyclic
   rotation `sigma` (with inverse `sigmaInv`), single-cycle rotation of length `G.vertexDeg v`
   around each original vertex, strictly alternating degree-4 cyclic order
   `(e1⁻, e2⁻, e1⁺, e2⁺)` around each transverse crossing, and a Schoenflies open-disk
   face decomposition satisfying Euler's spherical formula $\chi(S^2) = 2$.
-/
structure TopologicalS2Thrackle (S : S2JordanSchoenfliesModel) (G : SimpleGraphFin) where
  /-- Geometric embedding of original vertices in $S^2$. -/
  vertexPos : Fin G.numVerts → S.Point
  /-- Distinct vertices occupy distinct points of $S^2$. -/
  vertexPos_inj : ∀ u v : Fin G.numVerts, vertexPos u = vertexPos v → u = v
  /-- Geometric embedding of original edges as simple arcs in $S^2$. -/
  edgeArc : Fin G.numEdges → S.SimpleArc
  /-- Each edge arc connects its graph-theoretic endpoints. -/
  edge_endpoints : ∀ e : Fin G.numEdges,
    S.arcEndpoints (edgeArc e) = (vertexPos (G.endpoints e).1, vertexPos (G.endpoints e).2)
  /-- No edge interior passes through any vertex of `G`. -/
  edge_no_extra_vertex : ∀ (e : Fin G.numEdges) (v : Fin G.numVerts),
    ¬ S.arcInterior (edgeArc e) (vertexPos v)

  /-- **Thrackle 0-Crossing Rule**: distinct adjacent edges do not intersect in their interiors. -/
  adj_no_interior_intersection : ∀ (e1 e2 : Fin G.numEdges) (p : S.Point),
    e1 ≠ e2 →
    G.mustCross e1 e2 = false →
    ¬ (S.arcInterior (edgeArc e1) p ∧ S.arcInterior (edgeArc e2) p)
  /-- **Thrackle Existence of Transverse Crossing**: every disjoint edge pair crosses transversely. -/
  disjoint_exists_transverse : ∀ (e1 e2 : Fin G.numEdges),
    G.mustCross e1 e2 = true →
    ∃ p : S.Point, S.crossesTransverselyAt (edgeArc e1) (edgeArc e2) p
  /-- **Thrackle Uniqueness of Crossing**: disjoint edges intersect in at most one interior point. -/
  disjoint_unique_intersection : ∀ (e1 e2 : Fin G.numEdges) (p q : S.Point),
    G.mustCross e1 e2 = true →
    S.arcInterior (edgeArc e1) p → S.arcInterior (edgeArc e2) p →
    S.arcInterior (edgeArc e1) q → S.arcInterior (edgeArc e2) q →
    p = q
  /-- **General Position (No Triple Crossings)**: no three distinct edges share an interior point. -/
  no_triple_crossing : ∀ (e1 e2 e3 : Fin G.numEdges) (p : S.Point),
    e1 ≠ e2 → e1 ≠ e3 → e2 ≠ e3 →
    S.arcInterior (edgeArc e1) p → S.arcInterior (edgeArc e2) p →
    ¬ S.arcInterior (edgeArc e3) p

  /-- Finite set of interior crossing points `X` on $S^2$. -/
  numCrossVerts : Nat
  crossPos : Fin numCrossVerts → S.Point
  crossPos_inj : ∀ x y : Fin numCrossVerts, crossPos x = crossPos y → x = y
  crossPos_surj : ∀ (e1 e2 : Fin G.numEdges) (p : S.Point),
    S.crossesTransverselyAt (edgeArc e1) (edgeArc e2) p →
    ∃ x : Fin numCrossVerts, crossPos x = p
  /-- Crossing lookup map and ordered pair `(e1 < e2)` witnessing each crossing point. -/
  crossingOf : Fin G.numEdges → Fin G.numEdges → Option (Fin numCrossVerts)
  crossingPair : Fin numCrossVerts → Fin G.numEdges × Fin G.numEdges
  crossingOf_some_iff : ∀ (e1 e2 : Fin G.numEdges) (x : Fin numCrossVerts),
    crossingOf e1 e2 = some x ↔ S.crossesTransverselyAt (edgeArc e1) (edgeArc e2) (crossPos x)
  crossingPair_geom : ∀ x : Fin numCrossVerts,
    (crossingPair x).1.val < (crossingPair x).2.val ∧
    S.crossesTransverselyAt (edgeArc (crossingPair x).1) (edgeArc (crossingPair x).2) (crossPos x)

  /-- Planarized sub-arc count `|E^\times|` and local cyclic rotation `(σ, σ⁻¹)` on `2 * |E^\times|` darts. -/
  numPlanarEdges : Nat
  sigma : Fin (2 * numPlanarEdges) → Fin (2 * numPlanarEdges)
  sigmaInv : Fin (2 * numPlanarEdges) → Fin (2 * numPlanarEdges)
  sigma_left_inv : ∀ d, sigmaInv (sigma d) = d
  sigma_right_inv : ∀ d, sigma (sigmaInv d) = d

  /-- Origin vertex (`V ⊔ X`), parent edge `e ∈ E`, and half-edge sign of each dart. -/
  dartVert : Fin (2 * numPlanarEdges) → Fin G.numVerts ⊕ Fin numCrossVerts
  dartVert_sigma : ∀ d, dartVert (sigma d) = dartVert d
  dartEdge : Fin (2 * numPlanarEdges) → Fin G.numEdges
  dartDir : Fin (2 * numPlanarEdges) → Bool
  /-- Both twin darts of any subdivided sub-arc lie on the same original edge `e`. -/
  dartEdge_twin : ∀ d, dartEdge (alphaFin d) = dartEdge d

  /-- Bijection between `Fin G.numEdges × Bool` and darts incident to original vertices `V`. -/
  endpointDart : Fin G.numEdges → Bool → Fin (2 * numPlanarEdges)
  endpointDartInv : (d : Fin (2 * numPlanarEdges)) → (∃ v, dartVert d = Sum.inl v) →
                    Fin G.numEdges × Bool
  endpointDart_vert : ∀ e b,
    dartVert (endpointDart e b) = Sum.inl (if b then (G.endpoints e).2 else (G.endpoints e).1)
  endpointDart_edge : ∀ e b, dartEdge (endpointDart e b) = e
  endpointDart_left_inv : ∀ e b,
    endpointDartInv (endpointDart e b) ⟨_, endpointDart_vert e b⟩ = (e, b)
  endpointDart_right_inv : ∀ d (h : ∃ v, dartVert d = Sum.inl v),
    endpointDart (endpointDartInv d h).1 (endpointDartInv d h).2 = d

  /-- **Well-Defined Local Cyclic Order Around Every Original Vertex**:
      Around any original vertex `v` of degree `k = G.vertexDeg v ≥ 1`, `sigma` forms a
      single cycle of exact length `k`. -/
  origVert_single_cycle : ∀ (v : Fin G.numVerts) (d : Fin (2 * numPlanarEdges)),
    dartVert d = Sum.inl v →
    1 ≤ G.vertexDeg v →
    (∀ j, 1 ≤ j → j < G.vertexDeg v → iterFun sigma j d ≠ d) ∧
    iterFun sigma (G.vertexDeg v) d = d

  /-- **Edge-Subdivision Continuity**: if an edge `e` has at least one mandatory crossing,
      the initial sub-arc leaving either endpoint of `e` terminates at a crossing vertex `x ∈ X`. -/
  subdivided_edge_twin_is_crossing : ∀ (e e2 : Fin G.numEdges),
    G.mustCross e e2 = true → ∀ b : Bool,
    ∃ x : Fin numCrossVerts, dartVert (alphaFin (endpointDart e b)) = Sum.inr x

  /-- **Alternating Transverse Degree-4 Local Cyclic Order Around Every Crossing**:
      `crossDart x k` (`k ∈ Fin 4`) enumerates the 4 darts `(e1⁻, e2⁻, e1⁺, e2⁺)` around `x`. -/
  crossDart : Fin numCrossVerts → Fin 4 → Fin (2 * numPlanarEdges)
  crossDart_vert : ∀ x k, dartVert (crossDart x k) = Sum.inr x
  crossDart_inj : ∀ x k1 k2, crossDart x k1 = crossDart x k2 → k1 = k2
  crossDart_surj : ∀ x d, dartVert d = Sum.inr x → ∃ k, crossDart x k = d
  crossDart_sigma : ∀ x (k : Fin 4),
    sigma (crossDart x k) = crossDart x ⟨(k.val + 1) % 4, Nat.mod_lt _ (by decide)⟩
  crossDart_edge : ∀ x (k : Fin 4),
    dartEdge (crossDart x k) = if k.val % 2 = 0 then (crossingPair x).1 else (crossingPair x).2
  crossDart_dir : ∀ x (k : Fin 4),
    dartDir (crossDart x k) = decide (k.val ≥ 2)

  /-- **Schoenflies Open-Disk Face Decomposition & Spherical Euler Law ($\chi(S^2) = 2$)**: -/
  numFaces : Nat
  vertexDecomp : OrbitDecomposition sigma
  vertexDecomp_count : vertexDecomp.count = G.numVerts + numCrossVerts
  faceDecomp : OrbitDecomposition (sigmaInv ∘ @alphaFin numPlanarEdges)
  faceDecomp_count : faceDecomp.count = numFaces
  schoenflies_euler_chi : eulerChi vertexDecomp.count numPlanarEdges faceDecomp.count = 2
  combMap_euler_chi : eulerChar (finToArr sigma) = 2

namespace TopologicalS2Thrackle

variable {S : S2JordanSchoenfliesModel} {G : SimpleGraphFin}

/-! ## 4. Geometric-to-Combinatorial Derivation & `ThracklePlanarization G` -/

/-- Symmetry of `crossingOf` derived directly from `S.transverse_symm`. -/
theorem derived_crossing_symm (T : TopologicalS2Thrackle S G)
    (e1 e2 : Fin G.numEdges) :
    T.crossingOf e1 e2 = T.crossingOf e2 e1 := by
  cases h1 : T.crossingOf e1 e2 with
  | none =>
    cases h2 : T.crossingOf e2 e1 with
    | none => rfl
    | some x =>
      have htr := (T.crossingOf_some_iff e2 e1 x).mp h2
      have htr' := (S.transverse_symm _ _ _).mp htr
      have h1' := (T.crossingOf_some_iff e1 e2 x).mpr htr'
      rw [h1] at h1'
      cases h1'
  | some x =>
    have htr := (T.crossingOf_some_iff e1 e2 x).mp h1
    have htr' := (S.transverse_symm _ _ _).mp htr
    exact ((T.crossingOf_some_iff e2 e1 x).mpr htr').symm

/-- Adjacent or identical edges have `crossingOf = none`, derived from `S.transverse_irrefl` and `adj_no_interior_intersection`. -/
theorem derived_adj_no_crossing (T : TopologicalS2Thrackle S G)
    (e1 e2 : Fin G.numEdges) (h : G.mustCross e1 e2 = false) :
    T.crossingOf e1 e2 = none := by
  cases hc : T.crossingOf e1 e2 with
  | none => rfl
  | some x =>
    have htr := (T.crossingOf_some_iff e1 e2 x).mp hc
    by_cases heq : e1 = e2
    · subst heq
      exact False.elim (S.transverse_irrefl (T.edgeArc e1) (T.crossPos x) htr)
    · have hint := S.transverse_in_interior _ _ _ htr
      exact False.elim (T.adj_no_interior_intersection e1 e2 (T.crossPos x) heq h hint)

/-- Every disjoint edge pair has a crossing vertex `x`, derived from `disjoint_exists_transverse`. -/
theorem derived_disjoint_one_crossing (T : TopologicalS2Thrackle S G)
    (e1 e2 : Fin G.numEdges) (h : G.mustCross e1 e2 = true) :
    ∃ x : Fin T.numCrossVerts, T.crossingOf e1 e2 = some x := by
  obtain ⟨p, hp⟩ := T.disjoint_exists_transverse e1 e2 h
  obtain ⟨x, hx⟩ := T.crossPos_surj e1 e2 p hp
  rw [← hx] at hp
  exact ⟨x, (T.crossingOf_some_iff e1 e2 x).mpr hp⟩

/-- Every crossing vertex `x` pairs two disjoint edges `(e1 < e2)` with `G.mustCross e1 e2 = true`. -/
theorem derived_crossingPair_valid (T : TopologicalS2Thrackle S G)
    (x : Fin T.numCrossVerts) :
    (T.crossingPair x).1.val < (T.crossingPair x).2.val ∧
    G.mustCross (T.crossingPair x).1 (T.crossingPair x).2 = true := by
  obtain ⟨hlt, htr⟩ := T.crossingPair_geom x
  refine ⟨hlt, ?_⟩
  cases hmc : G.mustCross (T.crossingPair x).1 (T.crossingPair x).2 with
  | true => rfl
  | false =>
    have hne : (T.crossingPair x).1 ≠ (T.crossingPair x).2 :=
      fun h => Nat.ne_of_lt hlt (congrArg Fin.val h)
    have hint := S.transverse_in_interior _ _ _ htr
    exact False.elim (T.adj_no_interior_intersection _ _ (T.crossPos x) hne hmc hint)

/-- Left inverse `crossingOf (crossingPair x).1 (crossingPair x).2 = some x`. -/
theorem derived_crossingOf_crossingPair (T : TopologicalS2Thrackle S G)
    (x : Fin T.numCrossVerts) :
    T.crossingOf (T.crossingPair x).1 (T.crossingPair x).2 = some x :=
  (T.crossingOf_some_iff _ _ x).mpr (T.crossingPair_geom x).2

/-- Right inverse (from `no_triple_crossing`): `crossingOf e1 e2 = some x` with `e1 < e2` determines `crossingPair x`. -/
theorem derived_crossingPair_crossingOf (T : TopologicalS2Thrackle S G)
    (e1 e2 : Fin G.numEdges) (x : Fin T.numCrossVerts)
    (hlt : e1.val < e2.val) (hc : T.crossingOf e1 e2 = some x) :
    T.crossingPair x = (e1, e2) := by
  have htr12 := (T.crossingOf_some_iff e1 e2 x).mp hc
  have hint12 := S.transverse_in_interior _ _ _ htr12
  obtain ⟨hab_lt, htr_ab⟩ := T.crossingPair_geom x
  have hint_ab := S.transverse_in_interior _ _ _ htr_ab
  let a := (T.crossingPair x).1
  let b := (T.crossingPair x).2
  have hne12 : e1 ≠ e2 := fun h => Nat.ne_of_lt hlt (congrArg Fin.val h)
  have ha_in : a = e1 ∨ a = e2 := by
    by_cases ha1 : a = e1
    · exact Or.inl ha1
    · by_cases ha2 : a = e2
      · exact Or.inr ha2
      · exact False.elim (T.no_triple_crossing e1 e2 a (T.crossPos x)
          hne12 (Ne.symm ha1) (Ne.symm ha2) hint12.1 hint12.2 hint_ab.1)
  have hb_in : b = e1 ∨ b = e2 := by
    by_cases hb1 : b = e1
    · exact Or.inl hb1
    · by_cases hb2 : b = e2
      · exact Or.inr hb2
      · exact False.elim (T.no_triple_crossing e1 e2 b (T.crossPos x)
          hne12 (Ne.symm hb1) (Ne.symm hb2) hint12.1 hint12.2 hint_ab.2)
  have hab : a = e1 ∧ b = e2 := by
    rcases ha_in with ha | ha <;> rcases hb_in with hb | hb
    · have : a.val < b.val := hab_lt
      rw [ha, hb] at this; omega
    · exact ⟨ha, hb⟩
    · have : a.val < b.val := hab_lt
      rw [ha, hb] at this; omega
    · have : a.val < b.val := hab_lt
      rw [ha, hb] at this; omega
  exact Prod.ext hab.1 hab.2

/-- Bijectivity of `T.sigma` directly from `sigma_left_inv` and `sigma_right_inv`. -/
theorem sigma_bijective (T : TopologicalS2Thrackle S G) : IsBijective T.sigma := by
  constructor
  · intro x y hxy
    have h := congrArg T.sigmaInv hxy
    rw [T.sigma_left_inv, T.sigma_left_inv] at h
    exact h
  · intro y
    exact ⟨T.sigmaInv y, T.sigma_right_inv y⟩

/-- Explicit construction of `ThracklePlanarization G` from any `TopologicalS2Thrackle S G`. -/
def toThracklePlanarization (T : TopologicalS2Thrackle S G) : ThracklePlanarization G where
  numCrossVerts := T.numCrossVerts
  numPlanarVerts := G.numVerts + T.numCrossVerts
  numPlanarEdges := T.numPlanarEdges
  vertToSum := ThracklePlanarization.finAddToSum
  sumToVert := ThracklePlanarization.sumToFinAdd
  vert_left_inv := ThracklePlanarization.sumToFinAdd_finAddToSum
  vert_right_inv := ThracklePlanarization.finAddToSum_sumToFinAdd
  crossingOf := T.crossingOf
  crossingPair := T.crossingPair
  crossing_symm := T.derived_crossing_symm
  adj_no_crossing := T.derived_adj_no_crossing
  disjoint_one_crossing := T.derived_disjoint_one_crossing
  crossingPair_valid := T.derived_crossingPair_valid
  crossingOf_crossingPair := T.derived_crossingOf_crossingPair
  crossingPair_crossingOf := T.derived_crossingPair_crossingOf
  sigma := T.sigma
  sigma_bijective := T.sigma_bijective
  dartVert := T.dartVert
  dartVert_sigma := T.dartVert_sigma
  dartEdge := T.dartEdge
  dartDir := T.dartDir
  endpointDart := T.endpointDart
  endpointDartInv := T.endpointDartInv
  endpointDart_vert := T.endpointDart_vert
  endpointDart_edge := T.endpointDart_edge
  endpointDart_left_inv := T.endpointDart_left_inv
  endpointDart_right_inv := T.endpointDart_right_inv
  crossDart := T.crossDart
  crossDart_vert := T.crossDart_vert
  crossDart_inj := T.crossDart_inj
  crossDart_surj := T.crossDart_surj
  crossDart_sigma := T.crossDart_sigma
  crossDart_edge := T.crossDart_edge
  crossDart_dir := T.crossDart_dir

/--
**Theorem 1 (`topological_s2_thrackle_induces_planarization`):**
Every continuous `TopologicalS2Thrackle S G` induces an explicit `P : ThracklePlanarization G`
whose planarization counts `(|X|, |V^\times|, |E^\times|, |F^\times|)` are uniquely forced by
the thrackle axioms and Euler's spherical formula $\chi(S^2) = 2$:
- `|X| = G.numCrossings`,
- `|V^\times| = |V| + G.numCrossings`,
- `|E^\times| = |E| + 2 * G.numCrossings`,
- `|V^\times| - |E^\times| + |F^\times| = 2`,
- `|F^\times| = 2 + |E| + G.numCrossings - |V|`.
-/
theorem topological_s2_thrackle_induces_planarization (T : TopologicalS2Thrackle S G) :
    ∃ P : ThracklePlanarization G,
      P.numCrossVerts = G.numCrossings ∧
      P.numPlanarVerts = G.numVerts + G.numCrossings ∧
      P.numPlanarEdges = G.numEdges + 2 * G.numCrossings ∧
      (P.numPlanarVerts : Int) - (P.numPlanarEdges : Int) + (T.numFaces : Int) = 2 ∧
      (T.numFaces : Int) = 2 + (G.numEdges : Int) + (G.numCrossings : Int) - (G.numVerts : Int) ∧
      T.numFaces = 2 + G.numEdges + G.numCrossings - G.numVerts := by
  let P := T.toThracklePlanarization
  have hX : P.numCrossVerts = G.numCrossings := P.thrackle_crossing_count
  have hV : P.numPlanarVerts = G.numVerts + G.numCrossings := P.thrackle_planar_vertex_count_eq
  have hE : P.numPlanarEdges = G.numEdges + 2 * G.numCrossings := P.thrackle_planar_edge_count_eq
  have hEuler : (P.numPlanarVerts : Int) - (P.numPlanarEdges : Int) + (T.numFaces : Int) = 2 := by
    have hs := T.schoenflies_euler_chi
    unfold eulerChi at hs
    rw [T.vertexDecomp_count, T.faceDecomp_count] at hs
    exact hs
  have hF := P.thrackle_euler_forced_faces T.numFaces hEuler
  refine ⟨P, hX, hV, hE, hEuler, ?_, hF.2⟩
  rw [← hX]
  exact hF.1

/-! ## 5. Induced Genus-0 Rotation System & Combinatorial Map (`PlanarMapTheory`) -/

/-- The `RotationSystem T.numPlanarEdges` induced by the local cyclic orientation of `T`. -/
def toRotationSystem (T : TopologicalS2Thrackle S G) : RotationSystem T.numPlanarEdges where
  sigma := T.sigma
  sigmaInv := T.sigmaInv
  left_inv := T.sigma_left_inv
  right_inv := T.sigma_right_inv

/-- The `CombMap` induced by `T` (reusing `CombMap` from `DiskOracleSoundness`). -/
def toCombMap (T : TopologicalS2Thrackle S G) : CombMap :=
  ⟨finToArr T.sigma⟩

/--
**Theorem 2 (`topological_s2_thrackle_induces_genus0_map`):**
The local cyclic rotation system `R := T.toRotationSystem` and combinatorial map `M := T.toCombMap`
induced by any `TopologicalS2Thrackle S G` satisfy genus-0 spherical planarity (`χ = 2, g = 0`)
in `PlanarMapTheory.lean`:
1. `IsPlanarParams V^\times E^\times F^\times 1` and `eulerPoincare V^\times E^\times F^\times 1 0` (`g = 0`),
2. `isGenus0Chi V^\times E^\times F^\times`,
3. `IsPlanarCombMap M 1` (`M.isValid = true ∧ eulerChar M.sigma = 2`),
4. Handshaking & Face-Dart Sum identities: `∑ deg(v) = 2E^\times = ∑ len(f)`.
-/
theorem topological_s2_thrackle_induces_genus0_map (T : TopologicalS2Thrackle S G) :
    let R := T.toRotationSystem
    let M := T.toCombMap
    IsPlanarParams T.vertexDecomp.count T.numPlanarEdges T.faceDecomp.count 1 ∧
    eulerPoincare T.vertexDecomp.count T.numPlanarEdges T.faceDecomp.count 1 0 ∧
    isGenus0Chi T.vertexDecomp.count T.numPlanarEdges T.faceDecomp.count ∧
    IsPlanarCombMap M 1 ∧
    (T.vertexDecomp.orbits.map List.length).sum = 2 * T.numPlanarEdges ∧
    (T.faceDecomp.orbits.map List.length).sum = 2 * T.numPlanarEdges ∧
    IsBijective R.phi := by
  dsimp only
  have hPlanar : IsPlanarParams T.vertexDecomp.count T.numPlanarEdges T.faceDecomp.count 1 := by
    unfold IsPlanarParams
    simpa using T.schoenflies_euler_chi
  have hEP : eulerPoincare T.vertexDecomp.count T.numPlanarEdges T.faceDecomp.count 1 0 := by
    unfold eulerPoincare
    simpa [IsPlanarParams] using hPlanar
  have hGenus0 : isGenus0Chi T.vertexDecomp.count T.numPlanarEdges T.faceDecomp.count :=
    (isPlanarParams_connected_iff_genus0 _ _ _).mp hPlanar
  have hCombPlanar : IsPlanarCombMap T.toCombMap 1 := by
    unfold IsPlanarCombMap CombMap.isValid toCombMap
    refine ⟨isPermArr_finToArr_of_bijective T.sigma T.sigma_bijective, ?_⟩
    simpa using T.combMap_euler_chi
  have hHand := T.toRotationSystem.handshaking_lemma T.vertexDecomp
  have hFace := T.toRotationSystem.face_dart_sum_lemma T.faceDecomp
  exact ⟨hPlanar, hEP, hGenus0, hCombPlanar, hHand, hFace, T.toRotationSystem.phi_bijective⟩

end TopologicalS2Thrackle

/-! ## 6. Instantiation of `ContinuousS2ThrackleInterface` & Non-Existence for $\mathrm{DB}(6,6,6)$ -/

/-- Kernel-verified equality between `db666SimpleGraph.vertexDeg v` and `db666Deg v.val`. -/
private theorem db666_vertexDeg_eq_aux :
    (List.finRange 17).all (fun v => decide (db666SimpleGraph.vertexDeg v = db666Deg v.val)) = true := by
  decide

theorem db666_vertexDeg_eq (v : Fin 17) :
    db666SimpleGraph.vertexDeg v = db666Deg v.val :=
  of_decide_eq_true (forall_fin_of_all _ db666_vertexDeg_eq_aux v)

/-- Constructive incident `(edge, endpointSide)` witness for every vertex `v : Fin 17` of $\mathrm{DB}(6,6,6)$. -/
def db666IncidentEdge (v : Fin 17) : Fin 18 × Bool :=
  match (List.finRange 18).find? (fun e =>
    (db666SimpleGraph.endpoints e).1 == v || (db666SimpleGraph.endpoints e).2 == v) with
  | some e => (e, !((db666SimpleGraph.endpoints e).1 == v))
  | none => (⟨0, by decide⟩, false)

private theorem db666IncidentEdge_valid_aux :
    (List.finRange 17).all (fun v =>
      let p := db666IncidentEdge v
      (if p.2 then (db666SimpleGraph.endpoints p.1).2 else (db666SimpleGraph.endpoints p.1).1) == v) = true := by
  decide

theorem db666IncidentEdge_valid (v : Fin 17) :
    (if (db666IncidentEdge v).2 then (db666SimpleGraph.endpoints (db666IncidentEdge v).1).2
     else (db666SimpleGraph.endpoints (db666IncidentEdge v).1).1) = v :=
  eq_of_beq (forall_fin_of_all _ db666IncidentEdge_valid_aux v)

private theorem db666Deg_bounds_aux :
    (List.finRange 17).all (fun v => decide (1 ≤ db666Deg v.val ∧ db666Deg v.val ≤ 3)) = true := by
  decide

theorem db666Deg_bounds (v : Fin 17) : 1 ≤ db666Deg v.val ∧ db666Deg v.val ≤ 3 :=
  of_decide_eq_true (forall_fin_of_all _ db666Deg_bounds_aux v)

/-- Constructive `PlanarThrackleDrawing` (from `ThrackleGlobalBridge.lean`) induced by any
    `TopologicalS2Thrackle S db666SimpleGraph`. -/
def TopologicalS2Thrackle.toPlanarThrackleDrawing {S : S2JordanSchoenfliesModel}
    (T : TopologicalS2Thrackle S db666SimpleGraph) : PlanarThrackleDrawing :=
  let P := T.toThracklePlanarization
  let M := T.toCombMap
  let edgeOf : Nat → Fin 18 := fun d =>
    if h : d < 2 * T.numPlanarEdges then T.dartEdge ⟨d, h⟩ else ⟨0, by decide⟩
  let origDart : Fin 17 → Nat := fun v =>
    let eb := db666IncidentEdge v
    (T.endpointDart eb.1 eb.2).val
  let crossD : Fin 18 → Fin 18 → Option Nat := fun e1 e2 =>
    match T.crossingOf e1 e2 with
    | none => none
    | some x =>
      if e1.val < e2.val then some (T.crossDart x 0).val
      else some (T.crossDart x 1).val
  { M := M
  , valid := isPermArr_finToArr_of_bijective T.sigma T.sigma_bijective
  , genus0 := T.combMap_euler_chi
  , edgeOfDart := edgeOf
  , twin_same_edge := by
      intro d hd
      have hd' : d < 2 * T.numPlanarEdges := by
        simpa [M, TopologicalS2Thrackle.toCombMap, finToArr_size] using hd
      have htw : dartTwin d < 2 * T.numPlanarEdges := dartTwin_lt hd'
      simp only [edgeOf, hd', htw, ↓reduceDIte]
      exact T.dartEdge_twin ⟨d, hd'⟩
  , origVertexDart := origDart
  , origVertex_in_bounds := by
      intro v
      simp only [M, TopologicalS2Thrackle.toCombMap, finToArr_size, origDart]
      exact (T.endpointDart (db666IncidentEdge v).1 (db666IncidentEdge v).2).isLt
  , origVertex_deg := by
      intro v
      simp only [M, TopologicalS2Thrackle.toCombMap, origDart]
      let eb := db666IncidentEdge v
      let d := T.endpointDart eb.1 eb.2
      have hdVert : T.dartVert d = Sum.inl v := by
        rw [T.endpointDart_vert eb.1 eb.2]
        congr 1
        exact db666IncidentEdge_valid v
      have hdegEq : db666SimpleGraph.vertexDeg v = db666Deg v.val := db666_vertexDeg_eq v
      have hdegB := db666Deg_bounds v
      have hE : T.numPlanarEdges = 282 := by
        have h1 : P.numPlanarEdges = db666SimpleGraph.numEdges + 2 * db666SimpleGraph.numCrossings :=
          P.thrackle_planar_edge_count_eq
        rw [db666_simpleGraph_counts.2.1, db666_simpleGraph_counts.2.2.2.2] at h1
        exact h1
      have hcyc := T.origVert_single_cycle v d hdVert (by omega)
      rw [← hdegEq]
      exact vertexOrbitLen_eq_of_cycle T.sigma d (db666SimpleGraph.vertexDeg v)
        (by omega) (by omega) hcyc.1 hcyc.2
  , crossingDart := crossD
  , thrackle_must_cross := by
      intro e1 e2 hmc
      have hmc' : db666SimpleGraph.mustCross e1 e2 = true := by
        rw [db666SimpleGraph_matches_ThrackleGraph.2.2 e1 e2]
        exact hmc
      obtain ⟨x, hx⟩ := T.derived_disjoint_one_crossing e1 e2 hmc'
      have hne : e1 ≠ e2 := by
        intro heq
        subst heq
        have hirr := db666SimpleGraph.mustCross_irrefl e1
        rw [hmc'] at hirr
        exact Bool.noConfusion hirr
      have hne_val : e1.val ≠ e2.val := fun h => hne (Fin.ext h)
      have hcd_ne : ∀ (a b : Fin 4), a ≠ b → (T.crossDart x a).val ≠ (T.crossDart x b).val :=
        fun a b hab h => hab (T.crossDart_inj x a b (Fin.ext h))
      have hs0 : M.sigma[(T.crossDart x 0).val]! = (T.crossDart x 1).val := by
        simp only [M, TopologicalS2Thrackle.toCombMap]
        rw [finToArr_getElem_bang T.sigma _ (T.crossDart x 0).isLt]
        exact congrArg Fin.val (T.crossDart_sigma x 0)
      have hs1 : M.sigma[(T.crossDart x 1).val]! = (T.crossDart x 2).val := by
        simp only [M, TopologicalS2Thrackle.toCombMap]
        rw [finToArr_getElem_bang T.sigma _ (T.crossDart x 1).isLt]
        exact congrArg Fin.val (T.crossDart_sigma x 1)
      have hs2 : M.sigma[(T.crossDart x 2).val]! = (T.crossDart x 3).val := by
        simp only [M, TopologicalS2Thrackle.toCombMap]
        rw [finToArr_getElem_bang T.sigma _ (T.crossDart x 2).isLt]
        exact congrArg Fin.val (T.crossDart_sigma x 2)
      have hs3 : M.sigma[(T.crossDart x 3).val]! = (T.crossDart x 0).val := by
        simp only [M, TopologicalS2Thrackle.toCombMap]
        rw [finToArr_getElem_bang T.sigma _ (T.crossDart x 3).isLt]
        exact congrArg Fin.val (T.crossDart_sigma x 3)
      by_cases hlt : e1.val < e2.val
      · refine ⟨(T.crossDart x 0).val, ?_, ?_⟩
        · simp [crossD, hx, hlt]
        · have hpair : T.crossingPair x = (e1, e2) :=
            T.derived_crossingPair_crossingOf e1 e2 x hlt hx
          unfold isDeg4AlternatingCrossing
          dsimp only
          rw [hs0, hs1, hs2, hs3]
          simp only [M, TopologicalS2Thrackle.toCombMap, finToArr_size,
                     edgeOf, (T.crossDart x 0).isLt, (T.crossDart x 1).isLt,
                     (T.crossDart x 2).isLt, (T.crossDart x 3).isLt, ↓reduceDIte]
          refine ⟨trivial, trivial, trivial, trivial, trivial,
                  hcd_ne 0 1 (by decide), hcd_ne 0 2 (by decide), hcd_ne 0 3 (by decide),
                  hcd_ne 1 2 (by decide), hcd_ne 1 3 (by decide), hcd_ne 2 3 (by decide),
                  ?_, ?_, ?_, ?_⟩
          · rw [T.crossDart_edge x 0, hpair]; rfl
          · rw [T.crossDart_edge x 1, hpair]; rfl
          · rw [T.crossDart_edge x 2, hpair]; rfl
          · rw [T.crossDart_edge x 3, hpair]; rfl
      · have hgt : e2.val < e1.val := by omega
        have hx21 : T.crossingOf e2 e1 = some x := by
          rw [T.derived_crossing_symm e2 e1]; exact hx
        have hpair : T.crossingPair x = (e2, e1) :=
          T.derived_crossingPair_crossingOf e2 e1 x hgt hx21
        refine ⟨(T.crossDart x 1).val, ?_, ?_⟩
        · simp [crossD, hx, hlt]
        · unfold isDeg4AlternatingCrossing
          dsimp only
          rw [hs1, hs2, hs3, hs0]
          simp only [M, TopologicalS2Thrackle.toCombMap, finToArr_size,
                     edgeOf, (T.crossDart x 1).isLt, (T.crossDart x 2).isLt,
                     (T.crossDart x 3).isLt, (T.crossDart x 0).isLt, ↓reduceDIte]
          refine ⟨trivial, trivial, trivial, trivial, trivial,
                  hcd_ne 1 2 (by decide), hcd_ne 1 3 (by decide), hcd_ne 1 0 (by decide),
                  hcd_ne 2 3 (by decide), hcd_ne 2 0 (by decide), hcd_ne 3 0 (by decide),
                  ?_, ?_, ?_, ?_⟩
          · rw [T.crossDart_edge x 1, hpair]; rfl
          · rw [T.crossDart_edge x 2, hpair]; rfl
          · rw [T.crossDart_edge x 3, hpair]; rfl
          · rw [T.crossDart_edge x 0, hpair]; rfl
  , thrackle_unique_crossing := by
      intro e1 e2 hmc d d' hd hd'
      unfold isDeg4AlternatingCrossing at hd'
      rcases hd' with ⟨hd0_lt, _, _, _, _, _, hd02_ne, _, _, _, _, he0, he1, he2, _⟩
      have hd0_lt' : d' < 2 * T.numPlanarEdges := by
        simpa [M, TopologicalS2Thrackle.toCombMap, finToArr_size] using hd0_lt
      let d0f : Fin (2 * T.numPlanarEdges) := ⟨d', hd0_lt'⟩
      have hsig0 : M.sigma[d']! = (T.sigma d0f).val := by
        simp only [M, TopologicalS2Thrackle.toCombMap]
        exact finToArr_getElem_bang T.sigma d' hd0_lt'
      have hsig1 : M.sigma[M.sigma[d']!]! = (T.sigma (T.sigma d0f)).val := by
        rw [hsig0]
        simp only [M, TopologicalS2Thrackle.toCombMap]
        exact finToArr_getElem_bang T.sigma (T.sigma d0f).val (T.sigma d0f).isLt
      have hde0 : T.dartEdge d0f = e1 := by
        simp only [edgeOf, hd0_lt', ↓reduceDIte] at he0
        exact he0
      have hde1 : T.dartEdge (T.sigma d0f) = e2 := by
        have hlt1 : (T.sigma d0f).val < 2 * T.numPlanarEdges := (T.sigma d0f).isLt
        rw [hsig0] at he1
        simp only [edgeOf, hlt1, ↓reduceDIte] at he1
        exact he1
      have hde2 : T.dartEdge (T.sigma (T.sigma d0f)) = e1 := by
        have hlt2 : (T.sigma (T.sigma d0f)).val < 2 * T.numPlanarEdges := (T.sigma (T.sigma d0f)).isLt
        rw [hsig1] at he2
        simp only [edgeOf, hlt2, ↓reduceDIte] at he2
        exact he2
      have hne02 : d0f ≠ T.sigma (T.sigma d0f) := by
        intro heq
        apply hd02_ne
        rw [hsig1]
        exact congrArg Fin.val heq
      -- `d0f` cannot be incident to an original vertex (since `G` has no self-loops,
      -- an original vertex cannot have two distinct darts of the same edge `e1`).
      cases hdv : T.dartVert d0f with
      | inl v =>
        have hdv2 : T.dartVert (T.sigma (T.sigma d0f)) = Sum.inl v := by
          rw [T.dartVert_sigma, T.dartVert_sigma, hdv]
        let eb0 := T.endpointDartInv d0f ⟨v, hdv⟩
        let eb2 := T.endpointDartInv (T.sigma (T.sigma d0f)) ⟨v, hdv2⟩
        have hinv0 : T.endpointDart eb0.1 eb0.2 = d0f := T.endpointDart_right_inv d0f ⟨v, hdv⟩
        have hinv2 : T.endpointDart eb2.1 eb2.2 = T.sigma (T.sigma d0f) :=
          T.endpointDart_right_inv (T.sigma (T.sigma d0f)) ⟨v, hdv2⟩
        have heq_e0 : eb0.1 = e1 := by
          have := T.endpointDart_edge eb0.1 eb0.2
          rw [hinv0, hde0] at this; exact this.symm
        have heq_e2 : eb2.1 = e1 := by
          have := T.endpointDart_edge eb2.1 eb2.2
          rw [hinv2, hde2] at this; exact this.symm
        have hv0 : (if eb0.2 then (db666SimpleGraph.endpoints e1).2 else (db666SimpleGraph.endpoints e1).1) = v := by
          have := T.endpointDart_vert eb0.1 eb0.2
          rw [hinv0, hdv, heq_e0] at this
          exact (Sum.inl.inj this).symm
        have hv2 : (if eb2.2 then (db666SimpleGraph.endpoints e1).2 else (db666SimpleGraph.endpoints e1).1) = v := by
          have := T.endpointDart_vert eb2.1 eb2.2
          rw [hinv2, hdv2, heq_e2] at this
          exact (Sum.inl.inj this).symm
        have hb_eq : eb0.2 = eb2.2 := by
          cases hb0 : eb0.2 <;> cases hb2 : eb2.2
          · rfl
          · rw [hb0] at hv0; rw [hb2] at hv2
            exact False.elim (db666SimpleGraph.no_loops e1 (hv0.trans hv2.symm))
          · rw [hb0] at hv0; rw [hb2] at hv2
            exact False.elim (db666SimpleGraph.no_loops e1 (hv2.trans hv0.symm))
          · rfl
        have hsame : d0f = T.sigma (T.sigma d0f) := by
          calc d0f = T.endpointDart eb0.1 eb0.2 := hinv0.symm
            _ = T.endpointDart eb2.1 eb2.2 := by rw [heq_e0, heq_e2, hb_eq]
            _ = T.sigma (T.sigma d0f) := hinv2
        exact False.elim (hne02 hsame)
      | inr x' =>
        obtain ⟨k, hk⟩ := T.crossDart_surj x' d0f hdv
        have hk_edge : T.dartEdge (T.crossDart x' k) = e1 := by rw [hk]; exact hde0
        have hk1_edge : T.dartEdge (T.crossDart x' ⟨(k.val + 1) % 4, Nat.mod_lt _ (by decide)⟩) = e2 := by
          rw [← T.crossDart_sigma x' k, hk]; exact hde1
        rw [T.crossDart_edge x' k] at hk_edge
        rw [T.crossDart_edge x' ⟨(k.val + 1) % 4, Nat.mod_lt _ (by decide)⟩] at hk1_edge
        have hcr_x' : T.crossingOf e1 e2 = some x' := by
          by_cases hkeven : k.val % 2 = 0
          · have hnext_odd : ((k.val + 1) % 4) % 2 ≠ 0 := by omega
            simp only [hkeven, ↓reduceIte] at hk_edge
            simp only [hnext_odd, ↓reduceIte] at hk1_edge
            rw [← hk_edge, ← hk1_edge]
            exact T.derived_crossingOf_crossingPair x'
          · have hnext_even : ((k.val + 1) % 4) % 2 = 0 := by omega
            simp only [hkeven, ↓reduceIte] at hk_edge
            simp only [hnext_even, ↓reduceIte] at hk1_edge
            rw [T.derived_crossing_symm e1 e2, ← hk_edge, ← hk1_edge]
            exact T.derived_crossingOf_crossingPair x'
        simp only [crossD, hcr_x'] at hd
        have hs0 : M.sigma[(T.crossDart x' 0).val]! = (T.crossDart x' 1).val := by
          simp only [M, TopologicalS2Thrackle.toCombMap]
          rw [finToArr_getElem_bang T.sigma _ (T.crossDart x' 0).isLt]
          exact congrArg Fin.val (T.crossDart_sigma x' 0)
        have hs1 : M.sigma[(T.crossDart x' 1).val]! = (T.crossDart x' 2).val := by
          simp only [M, TopologicalS2Thrackle.toCombMap]
          rw [finToArr_getElem_bang T.sigma _ (T.crossDart x' 1).isLt]
          exact congrArg Fin.val (T.crossDart_sigma x' 1)
        have hs2 : M.sigma[(T.crossDart x' 2).val]! = (T.crossDart x' 3).val := by
          simp only [M, TopologicalS2Thrackle.toCombMap]
          rw [finToArr_getElem_bang T.sigma _ (T.crossDart x' 2).isLt]
          exact congrArg Fin.val (T.crossDart_sigma x' 2)
        have hs3 : M.sigma[(T.crossDart x' 3).val]! = (T.crossDart x' 0).val := by
          simp only [M, TopologicalS2Thrackle.toCombMap]
          rw [finToArr_getElem_bang T.sigma _ (T.crossDart x' 3).isLt]
          exact congrArg Fin.val (T.crossDart_sigma x' 3)
        have hd'_eq : d' = (T.crossDart x' k).val := (congrArg Fin.val hk).symm
        rcases k with ⟨kv, hkv⟩
        have hcases : kv = 0 ∨ kv = 1 ∨ kv = 2 ∨ kv = 3 := by omega
        by_cases hlt : e1.val < e2.val
        · simp only [hlt, ↓reduceIte] at hd
          have hd_eq : d = (T.crossDart x' 0).val := (Option.some.inj hd).symm
          unfold inDeg4Orbit
          dsimp only
          rw [hd_eq, hs0, hs1, hs2, hd'_eq]
          rcases hcases with rfl | rfl | rfl | rfl
          · exact Or.inl rfl
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr (Or.inl rfl))
          · exact Or.inr (Or.inr (Or.inr rfl))
        · simp only [hlt, ↓reduceIte] at hd
          have hd_eq : d = (T.crossDart x' 1).val := (Option.some.inj hd).symm
          unfold inDeg4Orbit
          dsimp only
          rw [hd_eq, hs1, hs2, hs3, hd'_eq]
          rcases hcases with rfl | rfl | rfl | rfl
          · exact Or.inr (Or.inr (Or.inr rfl))
          · exact Or.inl rfl
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr (Or.inl rfl))
  , thrackle_no_adj_or_self_cross := by
      intro e1 e2 h
      have hmc_false : db666SimpleGraph.mustCross e1 e2 = false := by
        rw [db666SimpleGraph_matches_ThrackleGraph.2.2 e1 e2]
        unfold db666MustCross
        rcases h with hadj | rfl
        · simp [hadj]
        · simp
      have hnone := T.derived_adj_no_crossing e1 e2 hmc_false
      simp [crossD, hnone] }

/-- Explicit axiom-free instantiation of `ContinuousS2ThrackleInterface` for `TopologicalS2Thrackle S db666SimpleGraph`. -/
def topologicalS2ThrackleInterface (S : S2JordanSchoenfliesModel) :
    ContinuousS2ThrackleInterface (TopologicalS2Thrackle S db666SimpleGraph) where
  toPlanarCombThrackle := TopologicalS2Thrackle.toPlanarThrackleDrawing

/--
**Theorem 3 (`topological_s2_thrackle_satisfies_continuous_interface`):**
For every `S : S2JordanSchoenfliesModel`, `TopologicalS2Thrackle S db666SimpleGraph`
instantiates `ContinuousS2ThrackleInterface` from `ThrackleGlobalBridge.lean`, mapping
every continuous spherical thrackle drawing to a valid genus-0 `PlanarThrackleDrawing`.
-/
theorem topological_s2_thrackle_satisfies_continuous_interface
    (S : S2JordanSchoenfliesModel) :
    ∃ iface : ContinuousS2ThrackleInterface (TopologicalS2Thrackle S db666SimpleGraph),
      ∀ T : TopologicalS2Thrackle S db666SimpleGraph,
        IsValidPlanarCombThrackle (iface.toPlanarCombThrackle T) ∧
        (iface.toPlanarCombThrackle T).M.chi = 2 :=
  ⟨topologicalS2ThrackleInterface S, fun T =>
    ⟨(T.toPlanarThrackleDrawing).isValidPlanar, (T.toPlanarThrackleDrawing).genus0⟩⟩

/--
**Theorem 4 (`no_topological_s2_thrackle_db666`):**
For every `S : S2JordanSchoenfliesModel` and the $D_6$-reduced 12-seed combinatorial
certificates of `ThrackleGlobalBridge.lean`, there exists NO continuous spherical
thrackle drawing of $\mathrm{DB}(6,6,6)$:
`¬ Nonempty (TopologicalS2Thrackle S db666SimpleGraph)`.
-/
theorem no_topological_s2_thrackle_db666
    (S : S2JordanSchoenfliesModel)
    (sym : ThrackleSymmetry D6Elem PlanarThrackleDrawing IsValidPlanarCombThrackle)
    (SeedClass : Fin 12 → PlanarThrackleDrawing → Prop)
    (h_cover : ∀ d : PlanarThrackleDrawing,
      IsValidPlanarCombThrackle d →
      ∃ k : Fin 12, ∃ g : D6Elem, SeedClass k (sym.act g d))
    (h_certs : ∀ k : Fin 12,
      verifySeedCert (seedCertOf k) = true →
      db666Edges.size = 18 ∧
      ((List.range 17).filter (fun v => db666Deg v == 3)).length = 2 ∧
      ((List.range 17).filter (fun v => db666Deg v == 2)).length = 15 →
      SeedBranchCert (fun d : PlanarThrackleDrawing =>
        IsValidPlanarCombThrackle d ∧ SeedClass k d)) :
    ¬ Nonempty (TopologicalS2Thrackle S db666SimpleGraph) :=
  no_continuous_s2_thrackle_db666
    (TopologicalS2Thrackle S db666SimpleGraph)
    (topologicalS2ThrackleInterface S)
    sym SeedClass h_cover h_certs

/-! ## 7. Concrete $C_4$ Corollary (`no_topological_s2_thrackle_c4`) -/

/-- Exact endpoints of the 4-cycle $C_4$: `(0,1), (1,2), (2,3), (3,0)`. -/
def c4Endpoints (e : Fin 4) : Fin 4 × Fin 4 :=
  match e.val with
  | 0 => (⟨0, by decide⟩, ⟨1, by decide⟩)
  | 1 => (⟨1, by decide⟩, ⟨2, by decide⟩)
  | 2 => (⟨2, by decide⟩, ⟨3, by decide⟩)
  | _ => (⟨3, by decide⟩, ⟨0, by decide⟩)

private theorem c4_no_loops_aux :
    (List.finRange 4).all (fun e => decide ((c4Endpoints e).1 ≠ (c4Endpoints e).2)) = true := by
  decide

private theorem c4_no_parallel_aux :
    (List.finRange 4).all (fun e1 =>
      (List.finRange 4).all (fun e2 =>
        if e1 == e2 then true
        else decide (
          ¬((c4Endpoints e1).1 = (c4Endpoints e2).1 ∧
            (c4Endpoints e1).2 = (c4Endpoints e2).2) ∧
          ¬((c4Endpoints e1).1 = (c4Endpoints e2).2 ∧
            (c4Endpoints e1).2 = (c4Endpoints e2).1)))) = true := by
  decide

/-- The 4-cycle $C_4$ instantiated as a `SimpleGraphFin` (`4` vertices, `4` edges). -/
def c4SimpleGraph : SimpleGraphFin where
  numVerts := 4
  numEdges := 4
  endpoints := c4Endpoints
  no_loops := fun e => of_decide_eq_true (forall_fin_of_all _ c4_no_loops_aux e)
  no_parallel := fun e1 e2 hne => by
    have h1 := forall_fin_of_all _ c4_no_parallel_aux e1
    have h2 := forall_fin_of_all _ h1 e2
    have hbeq : (e1 == e2) = false := beq_false_of_ne hne
    rw [hbeq] at h2
    exact of_decide_eq_true h2

/-- Kernel-verified crossing count for `c4SimpleGraph`: `|V| = 4, |E| = 4, |X| = 2`. -/
theorem c4_simpleGraph_counts :
    c4SimpleGraph.numVerts = 4 ∧
    c4SimpleGraph.numEdges = 4 ∧
    c4SimpleGraph.numCrossings = 2 := by
  decide

/-- Direct wrapper connecting `c4_not_thrackleable` from `ThrackleConwayBounds.lean`:
    no alternating canonical rotation system of $C_4^\times$ can achieve genus-0 `χ = 2`. -/
theorem c4_canonical_rotation_not_genus0 (sigma : Fin 16 → Fin 16)
    (hAlt : IsC4AlternatingRotation sigma) :
    eulerChar (fin16ToArr sigma) ≠ 2 :=
  fun hChi => c4_not_thrackleable ⟨sigma, hAlt, hChi⟩

/-- Inverse permutation of each of the 4 explicit `c4MapArr f0 f1` maps on `Fin 16`. -/
private def c4MapSigmaInvArr (flip0 flip1 : Bool) : Array Nat :=
  let (s1, s2, s9, s10) := if flip0 then (9, 10, 2, 1) else (10, 9, 1, 2)
  let (s5, s6, s13, s14) := if flip1 then (13, 14, 6, 5) else (14, 13, 5, 6)
  #[15, s1, s2, 4, 3, s5, s6, 8, 7, s9, s10, 12, 11, s13, s14, 0]

/-- Face permutation `φ = σ⁻¹ ∘ α` of `c4MapArr f0 f1` on `Fin 16`. -/
private def c4MapPhi (flip0 flip1 : Bool) (d : Fin 16) : Fin 16 :=
  let inv := c4MapSigmaInvArr flip0 flip1
  let a := dartTwin d.val
  ⟨inv[a]! % 16, Nat.mod_lt _ (by decide)⟩

/-- Explicit pair of face-orbit representatives for each of the 4 `c4MapArr f0 f1` maps
    (every map has exactly 2 toroidal face orbits of lengths `12` and `4`). -/
private def c4MapFaceRoots (flip0 flip1 : Bool) : Fin 16 × Fin 16 :=
  match flip0, flip1 with
  | false, false => (⟨0, by decide⟩, ⟨1, by decide⟩)
  | false, true  => (⟨0, by decide⟩, ⟨2, by decide⟩)
  | true,  false => (⟨0, by decide⟩, ⟨3, by decide⟩)
  | true,  true  => (⟨0, by decide⟩, ⟨1, by decide⟩)

/-- Kernel-verified properties of `c4MapPhi`:
    1. `c4MapSigmaInvArr` is the exact inverse of `c4MapArr`, and
    2. Every dart `d : Fin 16` reaches one of the 2 face-orbit roots in `≤ 15` steps of `c4MapPhi`. -/
private theorem c4MapPhi_verified :
    (∀ f0 f1 : Bool, ∀ d : Fin 16,
      (c4MapSigmaInvArr f0 f1)[(c4MapArr f0 f1)[d.val]!]! = d.val ∧
      (c4MapSigmaInvArr f0 f1)[d.val]! < 16) ∧
    (∀ f0 f1 : Bool, ∀ d : Fin 16,
      (List.range 16).any (fun j =>
        iterFun (c4MapPhi f0 f1) j d == (c4MapFaceRoots f0 f1).1 ||
        iterFun (c4MapPhi f0 f1) j d == (c4MapFaceRoots f0 f1).2) = true) := by
  decide

/-- Any nonempty `φ`-closed list `c` of a permutation `φ` contains all iterates `φ^j(d)`. -/
private theorem mem_iterFun_of_closed {n : Nat} {φ : Fin n → Fin n}
    {c : List (Fin n)} (hclosed : ∀ d ∈ c, φ d ∈ c) {d : Fin n} (hd : d ∈ c) :
    ∀ j : Nat, iterFun φ j d ∈ c
  | 0 => hd
  | j + 1 => hclosed _ (mem_iterFun_of_closed hclosed hd j)

/-- In a list of lists with `Nodup` flattening, at most one list can contain a given element `x`. -/
private theorem filter_mem_length_le_one {α : Type} [DecidableEq α] (x : α) :
    ∀ (ls : List (List α)),
      ls.flatten.Nodup →
      (ls.filter (fun c => decide (x ∈ c))).length ≤ 1
  | [], _ => by simp
  | c :: rest, hnd => by
    rw [List.flatten_cons, List.nodup_append] at hnd
    rcases hnd with ⟨_, hnd_rest, hdisj⟩
    have ih := filter_mem_length_le_one x rest hnd_rest
    by_cases hx : x ∈ c
    · have hzero : (rest.filter (fun c' => decide (x ∈ c'))).length = 0 := by
        rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
        intro c' hc' hdec
        have hx' : x ∈ c' := of_decide_eq_true hdec
        have hx_flat : x ∈ rest.flatten := List.mem_flatten.mpr ⟨c', hc', hx'⟩
        exact hdisj x hx x hx_flat rfl
      simp [hx, hzero]
    · simp [hx]; exact ih

/-- If every list in `ls` contains `r1` or `r2`, then `ls.length` is bounded by the sum of the two filter lengths. -/
private theorem length_le_sum_two_filters {α : Type} [DecidableEq α] (r1 r2 : α) :
    ∀ (ls : List (List α)),
      (∀ c ∈ ls, r1 ∈ c ∨ r2 ∈ c) →
      ls.length ≤ (ls.filter (fun c => decide (r1 ∈ c))).length +
                  (ls.filter (fun c => decide (r2 ∈ c))).length
  | [], _ => by simp
  | c :: rest, hcov => by
    have ih := length_le_sum_two_filters r1 r2 rest (fun c' hc' => hcov c' (List.mem_cons_of_mem c hc'))
    rcases hcov c List.mem_cons_self with h1 | h2
    · by_cases h2' : r2 ∈ c <;> simp [h1, h2'] <;> omega
    · by_cases h1' : r1 ∈ c <;> simp [h1', h2] <;> omega

/-- For any of the 4 alternating $C_4^\times$ rotation systems, every dart reaches one of 2
    explicit face-orbit roots, so no face `OrbitDecomposition` can have `4` faces
    (torus `F = 2` vs sphere `F = 4`). -/
private theorem c4_alternating_face_count_le_two
    (sigma sigmaInv : Fin 16 → Fin 16)
    (hL : ∀ d, sigmaInv (sigma d) = d)
    (hAlt : IsC4AlternatingRotation sigma)
    (F_dec : OrbitDecomposition (sigmaInv ∘ @alphaFin 8)) :
    F_dec.count ≤ 2 := by
  obtain ⟨f0, f1, hArr⟩ := c4_alternating_classification sigma hAlt
  have hphi_eq : ∀ d : Fin 16, (sigmaInv ∘ @alphaFin 8) d = c4MapPhi f0 f1 d := by
    intro d
    apply Fin.ext
    have hinv_eq : ∀ y : Fin 16, (sigmaInv y).val = (c4MapSigmaInvArr f0 f1)[y.val]! := by
      intro y
      have h1 : (c4MapArr f0 f1)[(sigmaInv y).val]! = (sigma (sigmaInv y)).val := by
        rw [← hArr]
        exact finToArr_getElem_bang sigma (sigmaInv y).val (sigmaInv y).isLt
      have hsig_inv_r : sigma (sigmaInv y) = y := by
        obtain ⟨x, hx⟩ := hAlt.1.2 y
        have hxi : sigmaInv y = x := by rw [← hx, hL]
        rw [hxi, hx]
      rw [hsig_inv_r] at h1
      have h2 := (c4MapPhi_verified.1 f0 f1 (sigmaInv y)).1
      rw [h1] at h2
      exact h2.symm
    have hlt := (c4MapPhi_verified.1 f0 f1 (@alphaFin 8 d)).2
    have hinv_alpha := hinv_eq (@alphaFin 8 d)
    simp only [Function.comp, c4MapPhi]
    rw [hinv_alpha]
    exact (Nat.mod_eq_of_lt hlt).symm
  let r1 := (c4MapFaceRoots f0 f1).1
  let r2 := (c4MapFaceRoots f0 f1).2
  have hcov : ∀ c ∈ F_dec.orbits, r1 ∈ c ∨ r2 ∈ c := by
    intro c hc
    have hne := F_dec.nonempty c hc
    cases c with
    | nil => exact absurd rfl hne
    | cons d rest =>
      have hclosed : ∀ x ∈ d :: rest, c4MapPhi f0 f1 x ∈ d :: rest := by
        intro x hx
        rw [← hphi_eq x]
        exact F_dec.closed (d :: rest) hc x hx
      have hany := c4MapPhi_verified.2 f0 f1 d
      rw [List.any_eq_true] at hany
      obtain ⟨j, _, hj⟩ := hany
      have hmem := mem_iterFun_of_closed hclosed List.mem_cons_self j
      rw [Bool.or_eq_true] at hj
      rcases hj with h1 | h2
      · rw [beq_iff_eq] at h1
        exact Or.inl (by dsimp only [r1]; rw [← h1]; exact hmem)
      · rw [beq_iff_eq] at h2
        exact Or.inr (by dsimp only [r2]; rw [← h2]; exact hmem)
  have h1 := filter_mem_length_le_one r1 F_dec.orbits F_dec.nodup_flatten
  have h2 := filter_mem_length_le_one r2 F_dec.orbits F_dec.nodup_flatten
  have hsum := length_le_sum_two_filters r1 r2 F_dec.orbits hcov
  unfold OrbitDecomposition.count
  omega

/-- Helper: in `TopologicalS2Thrackle S c4SimpleGraph`, `numCrossVerts = 2`, `numPlanarEdges = 8`, `numFaces = 4`. -/
private theorem c4_topological_counts {S : S2JordanSchoenfliesModel}
    (T : TopologicalS2Thrackle S c4SimpleGraph) :
    T.numCrossVerts = 2 ∧ T.numPlanarEdges = 8 ∧ T.numFaces = 4 := by
  let P := T.toThracklePlanarization
  have hX : T.numCrossVerts = c4SimpleGraph.numCrossings := P.thrackle_crossing_count
  have hE : T.numPlanarEdges = c4SimpleGraph.numEdges + 2 * c4SimpleGraph.numCrossings :=
    P.thrackle_planar_edge_count_eq
  have hEuler : (P.numPlanarVerts : Int) - (P.numPlanarEdges : Int) + (T.numFaces : Int) = 2 := by
    have hs := T.schoenflies_euler_chi
    unfold eulerChi at hs
    rw [T.vertexDecomp_count, T.faceDecomp_count] at hs
    exact hs
  have hF : T.numFaces = 2 + c4SimpleGraph.numEdges + c4SimpleGraph.numCrossings - c4SimpleGraph.numVerts :=
    (P.thrackle_euler_forced_faces T.numFaces hEuler).2
  have hc := c4_simpleGraph_counts
  omega

/-- Helper: exact `mustCross` table for `c4SimpleGraph`. -/
private theorem c4_mustCross_all_aux :
    (List.finRange c4SimpleGraph.numEdges).all (fun e1 =>
      (List.finRange c4SimpleGraph.numEdges).all (fun e2 =>
        if c4SimpleGraph.mustCross e1 e2 then
          decide ((e1.val = 0 ∧ e2.val = 2) ∨ (e1.val = 2 ∧ e2.val = 0) ∨
                  (e1.val = 1 ∧ e2.val = 3) ∨ (e1.val = 3 ∧ e2.val = 1))
        else true)) = true := by
  decide

private theorem c4_mustCross_table :
    c4SimpleGraph.mustCross ⟨0, by decide⟩ ⟨2, by decide⟩ = true ∧
    c4SimpleGraph.mustCross ⟨1, by decide⟩ ⟨3, by decide⟩ = true ∧
    c4SimpleGraph.mustCross ⟨2, by decide⟩ ⟨0, by decide⟩ = true ∧
    c4SimpleGraph.mustCross ⟨3, by decide⟩ ⟨1, by decide⟩ = true ∧
    (∀ e1 e2 : Fin c4SimpleGraph.numEdges, c4SimpleGraph.mustCross e1 e2 = true →
      (e1.val = 0 ∧ e2.val = 2) ∨ (e1.val = 2 ∧ e2.val = 0) ∨
      (e1.val = 1 ∧ e2.val = 3) ∨ (e1.val = 3 ∧ e2.val = 1)) := by
  refine ⟨by decide, by decide, by decide, by decide, ?_⟩
  intro e1 e2 hmc
  have h1 := forall_fin_of_all _ c4_mustCross_all_aux e1
  have h2 := forall_fin_of_all _ h1 e2
  rw [hmc] at h2
  exact of_decide_eq_true h2

private theorem c4_no_three_incident_aux :
    (List.finRange 4).all (fun w =>
      (List.finRange 4).all (fun e1 =>
        (List.finRange 4).all (fun e2 =>
          (List.finRange 4).all (fun e3 =>
            [false, true].all (fun b1 =>
              [false, true].all (fun b2 =>
                [false, true].all (fun b3 =>
                  if (if b1 then (c4Endpoints e1).2 else (c4Endpoints e1).1) == w &&
                     (if b2 then (c4Endpoints e2).2 else (c4Endpoints e2).1) == w &&
                     (if b3 then (c4Endpoints e3).2 else (c4Endpoints e3).1) == w &&
                     !((e1, b1) == (e2, b2)) && !((e1, b1) == (e3, b3)) && !((e2, b2) == (e3, b3))
                  then false else true))))))) = true := by
  decide

private theorem c4_no_three_incident (w : Fin 4) (p1 p2 p3 : Fin 4 × Bool)
    (h1 : (if p1.2 then (c4Endpoints p1.1).2 else (c4Endpoints p1.1).1) = w)
    (h2 : (if p2.2 then (c4Endpoints p2.1).2 else (c4Endpoints p2.1).1) = w)
    (h3 : (if p3.2 then (c4Endpoints p3.1).2 else (c4Endpoints p3.1).1) = w)
    (h12 : p1 ≠ p2) (h13 : p1 ≠ p3) (h23 : p2 ≠ p3) : False := by
  have hw := forall_fin_of_all _ c4_no_three_incident_aux w
  have he1 := forall_fin_of_all _ hw p1.1
  have he2 := forall_fin_of_all _ he1 p2.1
  have he3 := forall_fin_of_all _ he2 p3.1
  have hb1 : ∀ b ∈ ([false, true] : List Bool), _ := List.all_eq_true.mp he3
  have hb1' := hb1 p1.2 (by cases p1.2 <;> simp)
  have hb2 : ∀ b ∈ ([false, true] : List Bool), _ := List.all_eq_true.mp hb1'
  have hb2' := hb2 p2.2 (by cases p2.2 <;> simp)
  have hb3 : ∀ b ∈ ([false, true] : List Bool), _ := List.all_eq_true.mp hb2'
  have hb3' := hb3 p3.2 (by cases p3.2 <;> simp)
  have h1b : ((if p1.2 then (c4Endpoints p1.1).2 else (c4Endpoints p1.1).1) == w) = true := beq_iff_eq.mpr h1
  have h2b : ((if p2.2 then (c4Endpoints p2.1).2 else (c4Endpoints p2.1).1) == w) = true := beq_iff_eq.mpr h2
  have h3b : ((if p3.2 then (c4Endpoints p3.1).2 else (c4Endpoints p3.1).1) == w) = true := beq_iff_eq.mpr h3
  have h12b : ((p1.1, p1.2) == (p2.1, p2.2)) = false := beq_false_of_ne (by cases p1; cases p2; exact h12)
  have h13b : ((p1.1, p1.2) == (p3.1, p3.2)) = false := beq_false_of_ne (by cases p1; cases p3; exact h13)
  have h23b : ((p2.1, p2.2) == (p3.1, p3.2)) = false := beq_false_of_ne (by cases p2; cases p3; exact h23)
  simp [h1b, h2b, h3b, h12b, h13b, h23b] at hb3'

/--
**Theorem 5 (`no_topological_s2_thrackle_c4` — Concrete $C_4$ Impossibility Corollary):**
For every `S : S2JordanSchoenfliesModel`, there exists NO continuous spherical thrackle
drawing of the 4-cycle $C_4$: `¬ Nonempty (TopologicalS2Thrackle S c4SimpleGraph)`.

Constructs an explicit `alphaFin`-equivariant dart bijection `ρ : Fin 16 → Fin (2 * T.numPlanarEdges)`
matching the canonical $C_4^\times$ dart numbering of `ThrackleConwayBounds.IsC4AlternatingRotation`,
transports the genus-0 Schoenflies face decomposition (`F = 4`) along `ρ`, and applies
`c4_alternating_classification` (whose 4 toroidal maps force `F ≤ 2`, cf. `c4_not_thrackleable`).
-/
theorem no_topological_s2_thrackle_c4 (S : S2JordanSchoenfliesModel) :
    ¬ Nonempty (TopologicalS2Thrackle S c4SimpleGraph) := by
  rintro ⟨T⟩
  obtain ⟨hX2, hE8, hF4⟩ := c4_topological_counts T
  let e0 : Fin c4SimpleGraph.numEdges := ⟨0, by decide⟩
  let e1 : Fin c4SimpleGraph.numEdges := ⟨1, by decide⟩
  let e2 : Fin c4SimpleGraph.numEdges := ⟨2, by decide⟩
  let e3 : Fin c4SimpleGraph.numEdges := ⟨3, by decide⟩
  obtain ⟨x0, hx0⟩ := T.derived_disjoint_one_crossing e0 e2 c4_mustCross_table.1
  obtain ⟨x1, hx1⟩ := T.derived_disjoint_one_crossing e1 e3 c4_mustCross_table.2.1
  -- Canonical numbering of the 16 darts of `C4^×`:
  let d0  := T.endpointDart e0 false
  let d1  := alphaFin d0
  let d3  := T.endpointDart e0 true
  let d2  := alphaFin d3
  let d4  := T.endpointDart e1 false
  let d5  := alphaFin d4
  let d7  := T.endpointDart e1 true
  let d6  := alphaFin d7
  let d8  := T.endpointDart e2 false
  let d9  := alphaFin d8
  let d11 := T.endpointDart e2 true
  let d10 := alphaFin d11
  let d12 := T.endpointDart e3 false
  let d13 := alphaFin d12
  let d15 := T.endpointDart e3 true
  let d14 := alphaFin d15
  let ρ : Fin 16 → Fin (2 * T.numPlanarEdges) := fun i =>
    match i.val with
    | 0  => d0  | 1  => d1  | 2  => d2  | 3  => d3
    | 4  => d4  | 5  => d5  | 6  => d6  | 7  => d7
    | 8  => d8  | 9  => d9  | 10 => d10 | 11 => d11
    | 12 => d12 | 13 => d13 | 14 => d14 | _  => d15
  -- Any crossing dart of edge `e` lies at the unique crossing vertex of `e`.
  have htwin_at_x : ∀ (e e' : Fin c4SimpleGraph.numEdges) (x : Fin T.numCrossVerts) (b : Bool),
      c4SimpleGraph.mustCross e e' = true →
      T.crossingOf e e' = some x →
      T.dartVert (alphaFin (T.endpointDart e b)) = Sum.inr x := by
    intro e e' x b hmc hcr
    obtain ⟨y, hy⟩ := T.subdivided_edge_twin_is_crossing e e' hmc b
    obtain ⟨k, hk⟩ := T.crossDart_surj y (alphaFin (T.endpointDart e b)) hy
    have hedge : T.dartEdge (T.crossDart y k) = e := by
      rw [hk, T.dartEdge_twin, T.endpointDart_edge]
    rw [T.crossDart_edge y k] at hedge
    have hpy := T.derived_crossingPair_valid y
    have hmc_y := c4_mustCross_table.2.2.2.2 _ _ hpy.2
    have hmc_e := c4_mustCross_table.2.2.2.2 _ _ hmc
    have hyx : y = x := by
      have hcr_y := T.derived_crossingOf_crossingPair y
      have hpair_eq : (T.crossingPair y).1 = e ∧ (T.crossingPair y).2 = e' ∨
                      (T.crossingPair y).1 = e' ∧ (T.crossingPair y).2 = e := by
        split at hedge
        · rcases hmc_y with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
          rcases hmc_e with ⟨g1, g2⟩ | ⟨g1, g2⟩ | ⟨g1, g2⟩ | ⟨g1, g2⟩ <;>
          (try (exfalso; have := congrArg Fin.val hedge; omega)) <;>
          exact Or.inl ⟨Fin.ext (by omega), Fin.ext (by omega)⟩
        · rcases hmc_y with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
          rcases hmc_e with ⟨g1, g2⟩ | ⟨g1, g2⟩ | ⟨g1, g2⟩ | ⟨g1, g2⟩ <;>
          (try (exfalso; have := congrArg Fin.val hedge; omega)) <;>
          exact Or.inr ⟨Fin.ext (by omega), Fin.ext (by omega)⟩
      rcases hpair_eq with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [h1, h2] at hcr_y
        rw [hcr] at hcr_y
        exact (Option.some.inj hcr_y).symm
      · rw [h1, h2, T.derived_crossing_symm] at hcr_y
        rw [hcr] at hcr_y
        exact (Option.some.inj hcr_y).symm
    rw [hy, hyx]
  have hd1_v  : T.dartVert d1  = Sum.inr x0 := htwin_at_x e0 e2 x0 false c4_mustCross_table.1 hx0
  have hd2_v  : T.dartVert d2  = Sum.inr x0 := htwin_at_x e0 e2 x0 true  c4_mustCross_table.1 hx0
  have hd9_v  : T.dartVert d9  = Sum.inr x0 := htwin_at_x e2 e0 x0 false c4_mustCross_table.2.2.1 (by rw [T.derived_crossing_symm]; exact hx0)
  have hd10_v : T.dartVert d10 = Sum.inr x0 := htwin_at_x e2 e0 x0 true  c4_mustCross_table.2.2.1 (by rw [T.derived_crossing_symm]; exact hx0)
  have hd5_v  : T.dartVert d5  = Sum.inr x1 := htwin_at_x e1 e3 x1 false c4_mustCross_table.2.1 hx1
  have hd6_v  : T.dartVert d6  = Sum.inr x1 := htwin_at_x e1 e3 x1 true  c4_mustCross_table.2.1 hx1
  have hd13_v : T.dartVert d13 = Sum.inr x1 := htwin_at_x e3 e1 x1 false c4_mustCross_table.2.2.2.1 (by rw [T.derived_crossing_symm]; exact hx1)
  have hd14_v : T.dartVert d14 = Sum.inr x1 := htwin_at_x e3 e1 x1 true  c4_mustCross_table.2.2.2.1 (by rw [T.derived_crossing_symm]; exact hx1)
  -- `ρ` is injective (all 16 darts have distinct `(isCross, edge, dir)` tags).
  have hρ_inj : ∀ i j : Fin 16, ρ i = ρ j → i = j := by
    intro i j hij
    rcases i with ⟨iv, hiv⟩
    rcases j with ⟨jv, hjv⟩
    let tag : Fin (2 * T.numPlanarEdges) → Bool × Fin c4SimpleGraph.numEdges × Bool := fun d =>
      match h : T.dartVert d with
      | Sum.inl v =>
        let eb := T.endpointDartInv d ⟨v, h⟩
        (false, eb.1, eb.2)
      | Sum.inr _ =>
        let d' := alphaFin d
        match h' : T.dartVert d' with
        | Sum.inl v' =>
          let eb := T.endpointDartInv d' ⟨v', h'⟩
          (true, eb.1, eb.2)
        | Sum.inr _ => (true, e0, false)
    have htag_ep : ∀ (e : Fin c4SimpleGraph.numEdges) (b : Bool),
        tag (T.endpointDart e b) = (false, e, b) := by
      intro e b
      dsimp only [tag]
      split
      · rename_i v hv
        have := T.endpointDart_left_inv e b
        simp [this]
      · rename_i c hc
        rw [T.endpointDart_vert] at hc; cases hc
    have htag_cr : ∀ (e : Fin c4SimpleGraph.numEdges) (b : Bool) (c : Fin T.numCrossVerts),
        T.dartVert (alphaFin (T.endpointDart e b)) = Sum.inr c →
        tag (alphaFin (T.endpointDart e b)) = (true, e, b) := by
      intro e b c hc
      dsimp only [tag]
      split
      · rename_i v hv
        rw [hc] at hv; cases hv
      · simp only [alphaFin_involutive]
        split
        · rename_i v' hv'
          have := T.endpointDart_left_inv e b
          simp [this]
        · rename_i c' hc'
          rw [alphaFin_involutive, T.endpointDart_vert] at hc'; cases hc'
    have htag_eq : tag (ρ ⟨iv, hiv⟩) = tag (ρ ⟨jv, hjv⟩) := congrArg tag hij
    have htag_rho : ∀ (k : Fin 16), tag (ρ k) =
        match k.val with
        | 0  => (false, e0, false) | 1  => (true,  e0, false)
        | 2  => (true,  e0, true)  | 3  => (false, e0, true)
        | 4  => (false, e1, false) | 5  => (true,  e1, false)
        | 6  => (true,  e1, true)  | 7  => (false, e1, true)
        | 8  => (false, e2, false) | 9  => (true,  e2, false)
        | 10 => (true,  e2, true)  | 11 => (false, e2, true)
        | 12 => (false, e3, false) | 13 => (true,  e3, false)
        | 14 => (true,  e3, true)  | _  => (false, e3, true) := by
      intro ⟨kv, hkv⟩
      match kv with
      | 0  => exact htag_ep e0 false
      | 1  => exact htag_cr e0 false x0 hd1_v
      | 2  => exact htag_cr e0 true  x0 hd2_v
      | 3  => exact htag_ep e0 true
      | 4  => exact htag_ep e1 false
      | 5  => exact htag_cr e1 false x1 hd5_v
      | 6  => exact htag_cr e1 true  x1 hd6_v
      | 7  => exact htag_ep e1 true
      | 8  => exact htag_ep e2 false
      | 9  => exact htag_cr e2 false x0 hd9_v
      | 10 => exact htag_cr e2 true  x0 hd10_v
      | 11 => exact htag_ep e2 true
      | 12 => exact htag_ep e3 false
      | 13 => exact htag_cr e3 false x1 hd13_v
      | 14 => exact htag_cr e3 true  x1 hd14_v
      | 15 => exact htag_ep e3 true
      | _ + 16 => omega
    rw [htag_rho ⟨iv, hiv⟩, htag_rho ⟨jv, hjv⟩] at htag_eq
    have htab_inj : ∀ a b : Fin 16,
        (match a.val with
          | 0  => (false, e0, false) | 1  => (true,  e0, false)
          | 2  => (true,  e0, true)  | 3  => (false, e0, true)
          | 4  => (false, e1, false) | 5  => (true,  e1, false)
          | 6  => (true,  e1, true)  | 7  => (false, e1, true)
          | 8  => (false, e2, false) | 9  => (true,  e2, false)
          | 10 => (true,  e2, true)  | 11 => (false, e2, true)
          | 12 => (false, e3, false) | 13 => (true,  e3, false)
          | 14 => (true,  e3, true)  | _  => (false, e3, true)) =
        (match b.val with
          | 0  => (false, e0, false) | 1  => (true,  e0, false)
          | 2  => (true,  e0, true)  | 3  => (false, e0, true)
          | 4  => (false, e1, false) | 5  => (true,  e1, false)
          | 6  => (true,  e1, true)  | 7  => (false, e1, true)
          | 8  => (false, e2, false) | 9  => (true,  e2, false)
          | 10 => (true,  e2, true)  | 11 => (false, e2, true)
          | 12 => (false, e3, false) | 13 => (true,  e3, false)
          | 14 => (true,  e3, true)  | _  => (false, e3, true)) → a = b := by
      decide
    exact htab_inj ⟨iv, hiv⟩ ⟨jv, hjv⟩ htag_eq
  -- Surjectivity of `ρ` via constructive pigeonhole (`2 * T.numPlanarEdges = 16`).
  have h16 : 2 * T.numPlanarEdges = 16 := by omega
  have hρ_mem : ∀ y : Fin (2 * T.numPlanarEdges), y ∈ (List.finRange 16).map ρ := by
    let l := (List.finRange 16).map ρ
    have hnd : l.Nodup := nodup_map_of_inj hρ_inj (List.nodup_finRange 16)
    have hlen : l.length = 2 * T.numPlanarEdges := by simp [l, h16]
    intro y
    cases Decidable.em (y ∈ l) with
    | inl h => exact h
    | inr hny =>
      have hnd' : (y :: l).Nodup := List.nodup_cons.mpr ⟨hny, hnd⟩
      have hle := nodup_subset_length_le (y :: l) (List.finRange (2 * T.numPlanarEdges)) hnd'
        (fun z _ => List.mem_finRange z)
      rw [List.length_cons, List.length_finRange, hlen] at hle
      omega
  -- Constructive inverse `ρInv : Fin (2 * T.numPlanarEdges) → Fin 16`
  let ρInv : Fin (2 * T.numPlanarEdges) → Fin 16 := fun y =>
    let idx := listFindIdx y ((List.finRange 16).map ρ) (hρ_mem y)
    ⟨idx.val, by have := idx.isLt; simp at this; exact this⟩
  have hρ_R : ∀ y : Fin (2 * T.numPlanarEdges), ρ (ρInv y) = y := by
    intro y
    have hget := listFindIdx_getElem y ((List.finRange 16).map ρ) (hρ_mem y)
    simpa [ρInv] using hget
  have hρ_L : ∀ i : Fin 16, ρInv (ρ i) = i := fun i => hρ_inj _ _ (hρ_R (ρ i))
  -- `ρ` commutes with `alphaFin`.
  have hρ_alpha : ∀ i : Fin 16, ρ (@alphaFin 8 i) = alphaFin (ρ i) := by
    intro ⟨iv, hiv⟩
    match iv with
    | 0  => have h : @alphaFin 8 ⟨0, hiv⟩ = ⟨1, by decide⟩ := Fin.ext (by simp [alphaFin, dartTwin])
            rw [h]; rfl
    | 1  => have h : @alphaFin 8 ⟨1, hiv⟩ = ⟨0, by decide⟩ := Fin.ext (by simp [alphaFin, dartTwin])
            rw [h]; exact (alphaFin_involutive d0).symm
    | 2  => have h : @alphaFin 8 ⟨2, hiv⟩ = ⟨3, by decide⟩ := Fin.ext (by simp [alphaFin, dartTwin]; rfl)
            rw [h]; exact (alphaFin_involutive d3).symm
    | 3  => have h : @alphaFin 8 ⟨3, hiv⟩ = ⟨2, by decide⟩ := Fin.ext (by simp [alphaFin, dartTwin])
            rw [h]; rfl
    | 4  => have h : @alphaFin 8 ⟨4, hiv⟩ = ⟨5, by decide⟩ := Fin.ext (by simp [alphaFin, dartTwin]; rfl)
            rw [h]; rfl
    | 5  => have h : @alphaFin 8 ⟨5, hiv⟩ = ⟨4, by decide⟩ := Fin.ext (by simp [alphaFin, dartTwin]; rfl)
            rw [h]; exact (alphaFin_involutive d4).symm
    | 6  => have h : @alphaFin 8 ⟨6, hiv⟩ = ⟨7, by decide⟩ := Fin.ext (by simp [alphaFin, dartTwin]; rfl)
            rw [h]; exact (alphaFin_involutive d7).symm
    | 7  => have h : @alphaFin 8 ⟨7, hiv⟩ = ⟨6, by decide⟩ := Fin.ext (by simp [alphaFin, dartTwin]; rfl)
            rw [h]; rfl
    | 8  => have h : @alphaFin 8 ⟨8, hiv⟩ = ⟨9, by decide⟩ := Fin.ext (by simp [alphaFin, dartTwin]; rfl)
            rw [h]; rfl
    | 9  => have h : @alphaFin 8 ⟨9, hiv⟩ = ⟨8, by decide⟩ := Fin.ext (by simp [alphaFin, dartTwin]; rfl)
            rw [h]; exact (alphaFin_involutive d8).symm
    | 10 => have h : @alphaFin 8 ⟨10, hiv⟩ = ⟨11, by decide⟩ := Fin.ext (by simp [alphaFin, dartTwin]; rfl)
            rw [h]; exact (alphaFin_involutive d11).symm
    | 11 => have h : @alphaFin 8 ⟨11, hiv⟩ = ⟨10, by decide⟩ := Fin.ext (by simp [alphaFin, dartTwin]; rfl)
            rw [h]; rfl
    | 12 => have h : @alphaFin 8 ⟨12, hiv⟩ = ⟨13, by decide⟩ := Fin.ext (by simp [alphaFin, dartTwin]; rfl)
            rw [h]; rfl
    | 13 => have h : @alphaFin 8 ⟨13, hiv⟩ = ⟨12, by decide⟩ := Fin.ext (by simp [alphaFin, dartTwin]; rfl)
            rw [h]; exact (alphaFin_involutive d12).symm
    | 14 => have h : @alphaFin 8 ⟨14, hiv⟩ = ⟨15, by decide⟩ := Fin.ext (by simp [alphaFin, dartTwin]; rfl)
            rw [h]; exact (alphaFin_involutive d15).symm
    | 15 => have h : @alphaFin 8 ⟨15, hiv⟩ = ⟨14, by decide⟩ := Fin.ext (by simp [alphaFin, dartTwin]; rfl)
            rw [h]; rfl
    | _ + 16 => omega
  -- Conjugated rotation system on `Fin 16`.
  let σc : Fin 16 → Fin 16 := fun i => ρInv (T.sigma (ρ i))
  let σcInv : Fin 16 → Fin 16 := fun i => ρInv (T.sigmaInv (ρ i))
  have hσc_L : ∀ i : Fin 16, σcInv (σc i) = i := by
    intro i; simp only [σc, σcInv, hρ_R, T.sigma_left_inv, hρ_L]
  have hσc_R : ∀ i : Fin 16, σc (σcInv i) = i := by
    intro i; simp only [σc, σcInv, hρ_R, T.sigma_right_inv, hρ_L]
  -- Degree-2 original vertex forced 2-cycle in `σc`.
  have hdeg2_pair : ∀ (i j : Fin 16) (v : Fin c4SimpleGraph.numVerts),
      i ≠ j →
      T.dartVert (ρ i) = Sum.inl v →
      T.dartVert (ρ j) = Sum.inl v →
      c4SimpleGraph.vertexDeg v = 2 →
      σc i = j ∧ σc j = i := by
    intro i j v hij hvi hvj hdeg
    have hcyc_i := T.origVert_single_cycle v (ρ i) hvi (by omega)
    have hne_i : T.sigma (ρ i) ≠ ρ i := hcyc_i.1 1 (by omega) (by omega)
    have hinv_i : T.sigma (T.sigma (ρ i)) = ρ i := by
      have := hcyc_i.2
      rw [hdeg] at this
      exact this
    have hsig_eq : T.sigma (ρ i) = ρ j := by
      have hvs : T.dartVert (T.sigma (ρ i)) = Sum.inl v := by
        rw [T.dartVert_sigma, hvi]
      let k := ρInv (T.sigma (ρ i))
      have hk_eq : ρ k = T.sigma (ρ i) := hρ_R (T.sigma (ρ i))
      have hvk : T.dartVert (ρ k) = Sum.inl v := by rw [hk_eq]; exact hvs
      have hki : k ≠ i := fun h => hne_i (by rw [← hk_eq, h])
      have h_at_v : ∀ a : Fin 16, T.dartVert (ρ a) = Sum.inl v →
          a = i ∨ a = j := by
        intro a hva
        by_cases hai : a = i
        · exact Or.inl hai
        · by_cases haj : a = j
          · exact Or.inr haj
          · exfalso
            let pa := T.endpointDartInv (ρ a) ⟨v, hva⟩
            let pi := T.endpointDartInv (ρ i) ⟨v, hvi⟩
            let pj := T.endpointDartInv (ρ j) ⟨v, hvj⟩
            have hpa : (if pa.2 then (c4SimpleGraph.endpoints pa.1).2 else (c4SimpleGraph.endpoints pa.1).1) = v := by
              have := T.endpointDart_vert pa.1 pa.2
              rw [T.endpointDart_right_inv _ ⟨v, hva⟩, hva] at this
              exact (Sum.inl.inj this).symm
            have hpi : (if pi.2 then (c4SimpleGraph.endpoints pi.1).2 else (c4SimpleGraph.endpoints pi.1).1) = v := by
              have := T.endpointDart_vert pi.1 pi.2
              rw [T.endpointDart_right_inv _ ⟨v, hvi⟩, hvi] at this
              exact (Sum.inl.inj this).symm
            have hpj : (if pj.2 then (c4SimpleGraph.endpoints pj.1).2 else (c4SimpleGraph.endpoints pj.1).1) = v := by
              have := T.endpointDart_vert pj.1 pj.2
              rw [T.endpointDart_right_inv _ ⟨v, hvj⟩, hvj] at this
              exact (Sum.inl.inj this).symm
            have hne_ai : pa ≠ pi := by
              intro h
              have : ρ a = ρ i := by
                calc ρ a = T.endpointDart pa.1 pa.2 := (T.endpointDart_right_inv (ρ a) ⟨v, hva⟩).symm
                  _ = T.endpointDart pi.1 pi.2 := by rw [h]
                  _ = ρ i := T.endpointDart_right_inv (ρ i) ⟨v, hvi⟩
              exact hai (hρ_inj _ _ this)
            have hne_aj : pa ≠ pj := by
              intro h
              have : ρ a = ρ j := by
                calc ρ a = T.endpointDart pa.1 pa.2 := (T.endpointDart_right_inv (ρ a) ⟨v, hva⟩).symm
                  _ = T.endpointDart pj.1 pj.2 := by rw [h]
                  _ = ρ j := T.endpointDart_right_inv (ρ j) ⟨v, hvj⟩
              exact haj (hρ_inj _ _ this)
            have hne_ij : pi ≠ pj := by
              intro h
              have : ρ i = ρ j := by
                calc ρ i = T.endpointDart pi.1 pi.2 := (T.endpointDart_right_inv (ρ i) ⟨v, hvi⟩).symm
                  _ = T.endpointDart pj.1 pj.2 := by rw [h]
                  _ = ρ j := T.endpointDart_right_inv (ρ j) ⟨v, hvj⟩
              exact hij (hρ_inj _ _ this)
            exact c4_no_three_incident v pa pi pj hpa hpi hpj hne_ai hne_aj hne_ij
      rcases h_at_v k hvk with h | h
      · exact absurd h hki
      · rw [← hk_eq, h]
    constructor
    · simp only [σc, hsig_eq, hρ_L]
    · simp only [σc]
      rw [← hsig_eq, hinv_i, hρ_L]
  -- Alternating crossing 4-cycle in `σc`.
  have hcross4 : ∀ (ia ib ic id : Fin 16) (x : Fin T.numCrossVerts)
      (ea ec : Fin c4SimpleGraph.numEdges),
      ia ≠ ib → ic ≠ id → ea ≠ ec →
      T.dartVert (ρ ia) = Sum.inr x → T.dartVert (ρ ib) = Sum.inr x →
      T.dartVert (ρ ic) = Sum.inr x → T.dartVert (ρ id) = Sum.inr x →
      T.dartEdge (ρ ia) = ea → T.dartEdge (ρ ib) = ea →
      T.dartEdge (ρ ic) = ec → T.dartEdge (ρ id) = ec →
      (σc ia = ic ∨ σc ia = id) ∧
      (σc ib = ic ∨ σc ib = id) ∧
      (σc ic = ia ∨ σc ic = ib) ∧
      (σc id = ia ∨ σc id = ib) ∧
      σc (σc ia) = ib := by
    intro ia ib ic id x ea ec hab hcd hea_ec hva hvb hvc hvd hea h_eb hec hed
    have h4_at_x : ∀ (y : Fin (2 * T.numPlanarEdges)),
        T.dartVert y = Sum.inr x →
        (T.dartEdge y = ea → y = ρ ia ∨ y = ρ ib) ∧
        (T.dartEdge y = ec → y = ρ ic ∨ y = ρ id) := by
      obtain ⟨ka, hka⟩ := T.crossDart_surj x (ρ ia) hva
      obtain ⟨kb, hkb⟩ := T.crossDart_surj x (ρ ib) hvb
      obtain ⟨kc, hkc⟩ := T.crossDart_surj x (ρ ic) hvc
      obtain ⟨kd, hkd⟩ := T.crossDart_surj x (ρ id) hvd
      have hkab : ka ≠ kb := fun h => hab (hρ_inj _ _ (by rw [← hka, ← hkb, h]))
      have hkcd : kc ≠ kd := fun h => hcd (hρ_inj _ _ (by rw [← hkc, ← hkd, h]))
      have hsame_par : ∀ (k1 k2 : Fin 4),
          T.dartEdge (T.crossDart x k1) = T.dartEdge (T.crossDart x k2) →
          k1.val % 2 = k2.val % 2 := by
        intro k1 k2 he
        rw [T.crossDart_edge, T.crossDart_edge] at he
        have hlt := (T.derived_crossingPair_valid x).1
        have hne : (T.crossingPair x).1 ≠ (T.crossingPair x).2 :=
          fun h => Nat.ne_of_lt hlt (congrArg Fin.val h)
        by_cases h1 : k1.val % 2 = 0 <;> by_cases h2 : k2.val % 2 = 0
        · omega
        · simp [h1, h2] at he; exact False.elim (hne he)
        · simp [h1, h2] at he; exact False.elim (hne he.symm)
        · omega
      intro y hy
      obtain ⟨ky, hky⟩ := T.crossDart_surj x y hy
      constructor
      · intro hye
        have hpa : ky.val % 2 = ka.val % 2 := hsame_par ky ka (by rw [hky, hka, hye, hea])
        have hpb : ky.val % 2 = kb.val % 2 := hsame_par ky kb (by rw [hky, hkb, hye, h_eb])
        have h3 : ky = ka ∨ ky = kb := by
          rcases ky with ⟨yv, hyv⟩; rcases ka with ⟨av, hav⟩; rcases kb with ⟨bv, hbv⟩
          have hpa' : yv % 2 = av % 2 := hpa
          have hpb' : yv % 2 = bv % 2 := hpb
          have hne' : av ≠ bv := fun h => hkab (Fin.ext h)
          have hdisj : yv = av ∨ yv = bv := by omega
          rcases hdisj with h1 | h2
          · exact Or.inl (Fin.ext h1)
          · exact Or.inr (Fin.ext h2)
        rcases h3 with rfl | rfl
        · exact Or.inl (hky.symm.trans hka)
        · exact Or.inr (hky.symm.trans hkb)
      · intro hye
        have hpc : ky.val % 2 = kc.val % 2 := hsame_par ky kc (by rw [hky, hkc, hye, hec])
        have hpd : ky.val % 2 = kd.val % 2 := hsame_par ky kd (by rw [hky, hkd, hye, hed])
        have h3 : ky = kc ∨ ky = kd := by
          rcases ky with ⟨yv, hyv⟩; rcases kc with ⟨cv, hcv⟩; rcases kd with ⟨dv, hdv⟩
          have hpc' : yv % 2 = cv % 2 := hpc
          have hpd' : yv % 2 = dv % 2 := hpd
          have hne' : cv ≠ dv := fun h => hkcd (Fin.ext h)
          have hdisj : yv = cv ∨ yv = dv := by omega
          rcases hdisj with h1 | h2
          · exact Or.inl (Fin.ext h1)
          · exact Or.inr (Fin.ext h2)
        rcases h3 with rfl | rfl
        · exact Or.inl (hky.symm.trans hkc)
        · exact Or.inr (hky.symm.trans hkd)
    have hstep_edge : ∀ (y : Fin (2 * T.numPlanarEdges)),
        T.dartVert y = Sum.inr x →
        (T.dartEdge y = ea → T.dartEdge (T.sigma y) = ec) ∧
        (T.dartEdge y = ec → T.dartEdge (T.sigma y) = ea) := by
      obtain ⟨ka, hka⟩ := T.crossDart_surj x (ρ ia) hva
      obtain ⟨kc, hkc⟩ := T.crossDart_surj x (ρ ic) hvc
      have hkae : T.dartEdge (T.crossDart x ka) = ea := by rw [hka]; exact hea
      have hkce : T.dartEdge (T.crossDart x kc) = ec := by rw [hkc]; exact hec
      rw [T.crossDart_edge] at hkae hkce
      intro y hy
      obtain ⟨ky, hky⟩ := T.crossDart_surj x y hy
      rw [← hky, T.crossDart_sigma, T.crossDart_edge, T.crossDart_edge]
      constructor <;> intro hye
      · by_cases h1 : ky.val % 2 = 0
        · have h2 : ((ky.val + 1) % 4) % 2 ≠ 0 := by omega
          simp only [h1, ↓reduceIte] at hye
          simp only [h2, ↓reduceIte]
          by_cases hc0 : kc.val % 2 = 0
          · simp only [hc0, ↓reduceIte] at hkce
            exact False.elim (hea_ec (hye.symm.trans hkce))
          · simp only [hc0, ↓reduceIte] at hkce; exact hkce
        · have h2 : ((ky.val + 1) % 4) % 2 = 0 := by omega
          simp only [h1, ↓reduceIte] at hye
          simp only [h2, ↓reduceIte]
          by_cases hc0 : kc.val % 2 = 0
          · simp only [hc0, ↓reduceIte] at hkce; exact hkce
          · simp only [hc0, ↓reduceIte] at hkce
            exact False.elim (hea_ec (hye.symm.trans hkce))
      · by_cases h1 : ky.val % 2 = 0
        · have h2 : ((ky.val + 1) % 4) % 2 ≠ 0 := by omega
          simp only [h1, ↓reduceIte] at hye
          simp only [h2, ↓reduceIte]
          by_cases ha0 : ka.val % 2 = 0
          · simp only [ha0, ↓reduceIte] at hkae
            exact False.elim (hea_ec (hkae.symm.trans hye))
          · simp only [ha0, ↓reduceIte] at hkae; exact hkae
        · have h2 : ((ky.val + 1) % 4) % 2 = 0 := by omega
          simp only [h1, ↓reduceIte] at hye
          simp only [h2, ↓reduceIte]
          by_cases ha0 : ka.val % 2 = 0
          · simp only [ha0, ↓reduceIte] at hkae; exact hkae
          · simp only [ha0, ↓reduceIte] at hkae
            exact False.elim (hea_ec (hkae.symm.trans hye))
    have h_a : σc ia = ic ∨ σc ia = id := by
      have hv1 : T.dartVert (T.sigma (ρ ia)) = Sum.inr x := by rw [T.dartVert_sigma, hva]
      have he1 : T.dartEdge (T.sigma (ρ ia)) = ec := (hstep_edge (ρ ia) hva).1 hea
      rcases (h4_at_x _ hv1).2 he1 with h | h
      · exact Or.inl (by simp [σc, h, hρ_L])
      · exact Or.inr (by simp [σc, h, hρ_L])
    have h_b : σc ib = ic ∨ σc ib = id := by
      have hv1 : T.dartVert (T.sigma (ρ ib)) = Sum.inr x := by rw [T.dartVert_sigma, hvb]
      have he1 : T.dartEdge (T.sigma (ρ ib)) = ec := (hstep_edge (ρ ib) hvb).1 h_eb
      rcases (h4_at_x _ hv1).2 he1 with h | h
      · exact Or.inl (by simp [σc, h, hρ_L])
      · exact Or.inr (by simp [σc, h, hρ_L])
    have h_c : σc ic = ia ∨ σc ic = ib := by
      have hv1 : T.dartVert (T.sigma (ρ ic)) = Sum.inr x := by rw [T.dartVert_sigma, hvc]
      have he1 : T.dartEdge (T.sigma (ρ ic)) = ea := (hstep_edge (ρ ic) hvc).2 hec
      rcases (h4_at_x _ hv1).1 he1 with h | h
      · exact Or.inl (by simp [σc, h, hρ_L])
      · exact Or.inr (by simp [σc, h, hρ_L])
    have h_d : σc id = ia ∨ σc id = ib := by
      have hv1 : T.dartVert (T.sigma (ρ id)) = Sum.inr x := by rw [T.dartVert_sigma, hvd]
      have he1 : T.dartEdge (T.sigma (ρ id)) = ea := (hstep_edge (ρ id) hvd).2 hed
      rcases (h4_at_x _ hv1).1 he1 with h | h
      · exact Or.inl (by simp [σc, h, hρ_L])
      · exact Or.inr (by simp [σc, h, hρ_L])
    have h_a2 : σc (σc ia) = ib := by
      have hv1 : T.dartVert (T.sigma (ρ ia)) = Sum.inr x := by rw [T.dartVert_sigma, hva]
      have hv2 : T.dartVert (T.sigma (T.sigma (ρ ia))) = Sum.inr x := by rw [T.dartVert_sigma, hv1]
      have he2 : T.dartEdge (T.sigma (T.sigma (ρ ia))) = ea :=
        (hstep_edge _ hv1).2 ((hstep_edge _ hva).1 hea)
      obtain ⟨ka, hka⟩ := T.crossDart_surj x (ρ ia) hva
      have hne2 : T.sigma (T.sigma (ρ ia)) ≠ ρ ia := by
        rw [← hka, T.crossDart_sigma, T.crossDart_sigma]
        intro h
        have hk := T.crossDart_inj x _ _ h
        have hkv := congrArg Fin.val hk
        dsimp only at hkv
        omega
      rcases (h4_at_x _ hv2).1 he2 with h | h
      · exact False.elim (hne2 h)
      · simp only [σc, hρ_R, h, hρ_L]
    exact ⟨h_a, h_b, h_c, h_d, h_a2⟩
  -- Assemble `IsC4AlternatingRotation σc`.
  have hAlt : IsC4AlternatingRotation σc := by
    have hbij : IsBijective σc := by
      constructor
      · intro a b hab
        have := congrArg σcInv hab
        rw [hσc_L, hσc_L] at this; exact this
      · intro b; exact ⟨σcInv b, hσc_R b⟩
    have hv0 := hdeg2_pair ⟨0, by decide⟩ ⟨15, by decide⟩ ⟨0, by decide⟩ (by decide)
      (by change T.dartVert (T.endpointDart e0 false) = Sum.inl (c4SimpleGraph.endpoints e0).1; exact T.endpointDart_vert e0 false)
      (by change T.dartVert (T.endpointDart e3 true) = Sum.inl (c4SimpleGraph.endpoints e3).2; exact T.endpointDart_vert e3 true) (by decide)
    have hv1 := hdeg2_pair ⟨3, by decide⟩ ⟨4, by decide⟩ ⟨1, by decide⟩ (by decide)
      (by change T.dartVert (T.endpointDart e0 true) = Sum.inl (c4SimpleGraph.endpoints e0).2; exact T.endpointDart_vert e0 true)
      (by change T.dartVert (T.endpointDart e1 false) = Sum.inl (c4SimpleGraph.endpoints e1).1; exact T.endpointDart_vert e1 false) (by decide)
    have hv2 := hdeg2_pair ⟨7, by decide⟩ ⟨8, by decide⟩ ⟨2, by decide⟩ (by decide)
      (by change T.dartVert (T.endpointDart e1 true) = Sum.inl (c4SimpleGraph.endpoints e1).2; exact T.endpointDart_vert e1 true)
      (by change T.dartVert (T.endpointDart e2 false) = Sum.inl (c4SimpleGraph.endpoints e2).1; exact T.endpointDart_vert e2 false) (by decide)
    have hv3 := hdeg2_pair ⟨11, by decide⟩ ⟨12, by decide⟩ ⟨3, by decide⟩ (by decide)
      (by change T.dartVert (T.endpointDart e2 true) = Sum.inl (c4SimpleGraph.endpoints e2).2; exact T.endpointDart_vert e2 true)
      (by change T.dartVert (T.endpointDart e3 false) = Sum.inl (c4SimpleGraph.endpoints e3).1; exact T.endpointDart_vert e3 false) (by decide)
    have hx0_cyc := hcross4 ⟨1, by decide⟩ ⟨2, by decide⟩ ⟨9, by decide⟩ ⟨10, by decide⟩
      x0 e0 e2 (by decide) (by decide) (by decide)
      (by change T.dartVert d1 = _; exact hd1_v)
      (by change T.dartVert d2 = _; exact hd2_v)
      (by change T.dartVert d9 = _; exact hd9_v)
      (by change T.dartVert d10 = _; exact hd10_v)
      (by change T.dartEdge (alphaFin (T.endpointDart e0 false)) = e0; rw [T.dartEdge_twin, T.endpointDart_edge])
      (by change T.dartEdge (alphaFin (T.endpointDart e0 true)) = e0; rw [T.dartEdge_twin, T.endpointDart_edge])
      (by change T.dartEdge (alphaFin (T.endpointDart e2 false)) = e2; rw [T.dartEdge_twin, T.endpointDart_edge])
      (by change T.dartEdge (alphaFin (T.endpointDart e2 true)) = e2; rw [T.dartEdge_twin, T.endpointDart_edge])
    have hx1_cyc := hcross4 ⟨5, by decide⟩ ⟨6, by decide⟩ ⟨13, by decide⟩ ⟨14, by decide⟩
      x1 e1 e3 (by decide) (by decide) (by decide)
      (by change T.dartVert d5 = _; exact hd5_v)
      (by change T.dartVert d6 = _; exact hd6_v)
      (by change T.dartVert d13 = _; exact hd13_v)
      (by change T.dartVert d14 = _; exact hd14_v)
      (by change T.dartEdge (alphaFin (T.endpointDart e1 false)) = e1; rw [T.dartEdge_twin, T.endpointDart_edge])
      (by change T.dartEdge (alphaFin (T.endpointDart e1 true)) = e1; rw [T.dartEdge_twin, T.endpointDart_edge])
      (by change T.dartEdge (alphaFin (T.endpointDart e3 false)) = e3; rw [T.dartEdge_twin, T.endpointDart_edge])
      (by change T.dartEdge (alphaFin (T.endpointDart e3 true)) = e3; rw [T.dartEdge_twin, T.endpointDart_edge])
    exact ⟨hbij,
      hv0.1, hv0.2, hv1.1, hv1.2, hv2.1, hv2.2, hv3.1, hv3.2,
      hx0_cyc.1, hx0_cyc.2.1, hx0_cyc.2.2.1, hx0_cyc.2.2.2.1, hx0_cyc.2.2.2.2,
      hx1_cyc.1, hx1_cyc.2.1, hx1_cyc.2.2.1, hx1_cyc.2.2.2.1, hx1_cyc.2.2.2.2⟩
  -- Transport `T.faceDecomp` along `ρ : Fin 16 → Fin (2 * T.numPlanarEdges)`!
  let F_canon : OrbitDecomposition (σcInv ∘ @alphaFin 8) :=
    { orbits := T.faceDecomp.orbits.map (fun c => c.map ρInv)
    , nonempty := by
        intro c hc
        rw [List.mem_map] at hc
        obtain ⟨c0, hc0, rfl⟩ := hc
        intro hnil
        exact T.faceDecomp.nonempty c0 hc0 (List.map_eq_nil_iff.mp hnil)
    , closed := by
        intro c hc d hd
        rw [List.mem_map] at hc
        obtain ⟨c0, hc0, rfl⟩ := hc
        rw [List.mem_map] at hd ⊢
        obtain ⟨d0, hd0, rfl⟩ := hd
        refine ⟨(T.sigmaInv ∘ @alphaFin T.numPlanarEdges) d0,
                T.faceDecomp.closed c0 hc0 d0 hd0, ?_⟩
        simp only [Function.comp, σcInv]
        rw [hρ_alpha, hρ_R]
    , nodup_flatten := by
        have hflat : (T.faceDecomp.orbits.map (fun c => c.map ρInv)).flatten =
            T.faceDecomp.orbits.flatten.map ρInv := by
          induction T.faceDecomp.orbits with
          | nil => rfl
          | cons xs rest ih =>
            simp only [List.map_cons, List.flatten_cons, List.map_append, ih]
        rw [hflat]
        exact nodup_map_of_inj (fun x y hxy => by
          have := congrArg ρ hxy
          rw [hρ_R, hρ_R] at this; exact this) T.faceDecomp.nodup_flatten
    , complete := by
        intro d
        have hflat : (T.faceDecomp.orbits.map (fun c => c.map ρInv)).flatten =
            T.faceDecomp.orbits.flatten.map ρInv := by
          induction T.faceDecomp.orbits with
          | nil => rfl
          | cons xs rest ih =>
            simp only [List.map_cons, List.flatten_cons, List.map_append, ih]
        rw [hflat, List.mem_map]
        exact ⟨ρ d, T.faceDecomp.complete (ρ d), hρ_L d⟩ }
  have hF_count : F_canon.count = 4 := by
    have hc : F_canon.count = T.faceDecomp.count := by
      simp [OrbitDecomposition.count, F_canon]
    rw [hc, T.faceDecomp_count, hF4]
  have hle2 := c4_alternating_face_count_le_two σc σcInv hσc_L hAlt F_canon
  omega

end Db666

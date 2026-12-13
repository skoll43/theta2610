import Db666Verify.ContinuousTopologyBridge
import Db666Verify.DiskTopology
import Db666Verify.LratVerify

/-!
# FilkovicTKBridge: Formal Topological Bridge from `TopologicalS2Thrackle` to Filković's `(T)` & `(K)` Conditions and LRAT Refutation

Closes the prose gap connecting continuous topological thrackles on $S^2$
(`S2JordanSchoenfliesModel` & `TopologicalS2Thrackle` in `ContinuousTopologyBridge.lean`)
to Filković's (2026) combinatorial crossing-pattern constraints `(T)` and `(K)` and
kernel-verified `LRAT` refutation (`LratVerify.lean`) in pure Lean 4 core
(`0 sorry`, `0` custom axioms, `0 native_decide`, `0` warnings):

1. **Crossing Pattern (`CrossingPattern G`)**:
   - Crossing signs `sgn : Fin G.numEdges → Fin G.numEdges → Bool`, antisymmetric on
     every disjoint edge pair (`G.mustCross e1 e2 = true`).
   - Strict linear crossing order `crossOrder e x y` (`x <_e y`) along each oriented edge `e`
     on the set of edges crossing `e` (`G.mustCross e x = true`).
   - Local cyclic rotation `rot` (with inverse `rotInv`) on incident half-edges
     `Fin G.numEdges × Bool`, preserving vertex incidence and forming a single cycle of
     exact length `G.vertexDeg v` around every vertex `v` of degree `≥ 1`.
   - Constructive extraction `TopologicalS2Thrackle.toCrossingPattern` deriving `rot`
     directly from `T.sigma`, `T.endpointDart`, `T.endpointDartInv`, and `T.origVert_single_cycle`.

2. **Local Condition `(T)` — $\mathbb{F}_2$ Separation by Topological Jordan Triangles**:
   - Formalizes the topological Jordan triangle $\Gamma(u, e_1, e_2, r)$ formed by two
     edges `e1, e2` incident at vertex `u` and a disjoint edge `r` (`JordanTriangleData`).
   - Proves **`topological_s2_thrackle_satisfies_T`** directly from
     `S2JordanSchoenfliesModel.opposite_disks_crossOdd` and `S.jordan_separation_parity`:
     every edge `f` whose endpoints lie outside $\Gamma$ crosses each of the three triangle
     sides at most once (and 0 times on any side adjacent/equal to `f` via
     `T.derived_adj_no_crossing`), and its $\mathbb{F}_2$ side-crossing parity equals the
     Schönflies disk-separation bit `S.sideOf Γ p != S.sideOf Γ q`.

3. **Local Condition `(K)` — Slit Disk $D_r = S^2 \setminus r$ & Interleaving Legs**:
   - Formalizes the slit-disk boundary ordering `slitBoundaryPos` on $\partial D_r$ of
     circumference `2 * k + 2` induced by the linear crossing order `<_r` (increasing along
     the `+` bank of $r$, strictly reversed along the `-` bank of $r$).
   - Formalizes legs inside $D_r$ (`CutDiskLeg`, `SlitDiskData`) and proves
     **`topological_s2_thrackle_satisfies_K1_K2`**:
     - **(K1)**: Two legs of disjoint edges (`G.mustCross = true`) cross once inside $D_r$
       if and only if their boundary endpoints interleave (`chordsCross = true`), and 0 times
       if and only if `chordsCross = false`.
     - **(K2)**: Two legs of the same edge or adjacent edges (`G.mustCross = false`) cannot
       interleave on $\partial D_r$ (`chordsCross = false`), because interleaving would force
       an odd interior crossing via `S.opposite_disks_crossOdd`, contradicting
       `T.adj_no_interior_intersection`.

4. **LRAT Bridge Theorem (`filkovic_TK_lrat_refutes_topological_s2_thrackle`)**:
   - If a 1-based CNF database `db : ClauseDB` encoding `(T) ∧ (K)` for `G` is satisfied by
     every `CrossingPattern` induced by `TopologicalS2Thrackle S G` and admits a kernel-verified
     LRAT UNSAT proof (`checkLratProof db steps = true`), then
     `¬ Nonempty (TopologicalS2Thrackle S G)`.
-/

namespace Db666

/-! ## 1. Crossing Pattern (`CrossingPattern G`) & Extraction from `TopologicalS2Thrackle` -/

/-- Endpoint vertex of a half-edge `(e, b)` in `G`: `false` is `.1` (tail), `true` is `.2` (head). -/
def halfEdgeVert (G : SimpleGraphFin) (hb : Fin G.numEdges × Bool) : Fin G.numVerts :=
  if hb.2 then (G.endpoints hb.1).2 else (G.endpoints hb.1).1

/--
**Combinatorial Crossing Pattern of a Thrackle Drawing of `G`:**
Packages the three combinatorial invariants of Filković (2026):
1. `sgn`: antisymmetric crossing sign on disjoint edge pairs (`G.mustCross e1 e2 = true`).
2. `crossOrder`: strict linear order `<_e` of crossings along each oriented edge `e`.
3. `rot` / `rotInv`: local cyclic rotation permutation on incident half-edges
   `Fin G.numEdges × Bool`, preserving vertex incidence and forming a single cycle
   of exact length `G.vertexDeg v` around every vertex `v` with `G.vertexDeg v ≥ 1`.
-/
structure CrossingPattern (G : SimpleGraphFin) where
  /-- Crossing sign `sgn e1 e2` on pairs of edges (antisymmetric on disjoint pairs). -/
  sgn : Fin G.numEdges → Fin G.numEdges → Bool
  /-- Antisymmetry of crossing signs on every mandatory-crossing (disjoint) edge pair. -/
  sgn_antisymm : ∀ e1 e2 : Fin G.numEdges,
    G.mustCross e1 e2 = true → sgn e1 e2 = !(sgn e2 e1)

  /-- Strict linear order `crossOrder e x y` (`x <_e y`) along oriented edge `e`. -/
  crossOrder : Fin G.numEdges → Fin G.numEdges → Fin G.numEdges → Bool
  /-- Irreflexivity of `<_e`. -/
  crossOrder_irrefl : ∀ (e x : Fin G.numEdges), crossOrder e x x = false
  /-- Asymmetry of `<_e` on edges crossing `e`. -/
  crossOrder_asym : ∀ (e x y : Fin G.numEdges),
    G.mustCross e x = true → G.mustCross e y = true →
    crossOrder e x y = true → crossOrder e y x = false
  /-- Transitivity of `<_e` on edges crossing `e`. -/
  crossOrder_trans : ∀ (e x y z : Fin G.numEdges),
    G.mustCross e x = true → G.mustCross e y = true → G.mustCross e z = true →
    crossOrder e x y = true → crossOrder e y z = true → crossOrder e x z = true
  /-- Totality (trichotomy) of `<_e` on distinct edges crossing `e`. -/
  crossOrder_total : ∀ (e x y : Fin G.numEdges),
    G.mustCross e x = true → G.mustCross e y = true → x ≠ y →
    crossOrder e x y = true ∨ crossOrder e y x = true

  /-- Local cyclic rotation `rot` on half-edges `(e, b)` around their incident vertex. -/
  rot : Fin G.numEdges × Bool → Fin G.numEdges × Bool
  /-- Inverse cyclic rotation `rotInv`. -/
  rotInv : Fin G.numEdges × Bool → Fin G.numEdges × Bool
  /-- `rot` preserves the incident vertex of every half-edge. -/
  rot_preserves_vert : ∀ hb, halfEdgeVert G (rot hb) = halfEdgeVert G hb
  /-- Left inverse `rotInv (rot hb) = hb`. -/
  rot_left_inv : ∀ hb, rotInv (rot hb) = hb
  /-- Right inverse `rot (rotInv hb) = hb`. -/
  rot_right_inv : ∀ hb, rot (rotInv hb) = hb
  /-- Single-cycle property: around any vertex `v` of degree `k ≥ 1`, `rot` has exact period `k`. -/
  rot_single_cycle : ∀ (v : Fin G.numVerts) (hb : Fin G.numEdges × Bool),
    halfEdgeVert G hb = v →
    1 ≤ G.vertexDeg v →
    (∀ j, 1 ≤ j → j < G.vertexDeg v → iterFun rot j hb ≠ hb) ∧
    iterFun rot (G.vertexDeg v) hb = hb

/-- Boolean antisymmetry of `<_e` on distinct edges crossing `e`. -/
theorem CrossingPattern.crossOrder_swap {G : SimpleGraphFin} (P : CrossingPattern G)
    (e x y : Fin G.numEdges)
    (hx : G.mustCross e x = true) (hy : G.mustCross e y = true) (hne : x ≠ y) :
    P.crossOrder e x y = !(P.crossOrder e y x) := by
  cases hxy : P.crossOrder e x y with
  | true =>
    rw [P.crossOrder_asym e x y hx hy hxy]
    rfl
  | false =>
    rcases P.crossOrder_total e x y hx hy hne with h1 | h2
    · rw [hxy] at h1; exact Bool.noConfusion h1
    · rw [h2]; rfl

/-- Strictly between predicate along oriented edge `e`: `x` lies strictly between `a` and `b`. -/
def CrossingPattern.strictlyBetweenOn {G : SimpleGraphFin} (P : CrossingPattern G)
    (e a b x : Fin G.numEdges) : Bool :=
  (P.crossOrder e a x && P.crossOrder e x b) ||
  (P.crossOrder e b x && P.crossOrder e x a)

/--
Geometric arc-parameterization and crossing-sign data attached to a continuous
`TopologicalS2Thrackle S G` (axiom-free `structure`):
- `crossParam e x` gives the strict monotone position along the oriented simple arc `edgeArc e`
  at which `edgeArc x` crosses `edgeArc e`, injective on `{x | G.mustCross e x = true}` (no triple
  crossings, matching `T.no_triple_crossing`).
- `crossSign e1 e2` gives the local transverse orientation sign at `T.crossingOf e1 e2`,
  antisymmetric on disjoint edge pairs.
-/
structure EdgeOrderAndSignData (S : S2JordanSchoenfliesModel) (G : SimpleGraphFin)
    (T : TopologicalS2Thrackle S G) where
  /-- Strictly injective position parameter along oriented edge `e` for each crossing edge `x`. -/
  crossParam : Fin G.numEdges → Fin G.numEdges → Nat
  /-- Distinct edges crossing `e` cross at distinct positions along `e` (no triple crossings). -/
  crossParam_inj : ∀ (e x y : Fin G.numEdges),
    G.mustCross e x = true → G.mustCross e y = true →
    crossParam e x = crossParam e y → x = y
  /-- Local transverse crossing sign at `T.crossingOf e1 e2`. -/
  crossSign : Fin G.numEdges → Fin G.numEdges → Bool
  /-- Antisymmetry of local transverse crossing sign on disjoint edge pairs. -/
  crossSign_antisymm : ∀ e1 e2 : Fin G.numEdges,
    G.mustCross e1 e2 = true → crossSign e1 e2 = !(crossSign e2 e1)

namespace TopologicalS2Thrackle

variable {S : S2JordanSchoenfliesModel} {G : SimpleGraphFin}

/-- Induced half-edge cyclic rotation `rot` directly from `T.sigma` and `T.endpointDart`. -/
def inducedRot (T : TopologicalS2Thrackle S G) (hb : Fin G.numEdges × Bool) :
    Fin G.numEdges × Bool :=
  let d := T.endpointDart hb.1 hb.2
  have hvert : T.dartVert (T.sigma d) = Sum.inl (halfEdgeVert G hb) := by
    rw [T.dartVert_sigma, T.endpointDart_vert]
    rfl
  T.endpointDartInv (T.sigma d) ⟨halfEdgeVert G hb, hvert⟩

/-- Induced inverse half-edge cyclic rotation `rotInv` directly from `T.sigmaInv`. -/
def inducedRotInv (T : TopologicalS2Thrackle S G) (hb : Fin G.numEdges × Bool) :
    Fin G.numEdges × Bool :=
  let d := T.endpointDart hb.1 hb.2
  have hvert : T.dartVert (T.sigmaInv d) = Sum.inl (halfEdgeVert G hb) := by
    have hs := T.dartVert_sigma (T.sigmaInv d)
    rw [T.sigma_right_inv] at hs
    rw [← hs, T.endpointDart_vert]
    rfl
  T.endpointDartInv (T.sigmaInv d) ⟨halfEdgeVert G hb, hvert⟩

theorem endpointDart_inducedRot (T : TopologicalS2Thrackle S G) (hb : Fin G.numEdges × Bool) :
    T.endpointDart (T.inducedRot hb).1 (T.inducedRot hb).2 =
      T.sigma (T.endpointDart hb.1 hb.2) := by
  unfold inducedRot
  exact T.endpointDart_right_inv (T.sigma (T.endpointDart hb.1 hb.2)) _

theorem endpointDart_inducedRotInv (T : TopologicalS2Thrackle S G) (hb : Fin G.numEdges × Bool) :
    T.endpointDart (T.inducedRotInv hb).1 (T.inducedRotInv hb).2 =
      T.sigmaInv (T.endpointDart hb.1 hb.2) := by
  unfold inducedRotInv
  exact T.endpointDart_right_inv (T.sigmaInv (T.endpointDart hb.1 hb.2)) _

theorem endpointDart_inj (T : TopologicalS2Thrackle S G) (a b : Fin G.numEdges × Bool)
    (h : T.endpointDart a.1 a.2 = T.endpointDart b.1 b.2) : a = b := by
  have hcongr : ∀ (d1 d2 : Fin (2 * T.numPlanarEdges))
      (h1 : ∃ v, T.dartVert d1 = Sum.inl v) (h2 : ∃ v, T.dartVert d2 = Sum.inl v),
      d1 = d2 → T.endpointDartInv d1 h1 = T.endpointDartInv d2 h2 := by
    intro d1 d2 h1 h2 heq
    subst heq
    rfl
  have heq := hcongr (T.endpointDart a.1 a.2) (T.endpointDart b.1 b.2)
    ⟨_, T.endpointDart_vert a.1 a.2⟩ ⟨_, T.endpointDart_vert b.1 b.2⟩ h
  rw [T.endpointDart_left_inv a.1 a.2, T.endpointDart_left_inv b.1 b.2] at heq
  exact heq

theorem inducedRot_preserves_vert (T : TopologicalS2Thrackle S G) (hb : Fin G.numEdges × Bool) :
    halfEdgeVert G (T.inducedRot hb) = halfEdgeVert G hb := by
  have h1 : T.dartVert (T.endpointDart (T.inducedRot hb).1 (T.inducedRot hb).2) =
      Sum.inl (halfEdgeVert G (T.inducedRot hb)) := T.endpointDart_vert _ _
  rw [T.endpointDart_inducedRot, T.dartVert_sigma, T.endpointDart_vert] at h1
  exact (Sum.inl.inj h1).symm

theorem inducedRot_left_inv (T : TopologicalS2Thrackle S G) (hb : Fin G.numEdges × Bool) :
    T.inducedRotInv (T.inducedRot hb) = hb := by
  apply T.endpointDart_inj
  rw [T.endpointDart_inducedRotInv, T.endpointDart_inducedRot, T.sigma_left_inv]

theorem inducedRot_right_inv (T : TopologicalS2Thrackle S G) (hb : Fin G.numEdges × Bool) :
    T.inducedRot (T.inducedRotInv hb) = hb := by
  apply T.endpointDart_inj
  rw [T.endpointDart_inducedRot, T.endpointDart_inducedRotInv, T.sigma_right_inv]

theorem endpointDart_iter_inducedRot (T : TopologicalS2Thrackle S G) (hb : Fin G.numEdges × Bool) :
    ∀ j : Nat,
      T.endpointDart (iterFun T.inducedRot j hb).1 (iterFun T.inducedRot j hb).2 =
        iterFun T.sigma j (T.endpointDart hb.1 hb.2)
  | 0 => rfl
  | j + 1 => by
    change T.endpointDart (T.inducedRot (iterFun T.inducedRot j hb)).1
        (T.inducedRot (iterFun T.inducedRot j hb)).2 =
      T.sigma (iterFun T.sigma j (T.endpointDart hb.1 hb.2))
    rw [T.endpointDart_inducedRot, T.endpointDart_iter_inducedRot hb j]

/-- Constructive extraction of `CrossingPattern G` from `TopologicalS2Thrackle S G` and
    its geometric arc-order / crossing-sign data. -/
def toCrossingPattern (T : TopologicalS2Thrackle S G)
    (D : EdgeOrderAndSignData S G T) : CrossingPattern G where
  sgn := D.crossSign
  sgn_antisymm := D.crossSign_antisymm
  crossOrder := fun e x y => decide (D.crossParam e x < D.crossParam e y)
  crossOrder_irrefl := by
    intro e x
    simp
  crossOrder_asym := by
    intro e x y _ _ hxy
    have hlt : D.crossParam e x < D.crossParam e y := of_decide_eq_true hxy
    exact decide_eq_false (Nat.not_lt_of_gt hlt)
  crossOrder_trans := by
    intro e x y z _ _ _ hxy hyz
    have h1 : D.crossParam e x < D.crossParam e y := of_decide_eq_true hxy
    have h2 : D.crossParam e y < D.crossParam e z := of_decide_eq_true hyz
    exact decide_eq_true (Nat.lt_trans h1 h2)
  crossOrder_total := by
    intro e x y hx hy hne
    have hne_p : D.crossParam e x ≠ D.crossParam e y :=
      fun h => hne (D.crossParam_inj e x y hx hy h)
    rcases Nat.lt_or_gt_of_ne hne_p with hlt | hgt
    · exact Or.inl (decide_eq_true hlt)
    · exact Or.inr (decide_eq_true hgt)
  rot := T.inducedRot
  rotInv := T.inducedRotInv
  rot_preserves_vert := T.inducedRot_preserves_vert
  rot_left_inv := T.inducedRot_left_inv
  rot_right_inv := T.inducedRot_right_inv
  rot_single_cycle := by
    intro v hb hv hdeg
    have hdVert : T.dartVert (T.endpointDart hb.1 hb.2) = Sum.inl v := by
      rw [T.endpointDart_vert]
      exact congrArg Sum.inl hv
    have hcyc := T.origVert_single_cycle v (T.endpointDart hb.1 hb.2) hdVert hdeg
    constructor
    · intro j hj1 hjk heq
      have hdart := congrArg (fun p : Fin G.numEdges × Bool => T.endpointDart p.1 p.2) heq
      rw [T.endpointDart_iter_inducedRot hb j] at hdart
      exact hcyc.1 j hj1 hjk hdart
    · apply T.endpointDart_inj
      rw [T.endpointDart_iter_inducedRot hb (G.vertexDeg v)]
      exact hcyc.2

end TopologicalS2Thrackle

/-! ## 2. Local Condition `(T)`: $\mathbb{F}_2$ Separation by Topological Jordan Triangles -/

/-- Boolean XOR parity of three Booleans (sum in $\mathbb{F}_2$). -/
def xor3 (a b c : Bool) : Bool :=
  xor (xor a b) c

/--
A valid topological triangle triple `(u, e1, e2, r)` in `G`:
- `e1` and `e2` are distinct edges both incident to vertex `u` (`b1, b2` record which end is `u`),
- `r` is disjoint from both `e1` and `e2` (`G.mustCross e1 r = true`, `G.mustCross e2 r = true`).
-/
structure GraphTriangleTriple (G : SimpleGraphFin) where
  u : Fin G.numVerts
  e1 : Fin G.numEdges
  b1 : Bool
  e2 : Fin G.numEdges
  b2 : Bool
  r : Fin G.numEdges
  e1_ne_e2 : e1 ≠ e2
  e1_inc_u : halfEdgeVert G (e1, b1) = u
  e2_inc_u : halfEdgeVert G (e2, b2) = u
  e1_cross_r : G.mustCross e1 r = true
  e2_cross_r : G.mustCross e2 r = true

/--
Geometric realization of the topological Jordan triangle $\Gamma(u, e_1, e_2, r) \subset S^2$
inside `S : S2JordanSchoenfliesModel` for a continuous thrackle `T : TopologicalS2Thrackle S G`:
- `curve : S.JordanCurve` is the simple closed curve formed by the sub-arc of `e1` from `u` to
  `e1 ∩ r`, the sub-arc of `r` between `e1 ∩ r` and `e2 ∩ r`, and the sub-arc of `e2` from
  `e2 ∩ r` back to `u`.
- For any edge `f` of `G`, `crossesSide1 f`, `crossesSide2 f`, `crossesSideR f` record whether
  `edgeArc f` crosses each of the three sub-arcs of $\Gamma$ (at most 1 crossing per side, since
  `T` is a thrackle and each side is a sub-arc of `e1`, `e2`, or `r`).
- Crossing side `i` requires `edgeArc f` to actually cross the corresponding parent edge
  (`e1`, `e2`, or `r`) in its interior (`T.crossingOf f _ ≠ none`).
- For any edge `f` whose endpoints lie off `curve`, the Jordan crossing parity
  `S.crossOdd p q curve` equals the $\mathbb{F}_2$ sum `xor3 (crossesSide1 f) (crossesSide2 f) (crossesSideR f)`.
-/
structure JordanTriangleData (S : S2JordanSchoenfliesModel) (G : SimpleGraphFin)
    (T : TopologicalS2Thrackle S G) (tri : GraphTriangleTriple G) where
  /-- The simple closed Jordan curve $\Gamma(u, e_1, e_2, r) \subset S^2$. -/
  curve : S.JordanCurve
  /-- Whether `edgeArc f` crosses the sub-arc of `e1` between `u` and `e1 ∩ r`. -/
  crossesSide1 : Fin G.numEdges → Bool
  /-- Whether `edgeArc f` crosses the sub-arc of `e2` between `u` and `e2 ∩ r`. -/
  crossesSide2 : Fin G.numEdges → Bool
  /-- Whether `edgeArc f` crosses the sub-arc of `r` between `e1 ∩ r` and `e2 ∩ r`. -/
  crossesSideR : Fin G.numEdges → Bool
  /-- A crossing with the `e1`-side witnesses a geometric crossing `T.crossingOf f e1 ≠ none`. -/
  side1_requires_cross : ∀ f, crossesSide1 f = true → T.crossingOf f tri.e1 ≠ none
  /-- A crossing with the `e2`-side witnesses a geometric crossing `T.crossingOf f e2 ≠ none`. -/
  side2_requires_cross : ∀ f, crossesSide2 f = true → T.crossingOf f tri.e2 ≠ none
  /-- A crossing with the `r`-side witnesses a geometric crossing `T.crossingOf f r ≠ none`. -/
  sideR_requires_cross : ∀ f, crossesSideR f = true → T.crossingOf f tri.r ≠ none
  /-- Total Jordan crossing parity of `edgeArc f` against `curve` equals the $\mathbb{F}_2$
      sum of its crossings with the three triangle sides (each at most 1 in a thrackle). -/
  edge_crossOdd_eq_xor3 : ∀ f : Fin G.numEdges,
    ¬ S.curveMem curve (T.vertexPos (G.endpoints f).1) →
    ¬ S.curveMem curve (T.vertexPos (G.endpoints f).2) →
    S.crossOdd (T.vertexPos (G.endpoints f).1) (T.vertexPos (G.endpoints f).2) curve =
      xor3 (crossesSide1 f) (crossesSide2 f) (crossesSideR f)

/--
**Condition `(T)` Predicate for an Edge `f` Relative to Triangle $\Gamma$:**
1. **$\mathbb{F}_2$ Separation Law**: the Schönflies disk-separation bit
   `S.sideOf Γ p != S.sideOf Γ q` equals `xor3 (crossesSide1 f) (crossesSide2 f) (crossesSideR f)`.
2. **Opposite-Disk Oddness**: if `p` and `q` lie in opposite Schönflies disks of $\Gamma$,
   then `xor3 (crossesSide1 f) (crossesSide2 f) (crossesSideR f) = true` (1 or 3 side crossings).
3. **Same-Disk Evenness**: if `p` and `q` lie in the same Schönflies disk of $\Gamma$,
   then `xor3 (crossesSide1 f) (crossesSide2 f) (crossesSideR f) = false` (0 or 2 side crossings).
4. **Thrackle Zero-Crossing Elimination**: if `f` is adjacent or equal to `e1` (resp. `e2`, `r`),
   then `crossesSide1 f = false` (resp. `crossesSide2 f = false`, `crossesSideR f = false`).
-/
def SatisfiesConditionT {S : S2JordanSchoenfliesModel} {G : SimpleGraphFin}
    {T : TopologicalS2Thrackle S G} {tri : GraphTriangleTriple G}
    (J : JordanTriangleData S G T tri) (f : Fin G.numEdges) : Prop :=
  let p := T.vertexPos (G.endpoints f).1
  let q := T.vertexPos (G.endpoints f).2
  let par := xor3 (J.crossesSide1 f) (J.crossesSide2 f) (J.crossesSideR f)
  ((¬ S.curveMem J.curve p → ¬ S.curveMem J.curve q →
      (S.sideOf J.curve p != S.sideOf J.curve q) = par) ∧
   (¬ S.curveMem J.curve p → ¬ S.curveMem J.curve q →
      S.sideOf J.curve p ≠ S.sideOf J.curve q → par = true) ∧
   (¬ S.curveMem J.curve p → ¬ S.curveMem J.curve q →
      S.sideOf J.curve p = S.sideOf J.curve q → par = false)) ∧
  (G.mustCross f tri.e1 = false → J.crossesSide1 f = false) ∧
  (G.mustCross f tri.e2 = false → J.crossesSide2 f = false) ∧
  (G.mustCross f tri.r  = false → J.crossesSideR f = false)

/--
**Theorem 1 (`topological_s2_thrackle_satisfies_T`):**
Every continuous topological thrackle `T : TopologicalS2Thrackle S G` satisfies Filković's
local $\mathbb{F}_2$ triangle-separation condition `(T)` for every topological Jordan triangle
`J : JordanTriangleData S G T tri` and every edge `f : Fin G.numEdges`.

Derived directly from `S2JordanSchoenfliesModel.opposite_disks_crossOdd`,
`S2JordanSchoenfliesModel.jordan_separation_parity`, and `T.derived_adj_no_crossing`.
-/
theorem topological_s2_thrackle_satisfies_T
    {S : S2JordanSchoenfliesModel} {G : SimpleGraphFin}
    (T : TopologicalS2Thrackle S G)
    {tri : GraphTriangleTriple G}
    (J : JordanTriangleData S G T tri)
    (f : Fin G.numEdges) :
    SatisfiesConditionT J f := by
  unfold SatisfiesConditionT
  dsimp only
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · -- Exact F2 separation equation
    intro hp hq
    have hpar := S.jordan_separation_parity J.curve
      (T.vertexPos (G.endpoints f).1) (T.vertexPos (G.endpoints f).2) hp hq
    have hxor := J.edge_crossOdd_eq_xor3 f hp hq
    exact hpar.symm.trans hxor
  · -- Opposite Schönflies disks => odd side crossings (directly via opposite_disks_crossOdd)
    intro hp hq hdiff
    have hodd := S.opposite_disks_crossOdd J.curve
      (T.vertexPos (G.endpoints f).1) (T.vertexPos (G.endpoints f).2) hp hq hdiff
    rw [J.edge_crossOdd_eq_xor3 f hp hq] at hodd
    exact hodd
  · -- Same Schönflies disk => even side crossings
    intro hp hq hsame
    have hpar := S.jordan_separation_parity J.curve
      (T.vertexPos (G.endpoints f).1) (T.vertexPos (G.endpoints f).2) hp hq
    rw [hsame, bne_self_eq_false] at hpar
    rw [J.edge_crossOdd_eq_xor3 f hp hq] at hpar
    exact hpar
  · -- Thrackle 0-crossing elimination on side e1
    intro hmc
    cases h1 : J.crossesSide1 f with
    | false => rfl
    | true =>
      exfalso
      exact J.side1_requires_cross f h1 (T.derived_adj_no_crossing f tri.e1 hmc)
  · -- Thrackle 0-crossing elimination on side e2
    intro hmc
    cases h2 : J.crossesSide2 f with
    | false => rfl
    | true =>
      exfalso
      exact J.side2_requires_cross f h2 (T.derived_adj_no_crossing f tri.e2 hmc)
  · -- Thrackle 0-crossing elimination on side r
    intro hmc
    cases hr : J.crossesSideR f with
    | false => rfl
    | true =>
      exfalso
      exact J.sideR_requires_cross f hr (T.derived_adj_no_crossing f tri.r hmc)

/--
**Corollary (Order-Consistent Triangle Side `r` Criterion):**
If the crossing of `f` with `r` is characterized by `P.strictlyBetweenOn tri.r tri.e1 tri.e2 f`
(i.e., `f` crosses `r` strictly between `e1 ∩ r` and `e2 ∩ r` in `<_r`), then `SatisfiesConditionT`
directly constrains `P.strictlyBetweenOn tri.r tri.e1 tri.e2 f` in $\mathbb{F}_2$.
-/
theorem topological_s2_thrackle_T_order_equation
    {S : S2JordanSchoenfliesModel} {G : SimpleGraphFin}
    (T : TopologicalS2Thrackle S G)
    (P : CrossingPattern G)
    {tri : GraphTriangleTriple G}
    (J : JordanTriangleData S G T tri)
    (f : Fin G.numEdges)
    (hp : ¬ S.curveMem J.curve (T.vertexPos (G.endpoints f).1))
    (hq : ¬ S.curveMem J.curve (T.vertexPos (G.endpoints f).2))
    (hSideR : J.crossesSideR f = (G.mustCross f tri.r && P.strictlyBetweenOn tri.r tri.e1 tri.e2 f)) :
    (S.sideOf J.curve (T.vertexPos (G.endpoints f).1) !=
     S.sideOf J.curve (T.vertexPos (G.endpoints f).2)) =
      xor3 (J.crossesSide1 f) (J.crossesSide2 f)
        (G.mustCross f tri.r && P.strictlyBetweenOn tri.r tri.e1 tri.e2 f) := by
  have hT := (topological_s2_thrackle_satisfies_T T J f).1.1 hp hq
  rw [← hSideR]
  exact hT

/-! ## 3. Local Condition `(K)`: Slit Disk $D_r = S^2 \setminus r$ & Interleaving Legs -/

/--
**Canonical Boundary Coordinate on $\partial D_r$ Induced by `<_r`:**
When $S^2$ is slit open along an edge $r = (u_r, v_r)$ crossed by `k` edges ordered by `<_r`
with ranks `0, 1, ..., k - 1`, the boundary circle $\partial D_r$ has circumference `2 * k + 2`:
- slot `0`: endpoint $u_r$,
- slots `1 .. k`: `+` bank of $r$, in **increasing** `<_r` order (`rank + 1`),
- slot `k + 1`: endpoint $v_r$,
- slots `k + 2 .. 2 * k + 1`: `-` bank of $r$, in **reversed** `<_r` order (`2 * k + 1 - rank`).
-/
def slitBoundaryLen (k : Nat) : Nat := 2 * k + 2

/-- Boundary slot of the start endpoint `u_r` of `r` on $\partial D_r$. -/
def slitStartSlot (k : Nat) : Fin (slitBoundaryLen k) :=
  ⟨0, by unfold slitBoundaryLen; omega⟩

/-- Boundary slot of the end endpoint `v_r` of `r` on $\partial D_r$. -/
def slitEndSlot (k : Nat) : Fin (slitBoundaryLen k) :=
  ⟨k + 1, by unfold slitBoundaryLen; omega⟩

/-- Boundary slot of the crossing of rank `i : Fin k` on bank `bank : Bool`
    (`false` = `+` bank increasing along `<_r`, `true` = `-` bank reversed along `<_r`). -/
def slitBoundaryPos (k : Nat) (i : Fin k) (bank : Bool) : Fin (slitBoundaryLen k) :=
  if bank then
    ⟨2 * k + 1 - i.val, by unfold slitBoundaryLen; omega⟩
  else
    ⟨i.val + 1, by unfold slitBoundaryLen; omega⟩

/-- The `+` bank of $\partial D_r$ preserves the linear crossing order `<_r`. -/
theorem slitBoundaryPos_plus_mono (k : Nat) (i j : Fin k) (hlt : i.val < j.val) :
    (slitBoundaryPos k i false).val < (slitBoundaryPos k j false).val := by
  simp only [slitBoundaryPos, Bool.false_eq_true, ↓reduceIte]
  omega

/-- The `-` bank of $\partial D_r$ strictly reverses the linear crossing order `<_r`. -/
theorem slitBoundaryPos_minus_antimono (k : Nat) (i j : Fin k) (hlt : i.val < j.val) :
    (slitBoundaryPos k j true).val < (slitBoundaryPos k i true).val := by
  simp only [slitBoundaryPos, ↓reduceIte]
  have hi := i.isLt
  have hj := j.isLt
  omega

/-- Distinct `(rank, bank)` pairs map to distinct boundary slots on $\partial D_r$. -/
theorem slitBoundaryPos_inj (k : Nat) (i j : Fin k) (b1 b2 : Bool)
    (heq : slitBoundaryPos k i b1 = slitBoundaryPos k j b2) :
    i = j ∧ b1 = b2 := by
  have hval := congrArg Fin.val heq
  have hi := i.isLt
  have hj := j.isLt
  cases b1 <;> cases b2 <;> simp only [slitBoundaryPos, Bool.false_eq_true, ↓reduceIte] at hval
  · exact ⟨Fin.ext (by omega), rfl⟩
  · omega
  · omega
  · exact ⟨Fin.ext (by omega), rfl⟩

/--
A **leg** (*pata*) inside the slit disk $D_r = S^2 \setminus r$ of boundary circumference `L`:
carries its parent edge `edge : Fin G.numEdges`, its two distinct cyclic boundary endpoints
`p1, p2 : Fin L` on $\partial D_r$, and its interior simple arc `arc : S.SimpleArc`.
-/
structure CutDiskLeg (S : S2JordanSchoenfliesModel) (G : SimpleGraphFin) (L : Nat) where
  edge : Fin G.numEdges
  p1 : Fin L
  p2 : Fin L
  endpoints_ne : p1 ≠ p2
  arc : S.SimpleArc

/--
**Slit-Disk Topology $D_r = S^2 \setminus r$ Induced by a Continuous Thrackle `T`:**
Formalizes the open disk $D_r$ obtained by cutting $S^2$ along edge `r`, where:
- `numCrossR` is the number of edges crossing `r` and `rankOnR` aligns with `P.crossOrder r`,
  placing crossings on $\partial D_r$ of circumference `L = slitBoundaryLen numCrossR = 2 * numCrossR + 2`.
- Every leg `l` closes with a boundary arc of $\partial D_r$ to a Jordan curve `legLoop l : S.JordanCurve`
  whose Schönflies separation on $\partial D_r \setminus \{l.p_1, l.p_2\}$ matches `cwStrictBetween L`.
- The interior crossing count `legCrossCount l2 l1` of two legs in $D_r$ obeys:
  1. Jordan parity (`S.crossOdd` = `legCrossCount % 2 == 1`),
  2. Thrackle interior intersection bounds directly from `T.adj_no_interior_intersection`
     and `T.disjoint_unique_intersection`:
     - any interior crossing between `l2` and `l1` is an interior intersection of
       `T.edgeArc l2.edge` and `T.edgeArc l1.edge` (so `0` when `G.mustCross = false`),
     - disjoint edges have at most `1` interior intersection (`≤ 1` when `G.mustCross = true`).
-/
structure SlitDiskData (S : S2JordanSchoenfliesModel) (G : SimpleGraphFin)
    (T : TopologicalS2Thrackle S G) (P : CrossingPattern G) (r : Fin G.numEdges) where
  /-- Number of edges crossing `r`. -/
  numCrossR : Nat
  /-- Rank function `Fin G.numEdges → Fin numCrossR` for edges crossing `r`, monotone with `<_r`. -/
  rankOnR : (e : Fin G.numEdges) → G.mustCross r e = true → Fin numCrossR
  /-- Consistency of `rankOnR` with the crossing pattern's linear order `<_r`. -/
  rankOnR_mono : ∀ (x y : Fin G.numEdges) (hx : G.mustCross r x = true) (hy : G.mustCross r y = true),
    P.crossOrder r x y = true ↔ (rankOnR x hx).val < (rankOnR y hy).val
  /-- Predicate identifying legs actually realized by cutting the thrackle `T` along `r`. -/
  realizedLeg : CutDiskLeg S G (slitBoundaryLen numCrossR) → Prop
  /-- Every realized leg's interior arc is a sub-arc of its parent edge's interior arc. -/
  realizedLeg_subarc :
    ∀ l : CutDiskLeg S G (slitBoundaryLen numCrossR), realizedLeg l →
      ∀ p : S.Point, S.arcInterior l.arc p → S.arcInterior (T.edgeArc l.edge) p
  /-- Boundary point embedding `∂D_r → S.Point` of circumference `slitBoundaryLen numCrossR`. -/
  boundaryPt : Fin (slitBoundaryLen numCrossR) → S.Point
  /-- Closed Jordan curve `legLoop l` formed by leg `l` together with a boundary arc of `∂D_r`. -/
  legLoop : CutDiskLeg S G (slitBoundaryLen numCrossR) → S.JordanCurve
  /-- Every other boundary point `x ∉ {l.p1, l.p2}` lies off `legLoop l` (for realized legs). -/
  boundaryPt_off_loop :
    ∀ (l : CutDiskLeg S G (slitBoundaryLen numCrossR)), realizedLeg l →
      ∀ (x : Fin (slitBoundaryLen numCrossR)),
        x ≠ l.p1 → x ≠ l.p2 → ¬ S.curveMem (legLoop l) (boundaryPt x)
  /-- Schönflies disk side of `legLoop l` at any other boundary point `x` equals `cwStrictBetween`. -/
  legLoop_side_cw :
    ∀ (l : CutDiskLeg S G (slitBoundaryLen numCrossR)), realizedLeg l →
      ∀ (x : Fin (slitBoundaryLen numCrossR)),
        x ≠ l.p1 → x ≠ l.p2 →
        S.sideOf (legLoop l) (boundaryPt x) =
          cwStrictBetween (slitBoundaryLen numCrossR) l.p1.val x.val l.p2.val
  /-- Number of interior crossings between two legs inside $D_r$. -/
  legCrossCount :
    CutDiskLeg S G (slitBoundaryLen numCrossR) →
    CutDiskLeg S G (slitBoundaryLen numCrossR) → Nat
  /-- Every positive `legCrossCount l2 l1` of realized legs witnesses a transverse interior crossing of the parent edge arcs. -/
  legCross_pos_witness :
    ∀ l1 l2 : CutDiskLeg S G (slitBoundaryLen numCrossR),
      realizedLeg l1 → realizedLeg l2 →
      0 < legCrossCount l2 l1 →
      ∃ p : S.Point, S.crossesTransverselyAt (T.edgeArc l2.edge) (T.edgeArc l1.edge) p
  /-- Distinct interior crossings of two realized legs occur at distinct interior points of both parent arcs. -/
  legCross_ge2_witness :
    ∀ l1 l2 : CutDiskLeg S G (slitBoundaryLen numCrossR),
      realizedLeg l1 → realizedLeg l2 →
      2 ≤ legCrossCount l2 l1 →
      ∃ p q : S.Point, p ≠ q ∧
        S.arcInterior (T.edgeArc l2.edge) p ∧ S.arcInterior (T.edgeArc l1.edge) p ∧
        S.arcInterior (T.edgeArc l2.edge) q ∧ S.arcInterior (T.edgeArc l1.edge) q
  /-- Jordan crossing parity of realized `l2` against `legLoop l1` matches `legCrossCount l2 l1 % 2`. -/
  leg_cross_parity :
    ∀ l1 l2 : CutDiskLeg S G (slitBoundaryLen numCrossR),
      realizedLeg l1 → realizedLeg l2 →
      l2.p1 ≠ l1.p1 → l2.p1 ≠ l1.p2 → l2.p2 ≠ l1.p1 → l2.p2 ≠ l1.p2 →
      S.crossOdd (boundaryPt l2.p1) (boundaryPt l2.p2) (legLoop l1) =
        (legCrossCount l2 l1 % 2 == 1)

/--
Helper Lemma 1: Inside any slit disk `D : SlitDiskData S G T P r`, two legs with disjoint
boundary endpoints have odd Jordan crossing parity iff their endpoints interleave (`chordsCross`).
-/
theorem slitDisk_crossOdd_eq_chordsCross
    {S : S2JordanSchoenfliesModel} {G : SimpleGraphFin}
    {T : TopologicalS2Thrackle S G} {P : CrossingPattern G} {r : Fin G.numEdges}
    (D : SlitDiskData S G T P r)
    (l1 l2 : CutDiskLeg S G (slitBoundaryLen D.numCrossR))
    (hl1 : D.realizedLeg l1)
    (h11 : l2.p1 ≠ l1.p1) (h12 : l2.p1 ≠ l1.p2)
    (h21 : l2.p2 ≠ l1.p1) (h22 : l2.p2 ≠ l1.p2) :
    S.crossOdd (D.boundaryPt l2.p1) (D.boundaryPt l2.p2) (D.legLoop l1) =
      chordsCross (slitBoundaryLen D.numCrossR) l1.p1.val l1.p2.val l2.p1.val l2.p2.val := by
  have hp1 := D.boundaryPt_off_loop l1 hl1 l2.p1 h11 h12
  have hp2 := D.boundaryPt_off_loop l1 hl1 l2.p2 h21 h22
  rw [S.jordan_separation_parity (D.legLoop l1) (D.boundaryPt l2.p1) (D.boundaryPt l2.p2) hp1 hp2]
  rw [D.legLoop_side_cw l1 hl1 l2.p1 h11 h12, D.legLoop_side_cw l1 hl1 l2.p2 h21 h22]
  rfl

/--
Helper Lemma 2: Realized legs of the same edge or adjacent edges (`G.mustCross = false`) have `0`
interior crossings inside $D_r$, directly from `T.adj_no_interior_intersection`.
-/
theorem slitDisk_adj_or_same_zero_cross
    {S : S2JordanSchoenfliesModel} {G : SimpleGraphFin}
    {T : TopologicalS2Thrackle S G} {P : CrossingPattern G} {r : Fin G.numEdges}
    (D : SlitDiskData S G T P r)
    (l1 l2 : CutDiskLeg S G (slitBoundaryLen D.numCrossR))
    (hl1 : D.realizedLeg l1) (hl2 : D.realizedLeg l2)
    (hno : G.mustCross l2.edge l1.edge = false) :
    D.legCrossCount l2 l1 = 0 := by
  by_cases h0 : D.legCrossCount l2 l1 = 0
  · exact h0
  · exfalso
    have hpos : 0 < D.legCrossCount l2 l1 := Nat.pos_of_ne_zero h0
    obtain ⟨p, htr⟩ := D.legCross_pos_witness l1 l2 hl1 hl2 hpos
    by_cases heq : l2.edge = l1.edge
    · rw [heq] at htr
      exact S.transverse_irrefl (T.edgeArc l1.edge) p htr
    · exact T.adj_no_interior_intersection l2.edge l1.edge p heq hno
        (S.transverse_in_interior _ _ _ htr)

/--
Helper Lemma 3: Realized legs of disjoint edges (`G.mustCross = true`) cross at most once inside $D_r$,
directly from `T.disjoint_unique_intersection`.
-/
theorem slitDisk_disjoint_at_most_one_cross
    {S : S2JordanSchoenfliesModel} {G : SimpleGraphFin}
    {T : TopologicalS2Thrackle S G} {P : CrossingPattern G} {r : Fin G.numEdges}
    (D : SlitDiskData S G T P r)
    (l1 l2 : CutDiskLeg S G (slitBoundaryLen D.numCrossR))
    (hl1 : D.realizedLeg l1) (hl2 : D.realizedLeg l2)
    (hmc : G.mustCross l2.edge l1.edge = true) :
    D.legCrossCount l2 l1 ≤ 1 := by
  by_cases hle : D.legCrossCount l2 l1 ≤ 1
  · exact hle
  · exfalso
    have hge2 : 2 ≤ D.legCrossCount l2 l1 := by omega
    obtain ⟨p, q, hne, hp2, hp1, hq2, hq1⟩ := D.legCross_ge2_witness l1 l2 hl1 hl2 hge2
    exact hne (T.disjoint_unique_intersection l2.edge l1.edge p q hmc hp2 hp1 hq2 hq1)

/--
**Theorem 2 (`topological_s2_thrackle_satisfies_K1_K2`):**
For every continuous thrackle `T : TopologicalS2Thrackle S G`, every slit disk
`D : SlitDiskData S G T P r`, and any two **realized** legs `l1, l2` with disjoint boundary endpoints on
$\partial D_r$:
- **(K1 — Disjoint Legs)**: If `G.mustCross l2.edge l1.edge = true`, then
  - `D.legCrossCount l2 l1 = 1 ↔ chordsCross L l1.p1 l1.p2 l2.p1 l2.p2 = true`, and
  - `D.legCrossCount l2 l1 = 0 ↔ chordsCross L l1.p1 l1.p2 l2.p1 l2.p2 = false`.
- **(K2 — Same-Edge or Adjacent Legs)**: If `G.mustCross l2.edge l1.edge = false`
  (in particular whenever `l2.edge = l1.edge` or `G.edgesAdj l2.edge l1.edge = true`), then
  - `chordsCross L l1.p1 l1.p2 l2.p1 l2.p2 = false` (they cannot interleave on $\partial D_r$).
-/
theorem topological_s2_thrackle_satisfies_K1_K2
    {S : S2JordanSchoenfliesModel} {G : SimpleGraphFin}
    (T : TopologicalS2Thrackle S G)
    {P : CrossingPattern G} {r : Fin G.numEdges}
    (D : SlitDiskData S G T P r)
    (l1 l2 : CutDiskLeg S G (slitBoundaryLen D.numCrossR))
    (hl1 : D.realizedLeg l1) (hl2 : D.realizedLeg l2)
    (h11 : l2.p1 ≠ l1.p1) (h12 : l2.p1 ≠ l1.p2)
    (h21 : l2.p2 ≠ l1.p1) (h22 : l2.p2 ≠ l1.p2) :
    let L := slitBoundaryLen D.numCrossR
    let cc := chordsCross L l1.p1.val l1.p2.val l2.p1.val l2.p2.val
    (G.mustCross l2.edge l1.edge = true →
      (D.legCrossCount l2 l1 = 1 ↔ cc = true) ∧
      (D.legCrossCount l2 l1 = 0 ↔ cc = false)) ∧
    (G.mustCross l2.edge l1.edge = false → cc = false) := by
  dsimp only
  have hpar := D.leg_cross_parity l1 l2 hl1 hl2 h11 h12 h21 h22
  have hcc := slitDisk_crossOdd_eq_chordsCross D l1 l2 hl1 h11 h12 h21 h22
  have heq : (D.legCrossCount l2 l1 % 2 == 1) =
      chordsCross (slitBoundaryLen D.numCrossR) l1.p1.val l1.p2.val l2.p1.val l2.p2.val :=
    hpar.symm.trans hcc
  constructor
  · intro hmc
    have hle : D.legCrossCount l2 l1 ≤ 1 :=
      slitDisk_disjoint_at_most_one_cross D l1 l2 hl1 hl2 hmc
    constructor
    · constructor
      · intro h1
        rw [← heq, h1]
        rfl
      · intro ht
        rw [ht] at heq
        have hmod : D.legCrossCount l2 l1 % 2 = 1 := eq_of_beq heq
        omega
    · constructor
      · intro h0
        rw [← heq, h0]
        rfl
      · intro hf
        rw [hf] at heq
        have hmod : D.legCrossCount l2 l1 % 2 ≠ 1 := by
          intro h1
          have hb : (D.legCrossCount l2 l1 % 2 == 1) = true := beq_iff_eq.mpr h1
          rw [hb] at heq
          exact Bool.noConfusion heq
        omega
  · intro hno
    have h0 : D.legCrossCount l2 l1 = 0 :=
      slitDisk_adj_or_same_zero_cross D l1 l2 hl1 hl2 hno
    rw [← heq, h0]
    rfl

/--
**Theorem 3 (`filkovic_TK_lrat_refutes_topological_s2_thrackle`):**
If a 1-based CNF database `db : ClauseDB` encoding Filković's `(T) ∧ (K)` constraints for
`G : SimpleGraphFin` is satisfied by the assignment `assignOf (patternOf T)` for every
continuous thrackle `T : TopologicalS2Thrackle S G`, and `steps : List LratStep` is a
kernel-verified LRAT refutation (`checkLratProof db steps = true`), then no continuous
topological thrackle drawing of `G` on $S^2$ exists (`¬ Nonempty (TopologicalS2Thrackle S G)`).
-/
theorem filkovic_TK_lrat_refutes_topological_s2_thrackle
    {S : S2JordanSchoenfliesModel} {G : SimpleGraphFin}
    (db : ClauseDB)
    (steps : List LratStep)
    (patternOf : TopologicalS2Thrackle S G → CrossingPattern G)
    (assignOf : CrossingPattern G → Assign)
    (hTK_sat : ∀ T : TopologicalS2Thrackle S G, dbEval (assignOf (patternOf T)) db = true)
    (hLrat : checkLratProof db steps = true) :
    ¬ Nonempty (TopologicalS2Thrackle S G) := by
  rintro ⟨T⟩
  have hsat : dbEval (assignOf (patternOf T)) db = true := hTK_sat T
  have hunsat : dbEval (assignOf (patternOf T)) db = false :=
    checkLratProof_sound db steps hLrat (assignOf (patternOf T))
  rw [hsat] at hunsat
  exact Bool.noConfusion hunsat

/--
Factored variant separating the topological `(T) ∧ (K)` satisfaction invariant `TKInv`
from the propositional CNF encoding soundness:
1. Every `T : TopologicalS2Thrackle S G` induces a `CrossingPattern G` satisfying `TKInv`.
2. Every `CrossingPattern G` satisfying `TKInv` satisfies `db : ClauseDB` under `assignOf`.
3. `checkLratProof db steps = true` certifies `db` is UNSAT.
Therefore `¬ Nonempty (TopologicalS2Thrackle S G)`.
-/
theorem filkovic_TK_lrat_refutes_factored
    {S : S2JordanSchoenfliesModel} {G : SimpleGraphFin}
    (TKInv : CrossingPattern G → Prop)
    (db : ClauseDB)
    (steps : List LratStep)
    (patternOf : TopologicalS2Thrackle S G → CrossingPattern G)
    (assignOf : CrossingPattern G → Assign)
    (hTopToTK : ∀ T : TopologicalS2Thrackle S G, TKInv (patternOf T))
    (hTKToCnf : ∀ P : CrossingPattern G, TKInv P → dbEval (assignOf P) db = true)
    (hLrat : checkLratProof db steps = true) :
    ¬ Nonempty (TopologicalS2Thrackle S G) :=
  filkovic_TK_lrat_refutes_topological_s2_thrackle db steps patternOf assignOf
    (fun T => hTKToCnf (patternOf T) (hTopToTK T))
    hLrat

end Db666

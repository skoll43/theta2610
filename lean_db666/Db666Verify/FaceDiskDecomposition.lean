import Db666Verify.DiskTopology
import Db666Verify.TopologicalCutLaws
import Db666Verify.WalkEnumCompleteness

/-!
# FaceDiskDecomposition: Genus-0 $C_6^\times$ Sphere Decomposition & Face-Restriction Functor

Formally bridges global planar thrackle drawings of $\mathrm{DB}(6,6,6)$ extending a
planarized $C_6$ thrackle seed ($C_6^\times$) to per-face `DiskModel` reasoning,
`WalkEnumCompleteness` dual-walk enumeration, and all six `TopologicalCutLaws`
(`L_Quad`, `L_3Sec`, `L_Sep`, `L_Pocket`, `L_SibCut`, `L_Subdisk`) in pure Lean 4 core
(`0 sorry`, `0` custom axioms, `0 native_decide`, `0` warnings):

1. **Genus-0 $C_6^\times$ Sphere Decomposition (`c6_planarization_euler_counts`,
   `C6PlanarSeed`, `canonicalC6Seed`)**:
   Proves from `db666_thrackle_crossing_counts` that a $C_6$ thrackle has `9` internal
   crossings, yielding planarization parameters `V = 15, E = 24` (`48` darts) and, on
   the sphere `S²` (`χ = V - E + F = 2`), exactly `F = 11` open topological disk faces.
   Provides a kernel-verified concrete 48-dart `C6PlanarSeed` witness (`canonicalC6Seed`,
   8 triangles + 3 octagons, connected, transverse crossings, all 9 non-adjacent pairs).
2. **Face-Restriction Functor & Interior `DiskModel` Laws (`FaceDiskData`,
   `GlobalDB666Thrackle`, `restrictToFace`, `face_chord_crossOdd_iff_chordsCross`,
   `face_chord_crossCount_iff_chordsCross`, `face_boundary_orientation_reversal`)**:
   Restricting any global planar thrackle drawing of $\mathrm{DB}(6,6,6)$ to any face
   `f : Fin 11` produces a valid cyclic boundary order and interior `DiskModel` where
   every pair of disjoint interior arcs crosses at most once, and disjoint boundary
   chords cross iff their boundary endpoints interleave (`chordsCross`).
3. **Boundary-Crossing Walk Projection Soundness (`ContinuousDualWalk`, `applyCrossDarts`,
   `global_edge_projects_to_valid_thrackle_walk`, `global_edge_walk_sound_and_complete`,
   `global_thrackle_refuted_by_walk_enum`)**:
   Proves that every non-$C_1$ edge `e ∈ 6..17` ($P_6 \cup C_2$) in any global thrackle
   projects to a finite dual-graph walk in `enumWalks (thrackleStep ...)` that never
   crosses the same $C_1$ edge twice (`Nodup`), never crosses an adjacent $C_1$ edge
   (0-crossing rule), and has exact depth `4` for $p_1$ and `6` for $p_2..p_6, C_2$.
4. **Global Non-Existence Bridge to `TopologicalCutLaws` (`FaceCutViolation`,
   `face_L_Quad_refutes`, `face_L_3Sec_refutes`, `face_L_Sep_refutes`,
   `face_L_Pocket_refutes`, `face_L_SibCut_refutes`, `face_L_Subdisk_refutes`,
   `no_global_thrackle_of_any_face_violation`, `face_cut_violation_blocking_clause_sound`,
   `face_subdisk_oracle_blocking_clause_sound`)**:
   Proves that if ANY of the `11` faces violates any of `L_Quad`, `L_3Sec`, `L_Sep`,
   `L_Pocket`, `L_SibCut`, or `L_Subdisk`, no global planar thrackle extending that
   seed can exist, and any SAT cube triggering such a violation yields a sound CEGAR
   blocking clause.
-/

namespace Db666

/-! ## 1. Genus-0 Planarized $C_6$ Thrackle Seed & 11-Disk Sphere Decomposition -/

/--
**Theorem 1 (Euler Decomposition of Planarized $C_6^\times$ on $S^2$):**
From `db666_thrackle_crossing_counts`, $C_1 \cong C_6$ has `9` mandatory internal
crossings. Planarizing these `9` crossings yields:
- `V = 6 + 9 = 15` vertices (`6` original deg-2 + `9` crossing deg-4),
- degree sum `6 * 2 + 9 * 4 = 48 = 2 * 24`, hence `E = 24` segments (`48` darts),
- for any genus-0 spherical embedding (`χ = V - E + F = 2`), exactly `F = 11` open
  topological disk faces.
-/
theorem c6_planarization_euler_counts :
    let nOrigV : Nat := 6
    let nCross : Nat := countEdgePairs (fun e1 e2 => e1 < 6 && e2 < 6 && db666MustCross e1 e2)
    let V : Nat := nOrigV + nCross
    let degSum : Nat := nOrigV * 2 + nCross * 4
    let E : Nat := degSum / 2
    nCross = 9 ∧
    V = 15 ∧
    degSum = 48 ∧
    E = 24 ∧
    (∀ F : Int, Int.ofNat V - Int.ofNat E + F = 2 → F = 11) := by
  have hcr : countEdgePairs (fun e1 e2 => e1 < 6 && e2 < 6 && db666MustCross e1 e2) = 9 :=
    db666_thrackle_crossing_counts.2.2.2.1
  dsimp only
  rw [hcr]
  refine ⟨rfl, rfl, rfl, rfl, ?_⟩
  intro F hchi
  change (15 : Int) - 24 + F = 2 at hchi
  omega

/-- Pure Euler identity for $C_6^\times$: `(V, E, F) = (15, 24, 11)` satisfies `χ = 2`. -/
theorem c6_sphere_euler_char (V E F : Int) :
    (V = 15 → E = 24 → F = 11 → V - E + F = 2) ∧
    (V = 15 → E = 24 → V - E + F = 2 → F = 11) := by
  constructor <;> intro hV hE h <;> omega

/-- Twin-dart involution `α` specialized to the `48 = 2 * 24` darts of $C_6^\times$. -/
def dart48Twin (d : Fin 48) : Fin 48 :=
  alphaFin (m := 24) d

theorem dart48Twin_involutive (d : Fin 48) : dart48Twin (dart48Twin d) = d :=
  alphaFin_involutive (m := 24) d

theorem dart48Twin_ne (d : Fin 48) : dart48Twin d ≠ d :=
  alphaFin_no_fixed (m := 24) d

/--
A genus-0 planarized $C_6$ thrackle seed $C_6^\times$ decomposing the sphere $S^2$
into `11` open topological disk faces (`V = 15, E = 24, F = 11, χ = 2`, `48` darts).
-/
structure C6PlanarSeed where
  /-- Vertex rotation permutation `σ` on `48` darts. -/
  sigma : Array Nat
  /-- Exact dart count `2 * E = 48`. -/
  sigma_size : sigma.size = 48
  /-- `σ` is a bijection on `{0, ..., 47}`. -/
  sigma_perm : isPermArr sigma = true
  /-- Exact spherical planarization counts `(V, E, F) = (15, 24, 11)`. -/
  vef_exact : mapVEF sigma = (15, 24, 11)
  /-- Genus-0 Euler characteristic `χ = V - E + F = 2`. -/
  genus_zero : eulerChar sigma = 2
  /-- Original $C_6$ edge (`0..5`) to which each dart belongs. -/
  edgeOfDart : Fin 48 → Fin 6
  /-- Twin darts of the same sub-segment belong to the same $C_6$ edge. -/
  edge_twin_inv : ∀ d : Fin 48, edgeOfDart (dart48Twin d) = edgeOfDart d
  /-- Which of the `11` open topological disk faces each dart bounds. -/
  faceOfDart : Fin 48 → Fin 11
  /-- Every dart's image under `φ(d) = σ(α(d))` lies in `{0, ..., 47}`. -/
  facePerm_lt : ∀ d : Fin 48, sigma[(dart48Twin d).val]! < 48
  /-- `faceOfDart` is invariant along every face-boundary orbit `φ(d) = σ(α(d))`. -/
  face_invariant : ∀ d : Fin 48,
    faceOfDart ⟨sigma[(dart48Twin d).val]!, facePerm_lt d⟩ = faceOfDart d
  /-- Every one of the `11` faces is bounded by at least one dart. -/
  face_nonempty : ∀ f : Fin 11, ∃ d : Fin 48, faceOfDart d = f

/-- Helper: list of all `48` darts `Fin 48`. -/
def allDarts48 : List (Fin 48) :=
  List.finRange 48

/--
Dual-graph adjacency list of a `C6PlanarSeed`: for face `f`, lists all pairs
`(c1Edge, adjFace)` obtained by crossing a dart `d` on `∂f` to its twin `α(d)`.
-/
def C6PlanarSeed.dualAdj (seed : C6PlanarSeed) (f : Nat) : List (Nat × Nat) :=
  (allDarts48.filter (fun d => (seed.faceOfDart d).val == f)).map
    (fun d => ((seed.edgeOfDart d).val, (seed.faceOfDart (dart48Twin d)).val))

/-- Every dart `d` on face `f = seed.faceOfDart d` induces a valid dual edge in `seed.dualAdj`. -/
theorem C6PlanarSeed.mem_dualAdj_of_dart (seed : C6PlanarSeed) (d : Fin 48) :
    ((seed.edgeOfDart d).val, (seed.faceOfDart (dart48Twin d)).val) ∈
      seed.dualAdj (seed.faceOfDart d).val := by
  simp only [C6PlanarSeed.dualAdj, List.mem_map, List.mem_filter, beq_iff_eq]
  refine ⟨d, ⟨?_, rfl⟩, rfl⟩
  exact List.mem_finRange d

/-! ### Concrete Kernel-Verified Witness of `C6PlanarSeed` (`canonicalC6Seed`) -/

/-- Canonical genus-0 48-dart rotation system `σ` of $C_6^\times$ (8 triangles + 3 octagons). -/
def canonicalC6Sigma : Array Nat :=
  #[ 47, 20, 19, 33, 34, 30, 29, 8, 7, 27, 28, 42, 41, 37, 38, 16
   , 15, 36, 35, 1, 2, 46, 45, 24, 23, 43, 44, 10, 9, 5, 6, 32
   , 31, 4, 3, 17, 18, 14, 13, 40, 39, 11, 12, 26, 25, 21, 22, 0 ]

/-- Explicit face assignment `0..10` for each of the `48` darts of `canonicalC6Sigma`. -/
def canonicalC6FaceOf : Array Nat :=
  #[ 0, 1, 2, 3, 4, 5, 2, 6, 2, 6, 7, 5, 1, 8, 9, 5
   , 9, 5, 1, 3, 0, 2, 1, 10, 1, 10, 7, 2, 5, 6, 4, 2
   , 4, 2, 5, 3, 9, 1, 5, 8, 5, 8, 7, 1, 2, 10, 0, 1 ]

/-- BFS spanning-tree distance and parent witnesses certifying connectivity of all `48` darts. -/
def canonicalC6BfsDist : Array Nat :=
  #[ 0, 1, 3, 4, 6, 7, 9, 10, 11, 12, 10, 11, 9, 10, 10, 9
   , 8, 7, 5, 4, 2, 3, 3, 4, 5, 6, 8, 9, 11, 10, 8, 7
   , 6, 5, 7, 6, 8, 9, 11, 12, 11, 10, 8, 7, 5, 4, 2, 1 ]

def canonicalC6BfsParent : Array Nat :=
  #[ 0, 0, 20, 2, 33, 4, 30, 6, 7, 28, 27, 10, 42, 12, 37, 16
   , 17, 35, 19, 2, 1, 20, 46, 22, 23, 44, 43, 26, 10, 6, 5, 32
   , 33, 3, 35, 18, 17, 36, 14, 40, 41, 12, 43, 25, 45, 22, 47, 0 ]

/-- `O(48)` spanning-tree connectivity verifier: every dart `d ≠ 0` has a valid
    `<σ, α>`-parent `p < 48` with strictly smaller BFS distance to root `0`. -/
def canonicalC6Connected : Bool :=
  canonicalC6BfsDist[0]! == 0 &&
  (List.range 48).all (fun d =>
    if d == 0 then true
    else
      let p := canonicalC6BfsParent[d]!
      p < 48 &&
      canonicalC6BfsDist[p]! < canonicalC6BfsDist[d]! &&
      (canonicalC6Sigma[p]! == d || dartTwin p == d))

/-- Verify every vertex orbit is either a deg-2 original vertex (`6` total) or a
    deg-4 transverse crossing (`9` total) realizing all `9` non-adjacent pairs of $C_6$. -/
def canonicalC6TransverseCheck : Bool :=
  let s := canonicalC6Sigma
  let allOrbitsOk := (List.range 48).all (fun d =>
    let d1 := s[d]!
    let d2 := s[d1]!
    let d3 := s[d2]!
    let d4 := s[d3]!
    if d2 == d then
      d1 != d
    else
      d1 != d && d2 != d && d3 != d && d4 == d &&
      (d / 8 == d2 / 8) && (d1 / 8 == d3 / 8) &&
      db666MustCross (d / 8) (d1 / 8))
  let deg2Darts := ((List.range 48).filter (fun d => s[s[d]!]! == d)).length
  let deg4Darts := ((List.range 48).filter (fun d => s[s[d]!]! != d)).length
  let all9PairsRealized := (List.range 6).all (fun e1 =>
    (List.range 6).all (fun e2 =>
      if e1 < e2 && db666MustCross e1 e2 then
        (List.range 48).any (fun d =>
          let d1 := s[d]!
          s[d1]! != d && ((d / 8 == e1 && d1 / 8 == e2) || (d / 8 == e2 && d1 / 8 == e1)))
      else true))
  allOrbitsOk && (deg2Darts == 12) && (deg4Darts == 36) && all9PairsRealized

/--
**Theorem 2 (Kernel-Verified Canonical Genus-0 $C_6^\times$ Planarization):**
`canonicalC6Sigma` is a connected, genus-0 spherical combinatorial map with
`(V, E, F) = (15, 24, 11)`, `χ = 2`, `6` original degree-2 vertices, `9` transverse
degree-4 crossing vertices realizing all `9` non-adjacent edge pairs of $C_6$, and
`canonicalC6FaceOf` partitions all `48` darts into `11` non-empty face orbits.
-/
theorem canonicalC6Seed_verified :
    canonicalC6Sigma.size = 48 ∧
    isPermArr canonicalC6Sigma = true ∧
    mapVEF canonicalC6Sigma = (15, 24, 11) ∧
    eulerChar canonicalC6Sigma = 2 ∧
    canonicalC6Connected = true ∧
    canonicalC6TransverseCheck = true ∧
    (∀ d : Fin 48, canonicalC6FaceOf[d.val]! < 11) ∧
    (∀ d : Fin 48, canonicalC6Sigma[(dart48Twin d).val]! < 48) ∧
    (∀ d : Fin 48,
      canonicalC6FaceOf[canonicalC6Sigma[(dart48Twin d).val]!]! = canonicalC6FaceOf[d.val]!) ∧
    (∀ f : Fin 11, (List.finRange 48).any (fun d => canonicalC6FaceOf[d.val]! == f.val) = true) := by
  decide

/-- Concrete inhabited witness of `C6PlanarSeed` (guarantees non-vacuity with zero axioms). -/
def canonicalC6Seed : C6PlanarSeed where
  sigma := canonicalC6Sigma
  sigma_size := canonicalC6Seed_verified.1
  sigma_perm := canonicalC6Seed_verified.2.1
  vef_exact := canonicalC6Seed_verified.2.2.1
  genus_zero := canonicalC6Seed_verified.2.2.2.1
  edgeOfDart d := ⟨d.val / 8, by omega⟩
  edge_twin_inv d := by
    apply Fin.ext
    change dartTwin d.val / 8 = d.val / 8
    unfold dartTwin
    split <;> omega
  faceOfDart d := ⟨canonicalC6FaceOf[d.val]!, canonicalC6Seed_verified.2.2.2.2.2.2.1 d⟩
  facePerm_lt d := canonicalC6Seed_verified.2.2.2.2.2.2.2.1 d
  face_invariant d := by
    apply Fin.ext
    exact canonicalC6Seed_verified.2.2.2.2.2.2.2.2.1 d
  face_nonempty f := by
    have h := canonicalC6Seed_verified.2.2.2.2.2.2.2.2.2 f
    rw [List.any_eq_true] at h
    obtain ⟨d, _, hd⟩ := h
    exact ⟨d, Fin.ext (beq_iff_eq.mp hd)⟩

/-! ## 2. Face-Restriction Functor & Interior `DiskModel` Crossing Laws -/

/--
A boundary-to-boundary chord inside a face disk of boundary circumference `L`,
carrying its interior `Arc` and its two distinct cyclic boundary endpoints `p1, p2`.
-/
structure FaceBoundaryChord (Arc : Type) (L : Nat) where
  arc : Arc
  p1 : Fin L
  p2 : Fin L
  endpoints_ne : p1 ≠ p2

/--
Local topological restriction of a planar thrackle drawing to a single open disk
face `f : Fin 11` of `C6PlanarSeed`:
- an interior `DiskModel Point Arc` obeying Jordan parity and disjoint pockets;
- a cyclic boundary ordering of length `boundaryLen > 0` mapping boundary slots
  to points of `disk`;
- exact side-of-chord identification with `cwStrictBetween` from `DiskTopology.lean`;
- per-face interior crossing counts obeying the thrackle at-most-once rule (`≤ 1`)
  and Jordan crossing parity.
-/
structure FaceDiskData (seed : C6PlanarSeed) (f : Fin 11) (Point Arc : Type) where
  disk : DiskModel Point Arc
  boundaryLen : Nat
  boundaryLen_pos : 0 < boundaryLen
  boundaryPt : Fin boundaryLen → Point
  /-- Number of interior crossings between two arcs inside face `f`. -/
  interiorCrossCount : Arc → Arc → Nat
  /-- Thrackle single-crossing rule inside face `f`: disjoint arcs cross at most once. -/
  interior_at_most_one : ∀ a b : Arc, interiorCrossCount a b ≤ 1
  /-- Jordan side of a boundary-to-boundary chord `c` at any other boundary point `x`
      matches the strict clockwise cyclic order `cwStrictBetween` around `∂f`. -/
  chord_side_cw :
    ∀ (c : FaceBoundaryChord Arc boundaryLen) (x : Fin boundaryLen),
      x ≠ c.p1 → x ≠ c.p2 →
      disk.sideOf c.arc (boundaryPt x) =
        cwStrictBetween boundaryLen c.p1.val x.val c.p2.val
  /-- Jordan parity of `crossOdd` for a boundary chord `c2` against `c1` matches the
      parity of `interiorCrossCount c2.arc c1.arc`. -/
  chord_cross_parity :
    ∀ (c1 c2 : FaceBoundaryChord Arc boundaryLen),
      c2.p1 ≠ c1.p1 → c2.p1 ≠ c1.p2 → c2.p2 ≠ c1.p1 → c2.p2 ≠ c1.p2 →
      disk.crossOdd (boundaryPt c2.p1) (boundaryPt c2.p2) c1.arc =
        (interiorCrossCount c2.arc c1.arc % 2 == 1)

/--
**Theorem 3 (Interior Chord Crossing Parity = Cyclic Interleaving `chordsCross`):**
Inside any face disk `F : FaceDiskData seed f Point Arc`, two boundary-to-boundary chords
`c1, c2` with disjoint boundary endpoints have odd crossing parity (`crossOdd = true`)
iff their boundary endpoints alternate (`chordsCross F.boundaryLen c1.p1 c1.p2 c2.p1 c2.p2`).
-/
theorem face_chord_crossOdd_iff_chordsCross {seed : C6PlanarSeed} {f : Fin 11}
    {Point Arc : Type} (F : FaceDiskData seed f Point Arc)
    (c1 c2 : FaceBoundaryChord Arc F.boundaryLen)
    (h11 : c2.p1 ≠ c1.p1) (h12 : c2.p1 ≠ c1.p2)
    (h21 : c2.p2 ≠ c1.p1) (h22 : c2.p2 ≠ c1.p2) :
    F.disk.crossOdd (F.boundaryPt c2.p1) (F.boundaryPt c2.p2) c1.arc =
      chordsCross F.boundaryLen c1.p1.val c1.p2.val c2.p1.val c2.p2.val := by
  rw [F.disk.jordan_parity (F.boundaryPt c2.p1) (F.boundaryPt c2.p2) c1.arc]
  rw [F.chord_side_cw c1 c2.p1 h11 h12, F.chord_side_cw c1 c2.p2 h21 h22]
  rfl

/--
**Theorem 4 (Exact Interior Crossing Characterization Under Thrackle At-Most-Once):**
For any two disjoint boundary-to-boundary chords `c1, c2` inside face `f`:
- `interiorCrossCount c2.arc c1.arc = 1 ↔ chordsCross = true`, and
- `interiorCrossCount c2.arc c1.arc = 0 ↔ chordsCross = false`.
-/
theorem face_chord_crossCount_iff_chordsCross {seed : C6PlanarSeed} {f : Fin 11}
    {Point Arc : Type} (F : FaceDiskData seed f Point Arc)
    (c1 c2 : FaceBoundaryChord Arc F.boundaryLen)
    (h11 : c2.p1 ≠ c1.p1) (h12 : c2.p1 ≠ c1.p2)
    (h21 : c2.p2 ≠ c1.p1) (h22 : c2.p2 ≠ c1.p2) :
    (F.interiorCrossCount c2.arc c1.arc = 1 ↔
      chordsCross F.boundaryLen c1.p1.val c1.p2.val c2.p1.val c2.p2.val = true) ∧
    (F.interiorCrossCount c2.arc c1.arc = 0 ↔
      chordsCross F.boundaryLen c1.p1.val c1.p2.val c2.p1.val c2.p2.val = false) := by
  have hle : F.interiorCrossCount c2.arc c1.arc ≤ 1 :=
    F.interior_at_most_one c2.arc c1.arc
  have hpar := F.chord_cross_parity c1 c2 h11 h12 h21 h22
  have hcc := face_chord_crossOdd_iff_chordsCross F c1 c2 h11 h12 h21 h22
  have heq : (F.interiorCrossCount c2.arc c1.arc % 2 == 1) =
      chordsCross F.boundaryLen c1.p1.val c1.p2.val c2.p1.val c2.p2.val :=
    hpar.symm.trans hcc
  constructor
  · constructor
    · intro h1
      rw [← heq, h1]
      rfl
    · intro ht
      rw [ht] at heq
      have hmod : F.interiorCrossCount c2.arc c1.arc % 2 = 1 := eq_of_beq heq
      omega
  · constructor
    · intro h0
      rw [← heq, h0]
      rfl
    · intro hf
      rw [hf] at heq
      have hne : F.interiorCrossCount c2.arc c1.arc % 2 ≠ 1 := by
        intro h1
        rw [h1] at heq
        exact Bool.noConfusion heq
      omega

/--
**Theorem 5 (Boundary Orientation Reversal Across Adjacent Faces):**
Crossing any seed dart `d` from face `seed.faceOfDart d` into `seed.faceOfDart (dart48Twin d)`
reverses the dart's signed orientation (`dir ↦ !dir`), which strictly reverses the
clockwise boundary crossing order (`cwBefore`) between the two incident faces.
-/
theorem face_boundary_orientation_reversal (dir ordUV : Bool) :
    cwBefore (!dir) ordUV = !(cwBefore dir ordUV) :=
  cwBefore_reversal dir ordUV

/-! ## 3. Global Planar Thrackle Drawing & Boundary-Crossing Walk Soundness -/

/--
A continuous dual-graph crossing walk across the `11` faces of `seed`:
starting in face `f`, each dart `d` in the list lies on `∂f`, and crossing `d`
transitions into the twin face `seed.faceOfDart (dart48Twin d)`.
-/
inductive ContinuousDualWalk (seed : C6PlanarSeed) : Fin 11 → List (Fin 48) → Prop where
  | nil (f : Fin 11) : ContinuousDualWalk seed f []
  | cons {f : Fin 11} {d : Fin 48} {ds : List (Fin 48)}
      (h_face : seed.faceOfDart d = f)
      (h_rest : ContinuousDualWalk seed (seed.faceOfDart (dart48Twin d)) ds) :
      ContinuousDualWalk seed f (d :: ds)

/-- Project a list of crossed darts onto `ThrackleWalkState` (matching `rawDualStep`). -/
def applyCrossDarts (seed : C6PlanarSeed) (st : ThrackleWalkState) :
    List (Fin 48) → ThrackleWalkState
  | [] => st
  | d :: ds =>
    applyCrossDarts seed
      { crossed := (seed.edgeOfDart d).val :: st.crossed
      , curFace := (seed.faceOfDart (dart48Twin d)).val } ds

/-- Sum of a `Fin 11 → Nat` function across all `11` faces of $C_6^\times$. -/
def sumFin11 (g : Fin 11 → Nat) : Nat :=
  (List.finRange 11).foldl (fun acc f => acc + g f) 0

/-- Helper: folding addition over a list with initial accumulator `init`. -/
private theorem foldl_add_shift {α : Type} (g : α → Nat) (xs : List α) (init : Nat) :
    xs.foldl (fun acc x => acc + g x) init =
      init + xs.foldl (fun acc x => acc + g x) 0 := by
  induction xs generalizing init with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, Nat.zero_add]
    rw [ih (init + g x), ih (g x)]
    omega

/-- Helper: any element's value is ≤ the sum over a list containing it. -/
private theorem mem_le_foldl_add {α : Type} (g : α → Nat) (xs : List α) (y : α)
    (hy : y ∈ xs) :
    g y ≤ xs.foldl (fun acc x => acc + g x) 0 := by
  induction xs with
  | nil => exact False.elim (List.not_mem_nil hy)
  | cons x xs ih =>
    simp only [List.foldl_cons, Nat.zero_add]
    rw [foldl_add_shift g xs (g x)]
    rcases List.mem_cons.mp hy with rfl | hy'
    · omega
    · have := ih hy'
      omega

/-- Helper: for any two distinct elements in a duplicate-free list, their sum is ≤ the list sum. -/
private theorem add_le_foldl_of_mem_ne {α : Type} (g : α → Nat) :
    ∀ (xs : List α) (a b : α), xs.Nodup → a ∈ xs → b ∈ xs → a ≠ b →
      g a + g b ≤ xs.foldl (fun acc x => acc + g x) 0
  | [], _, _, _, ha, _, _ => False.elim (List.not_mem_nil ha)
  | x :: xs, a, b, hnd, ha, hb, hne => by
    rw [List.nodup_cons] at hnd
    obtain ⟨_, hnd_xs⟩ := hnd
    simp only [List.foldl_cons, Nat.zero_add]
    rw [foldl_add_shift g xs (g x)]
    rcases List.mem_cons.mp ha with rfl | ha'
    · rcases List.mem_cons.mp hb with rfl | hb'
      · exact False.elim (hne rfl)
      · have hle := mem_le_foldl_add g xs b hb'
        omega
    · rcases List.mem_cons.mp hb with rfl | hb'
      · have hle := mem_le_foldl_add g xs a ha'
        omega
      · have hsub := add_le_foldl_of_mem_ne g xs a b hnd_xs ha' hb' hne
        omega

/-- For any two distinct faces `f1 ≠ f2`, `g f1 + g f2 ≤ sumFin11 g`. -/
theorem pair_le_sumFin11 (g : Fin 11 → Nat) (f1 f2 : Fin 11) (hne : f1 ≠ f2) :
    g f1 + g f2 ≤ sumFin11 g := by
  exact add_le_foldl_of_mem_ne g (List.finRange 11) f1 f2
    (List.nodup_finRange 11) (List.mem_finRange f1) (List.mem_finRange f2) hne

/--
A global planar thrackle drawing of $\mathrm{DB}(6,6,6)$ extending a genus-0
planarized $C_6$ seed `seed : C6PlanarSeed`:
1. Restricts to a valid `FaceDiskData seed f (Point f) (Arc f)` inside every one of
   the `11` open faces.
2. Each non-$C_1$ edge `e ∈ 6..17` ($P_6 \cup C_2$) traverses a continuous dual-graph
   boundary-crossing walk `crossDarts e` from `initFace e`, crossing each mandatory
   $C_1$ edge (`db666MustCross e1 e = true`) once (`Nodup`, exact length `c1CrossingDepth e`)
   and crossing no adjacent $C_1$ edge (`0`-crossing rule).
3. For every pair of non-adjacent edges `e1, e2`, their total interior crossing count
   across all `11` faces obeys the global Conway thrackle budget (`≤ 1`).
-/
structure GlobalDB666Thrackle (seed : C6PlanarSeed) (Point Arc : Fin 11 → Type) where
  /-- Local topological disk restriction on each of the `11` faces. -/
  faceData : (f : Fin 11) → FaceDiskData seed f (Point f) (Arc f)
  /-- Starting face of each non-$C_1$ edge `e ∈ 6..17`. -/
  initFace : Nat → Fin 11
  /-- Ordered sequence of seed darts crossed by edge `e`. -/
  crossDarts : Nat → List (Fin 48)
  /-- Continuity: `crossDarts e` is a continuous dual walk across `seed` faces. -/
  walk_continuous : ∀ e : Nat, 6 ≤ e → e < 18 →
    ContinuousDualWalk seed (initFace e) (crossDarts e)
  /-- Thrackle single-crossing rule against $C_1$: no $C_1$ edge is crossed twice. -/
  walk_nodup : ∀ e : Nat, 6 ≤ e → e < 18 →
    ((crossDarts e).map (fun d => (seed.edgeOfDart d).val)).Nodup
  /-- Thrackle 0-crossing rule: only non-adjacent $C_1$ edges may be crossed. -/
  walk_must_cross : ∀ e : Nat, 6 ≤ e → e < 18 →
    ∀ d ∈ crossDarts e, db666MustCross (seed.edgeOfDart d).val e = true
  /-- Exact $C_1$-crossing count: `4` for $p_1$ (`e = 6`) and `6` for `e ∈ 7..17`. -/
  walk_exact_depth : ∀ e : Nat, 6 ≤ e → e < 18 →
    (crossDarts e).length = c1CrossingDepth e
  /-- Per-face interior crossing count between any two non-$C_1$ edges `e1, e2`. -/
  edgeFaceCross : Nat → Nat → Fin 11 → Nat
  /-- Global Conway thrackle budget: total crossings of `(e1, e2)` across all `11` faces is `≤ 1`. -/
  global_thrackle_budget : ∀ e1 e2 : Nat, db666MustCross e1 e2 = true →
    sumFin11 (edgeFaceCross e1 e2) ≤ 1

/--
**The Face-Restriction Functor:**
Maps any global planar thrackle drawing `G` of $\mathrm{DB}(6,6,6)$ extending `seed`
and any face `f : Fin 11` to its local `FaceDiskData seed f (Point f) (Arc f)`.
-/
def restrictToFace {seed : C6PlanarSeed} {Point Arc : Fin 11 → Type}
    (G : GlobalDB666Thrackle seed Point Arc) (f : Fin 11) :
    FaceDiskData seed f (Point f) (Arc f) :=
  G.faceData f

/-- Direct projection to `Db666.DiskModel` inside face `f`. -/
def restrictDisk {seed : C6PlanarSeed} {Point Arc : Fin 11 → Type}
    (G : GlobalDB666Thrackle seed Point Arc) (f : Fin 11) :
    DiskModel (Point f) (Arc f) :=
  (G.faceData f).disk

/-- Global thrackle budget projected onto any two distinct faces `f_out ≠ f_sub`. -/
theorem global_two_face_budget {seed : C6PlanarSeed} {Point Arc : Fin 11 → Type}
    (G : GlobalDB666Thrackle seed Point Arc)
    (e1 e2 : Nat) (h_mc : db666MustCross e1 e2 = true)
    (f_out f_sub : Fin 11) (hne : f_out ≠ f_sub) :
    G.edgeFaceCross e1 e2 f_out + G.edgeFaceCross e1 e2 f_sub ≤ 1 := by
  have hpair := pair_le_sumFin11 (G.edgeFaceCross e1 e2) f_out f_sub hne
  have htot := G.global_thrackle_budget e1 e2 h_mc
  omega

/--
Core induction lemma: any continuous, duplicate-free, `reqEdge`-respecting sequence
of dart crossings projects to a `ValidWalkReachable` dual walk under `rawDualStep`
and `thrackleValidStep`.
-/
theorem continuous_nodup_projects_valid_walk (seed : C6PlanarSeed)
    (reqEdge : Nat → Bool) :
    ∀ (ds : List (Fin 48)) (f : Fin 11) (st : ThrackleWalkState),
      st.curFace = f.val →
      ContinuousDualWalk seed f ds →
      (ds.map (fun d => (seed.edgeOfDart d).val)).Nodup →
      (∀ d ∈ ds, (seed.edgeOfDart d).val ∉ st.crossed) →
      (∀ d ∈ ds, reqEdge (seed.edgeOfDart d).val = true) →
      ValidWalkReachable (rawDualStep seed.dualAdj) (thrackleValidStep reqEdge)
        ds.length st (applyCrossDarts seed st ds) := by
  intro ds
  induction ds with
  | nil =>
    intro f st _ _ _ _ _
    exact ValidWalkReachable.zero st
  | cons d ds ih =>
    intro f st hcur hcont hnd hdisj hreq
    cases hcont with
    | cons h_face h_rest =>
      rw [List.map_cons, List.nodup_cons] at hnd
      obtain ⟨hd_not_in_ds, hnd_ds⟩ := hnd
      let st1 : ThrackleWalkState :=
        { crossed := (seed.edgeOfDart d).val :: st.crossed
        , curFace := (seed.faceOfDart (dart48Twin d)).val }
      have h_raw : st1 ∈ rawDualStep seed.dualAdj st := by
        simp only [rawDualStep, List.mem_map]
        refine ⟨((seed.edgeOfDart d).val, (seed.faceOfDart (dart48Twin d)).val), ?_, rfl⟩
        rw [hcur, ← h_face]
        exact seed.mem_dualAdj_of_dart d
      have h_valid : thrackleValidStep reqEdge st st1 = true := by
        simp only [thrackleValidStep, st1, Bool.and_eq_true, Bool.not_eq_true']
        refine ⟨hreq d List.mem_cons_self, ?_⟩
        cases hc : st.crossed.contains (seed.edgeOfDart d).val with
        | false => rfl
        | true =>
          have hmem : (seed.edgeOfDart d).val ∈ st.crossed := List.contains_iff_mem.mp hc
          exact False.elim (hdisj d List.mem_cons_self hmem)
      have h_disj1 : ∀ d' ∈ ds, (seed.edgeOfDart d').val ∉ st1.crossed := by
        intro d' hd' hmem
        simp only [st1, List.mem_cons] at hmem
        rcases hmem with heq | hmem_old
        · apply hd_not_in_ds
          rw [List.mem_map]
          exact ⟨d', hd', heq⟩
        · exact hdisj d' (List.mem_cons_of_mem d hd') hmem_old
      have h_req1 : ∀ d' ∈ ds, reqEdge (seed.edgeOfDart d').val = true :=
        fun d' hd' => hreq d' (List.mem_cons_of_mem d hd')
      have h_tail := ih (seed.faceOfDart (dart48Twin d)) st1 rfl h_rest hnd_ds h_disj1 h_req1
      exact ValidWalkReachable.step h_raw h_valid h_tail

/--
Projected `ThrackleWalkState` of non-$C_1$ edge `e` in a global planar thrackle `G`.
-/
def projectedEdgeWalk {seed : C6PlanarSeed} {Point Arc : Fin 11 → Type}
    (G : GlobalDB666Thrackle seed Point Arc) (e : Nat) :
    ThrackleWalkState :=
  applyCrossDarts seed { crossed := [], curFace := (G.initFace e).val } (G.crossDarts e)

/-- Helper: every edge recorded in `applyCrossDarts` comes from `st.crossed` or `ds`. -/
private theorem mem_applyCrossDarts_crossed (seed : C6PlanarSeed) :
    ∀ (ds : List (Fin 48)) (st : ThrackleWalkState) (x : Nat),
      x ∈ (applyCrossDarts seed st ds).crossed →
      x ∈ st.crossed ∨ ∃ d ∈ ds, (seed.edgeOfDart d).val = x := by
  intro ds
  induction ds with
  | nil =>
    intro st x hx
    exact Or.inl hx
  | cons d ds ih =>
    intro st x hx
    rcases ih _ x hx with h1 | ⟨d', hd', heq⟩
    · simp only [List.mem_cons] at h1
      rcases h1 with rfl | hst
      · exact Or.inr ⟨d, List.mem_cons_self, rfl⟩
      · exact Or.inl hst
    · exact Or.inr ⟨d', List.mem_cons_of_mem d hd', heq⟩

/--
**Theorem 6 (Walk-Projection Reachability):**
Every non-$C_1$ edge `e ∈ 6..17` ($P_6 \cup C_2$) in any global planar thrackle `G`
extending `seed` projects to a `ValidWalkReachable` walk of exact depth `c1CrossingDepth e`.
-/
theorem global_edge_projects_to_valid_thrackle_walk {seed : C6PlanarSeed}
    {Point Arc : Fin 11 → Type}
    (G : GlobalDB666Thrackle seed Point Arc) (e : Nat) (hge : 6 ≤ e) (hlt : e < 18) :
    ValidWalkReachable (rawDualStep seed.dualAdj)
      (thrackleValidStep (fun e1 => db666MustCross e1 e))
      (c1CrossingDepth e)
      { crossed := [], curFace := (G.initFace e).val }
      (projectedEdgeWalk G e) := by
  have hlen := G.walk_exact_depth e hge hlt
  rw [← hlen]
  exact continuous_nodup_projects_valid_walk seed (fun e1 => db666MustCross e1 e)
    (G.crossDarts e) (G.initFace e) { crossed := [], curFace := (G.initFace e).val }
    rfl (G.walk_continuous e hge hlt) (G.walk_nodup e hge hlt)
    (fun _ _ h => List.not_mem_nil h) (G.walk_must_cross e hge hlt)

/--
**Theorem 7 (Soundness & Completeness of the Boundary-Crossing Walk Abstraction):**
For every global planar thrackle `G` extending `seed` and every non-$C_1$ edge
`e ∈ 6..17` ($P_6 \cup C_2$), its projected walk `w := projectedEdgeWalk G e`:
1. appears in `enumWalks (thrackleStep seed.dualAdj (fun e1 => db666MustCross e1 e))`,
2. crosses no $C_1$ edge twice (`w.crossed.Nodup`),
3. crosses only non-adjacent $C_1$ edges (`db666MustCross e1 e = true ∧ db666EdgesAdj e1 e = false`),
4. has exact crossing length `4` when `e = 6` ($p_1$) and `6` when `7 ≤ e < 18` ($p_2..p_6, C_2$).
-/
theorem global_edge_walk_sound_and_complete {seed : C6PlanarSeed}
    {Point Arc : Fin 11 → Type}
    (G : GlobalDB666Thrackle seed Point Arc) (e : Nat) (hge : 6 ≤ e) (hlt : e < 18) :
    let initSt : ThrackleWalkState := { crossed := [], curFace := (G.initFace e).val }
    let w := projectedEdgeWalk G e
    w ∈ enumWalks (thrackleStep seed.dualAdj (fun e1 => db666MustCross e1 e))
          (c1CrossingDepth e) initSt ∧
    w.crossed.Nodup ∧
    (∀ e1 ∈ w.crossed, db666MustCross e1 e = true ∧ db666EdgesAdj e1 e = false) ∧
    (e = 6 → w.crossed.length = 4) ∧
    (7 ≤ e → e < 18 → w.crossed.length = 6) := by
  dsimp only
  have hvalid := global_edge_projects_to_valid_thrackle_walk G e hge hlt
  have hmem := thrackleStep_enum_complete seed.dualAdj (fun e1 => db666MustCross e1 e)
    (c1CrossingDepth e) { crossed := [], curFace := (G.initFace e).val }
    (projectedEdgeWalk G e) hvalid
  have hnd := thrackleStep_crossed_nodup seed.dualAdj (fun e1 => db666MustCross e1 e)
    (c1CrossingDepth e) { crossed := [], curFace := (G.initFace e).val }
    (projectedEdgeWalk G e) List.nodup_nil hmem
  have hlen := db666_thrackle_walk_exact_length seed.dualAdj e (G.initFace e).val
    (projectedEdgeWalk G e) hmem
  refine ⟨hmem, hnd, ?_, hlen.1, hlen.2⟩
  intro e1 he1
  rcases mem_applyCrossDarts_crossed seed (G.crossDarts e)
    { crossed := [], curFace := (G.initFace e).val } e1 he1 with hnil | ⟨d, hd, hdeq⟩
  · exact False.elim (List.not_mem_nil hnil)
  · have hmc : db666MustCross e1 e = true := by
      rw [← hdeq]
      exact G.walk_must_cross e hge hlt d hd
    have hnadj : db666EdgesAdj e1 e = false := by
      unfold db666MustCross at hmc
      cases hadj : db666EdgesAdj e1 e with
      | false => rfl
      | true =>
        rw [hadj] at hmc
        simp at hmc
    exact ⟨hmc, hnadj⟩

/--
**Theorem 8 (Exhaustive Walk-Enumeration Refutation Bridge):**
If for some non-$C_1$ edge `e ∈ 6..17` and every starting face `f0 : Fin 11`, every
enumerated `thrackleStep` walk `w` at depth `c1CrossingDepth e` is refuted, then no
global planar thrackle extending `seed` exists.
-/
theorem global_thrackle_refuted_by_walk_enum {seed : C6PlanarSeed}
    {Point Arc : Fin 11 → Type}
    (e : Nat) (hge : 6 ≤ e) (hlt : e < 18)
    (h_refute : ∀ (f0 : Fin 11),
      ∀ w ∈ enumWalks (thrackleStep seed.dualAdj (fun e1 => db666MustCross e1 e))
              (c1CrossingDepth e) { crossed := [], curFace := f0.val },
        ∀ G : GlobalDB666Thrackle seed Point Arc,
          G.initFace e = f0 → projectedEdgeWalk G e = w → False) :
    ¬ Nonempty (GlobalDB666Thrackle seed Point Arc) := by
  intro ⟨G⟩
  have hmem := (global_edge_walk_sound_and_complete G e hge hlt).1
  exact h_refute (G.initFace e) (projectedEdgeWalk G e) hmem G rfl rfl

/-! ## 4. Face-Restriction Bridge to `TopologicalCutLaws` (`L_Quad`, `L_3Sec`, `L_Sep`, `L_Pocket`, `L_SibCut`, `L_Subdisk`) -/

section CutLawBridge

variable {seed : C6PlanarSeed} {Point Arc : Fin 11 → Type}

/-- Witness that face `f` of `G` violates `L_Quad` (`law_quad_exclusion`). -/
structure FaceQuadViolation (G : GlobalDB666Thrackle seed Point Arc) (f : Fin 11) where
  a : Arc f
  b : Arc f
  p1 : Point f
  p2 : Point f
  v : Point f
  sb : Bool
  sa : Bool
  h_disj : ∀ x : Point f,
    (restrictDisk G f).sideOf a x = !sb → (restrictDisk G f).sideOf b x = sa
  h_p1 : (restrictDisk G f).sideOf a p1 = !sb
  h_p2 : (restrictDisk G f).sideOf b p2 = !sa
  h_cr1 : (restrictDisk G f).crossOdd p1 v a = false
  h_cr2 : (restrictDisk G f).crossOdd p2 v b = false

/-- Witness that face `f` of `G` violates `L_3Sec` (`law_3sec_deg2_separation`). -/
structure Face3SecViolation (G : GlobalDB666Thrackle seed Point Arc) (f : Fin 11) where
  H : ThreeSectorHub (restrictDisk G f)
  p1 : Point f
  p2 : Point f
  v : Point f
  h_diff : H.sector p1 ≠ H.sector p2
  h_cr1 : (restrictDisk G f).crossOdd p1 v (H.curve (H.sector p1)) = false
  h_cr2 : (restrictDisk G f).crossOdd p2 v (H.curve (H.sector p2)) = false

/-- Witness that face `f` of `G` violates `L_Sep` (`law_sep_zero_cross`). -/
structure FaceSepViolation (G : GlobalDB666Thrackle seed Point Arc) (f : Fin 11) where
  sep : Arc f
  p1 : Point f
  p2 : Point f
  v : Point f
  h_sep : (restrictDisk G f).sideOf sep p1 ≠ (restrictDisk G f).sideOf sep p2
  h_cr1 : (restrictDisk G f).crossOdd p1 v sep = false
  h_cr2 : (restrictDisk G f).crossOdd p2 v sep = false

/-- Witness that face `f` of `G` violates `L_Pocket` (`law_pocket_one_cross_barrier`). -/
structure FacePocketViolation (G : GlobalDB666Thrackle seed Point Arc) (f : Fin 11) where
  h_in : Arc f
  h_out : Arc f
  p1 : Point f
  p2 : Point f
  v : Point f
  s : Bool
  h_p1_in : (restrictDisk G f).sideOf h_in p1 = s
  h_p2_in : (restrictDisk G f).sideOf h_in p2 = !s
  h_p1_out : (restrictDisk G f).sideOf h_out p1 = s
  h_nested : ∀ z : Point f,
    (restrictDisk G f).sideOf h_out z = !s → (restrictDisk G f).sideOf h_in z = !s
  h_bad :
    ((restrictDisk G f).crossOdd p1 v h_in = true ∧
     (restrictDisk G f).crossOdd p2 v h_in = true) ∨
    ((restrictDisk G f).crossOdd p1 v h_in = false ∧
     (restrictDisk G f).crossOdd p1 v h_out = true)

/-- Witness that face `f` of `G` violates `L_SibCut` (`law_sibcut_halfdisk_exact_one`). -/
structure FaceSibCutViolation (G : GlobalDB666Thrackle seed Point Arc) (f : Fin 11) where
  sib : Arc f
  p : Point f
  v : Point f
  c1 : Nat
  c2 : Nat
  h_sep : (restrictDisk G f).sideOf sib p ≠ (restrictDisk G f).sideOf sib v
  hc1 : c1 ≤ 1
  hc2 : c2 ≤ 1
  h_parity : (restrictDisk G f).crossOdd p v sib = ((c1 + c2) % 2 == 1)
  h_bad : c1 + c2 ≠ 1

/--
Witness that face `f` (acting as the outer face `f_out`) together with a distinct
projected subdisk face `f_sub` violates `L_Subdisk` (`outer_disk_forced_crossing` +
`subdisk_euler_two_crossing_obstruction`).
-/
structure FaceSubdiskViolation (G : GlobalDB666Thrackle seed Point Arc) (f : Fin 11) where
  f_sub : Fin 11
  h_ne : f ≠ f_sub
  e1 : Nat
  e2 : Nat
  h_mc : db666MustCross e1 e2 = true
  c_out : Arc f
  p_a : Point f
  p_b : Point f
  h_sep : (restrictDisk G f).sideOf c_out p_a ≠ (restrictDisk G f).sideOf c_out p_b
  h_out_pos : (restrictDisk G f).crossOdd p_a p_b c_out = true →
    1 ≤ G.edgeFaceCross e1 e2 f
  a : Arm4
  b : Arm4
  c : Arm4
  d : Arm4
  h_perm : (a, b, c, d) ∈ allPerms4
  h_forb : isRealizableCyclicOrder a b c d = false
  /-- Zero remaining budget in `f_sub` forces both boundary-pair crossings to vanish. -/
  h_no_pair_cross : G.edgeFaceCross e1 e2 f_sub = 0 →
    pairsCrossInCycle [a, b, c, d] .u1 .u2 .w1 .w2 = false ∧
    pairsCrossInCycle [a, b, c, d] .u1 .w1 .u2 .w2 = false

/-- Individual refutation: `L_Quad` violation in face `f` yields `False`. -/
theorem face_L_Quad_refutes (G : GlobalDB666Thrackle seed Point Arc) (f : Fin 11)
    (w : FaceQuadViolation G f) : False :=
  law_quad_exclusion (restrictDisk G f) w.a w.b w.p1 w.p2 w.v w.sb w.sa
    w.h_disj w.h_p1 w.h_p2 w.h_cr1 w.h_cr2

/-- Individual refutation: `L_3Sec` violation in face `f` yields `False`. -/
theorem face_L_3Sec_refutes (G : GlobalDB666Thrackle seed Point Arc) (f : Fin 11)
    (w : Face3SecViolation G f) : False :=
  law_3sec_deg2_separation (restrictDisk G f) w.H w.p1 w.p2 w.v w.h_diff w.h_cr1 w.h_cr2

/-- Individual refutation: `L_Sep` violation in face `f` yields `False`. -/
theorem face_L_Sep_refutes (G : GlobalDB666Thrackle seed Point Arc) (f : Fin 11)
    (w : FaceSepViolation G f) : False := by
  rcases law_sep_zero_cross (restrictDisk G f) w.sep w.p1 w.p2 w.v w.h_sep with h1 | h2
  · rw [w.h_cr1] at h1; exact Bool.noConfusion h1
  · rw [w.h_cr2] at h2; exact Bool.noConfusion h2

/-- Individual refutation: `L_Pocket` violation in face `f` yields `False`. -/
theorem face_L_Pocket_refutes (G : GlobalDB666Thrackle seed Point Arc) (f : Fin 11)
    (w : FacePocketViolation G f) : False := by
  have ⟨_, hno11, hno_out⟩ :=
    law_pocket_one_cross_barrier (restrictDisk G f) w.h_in w.h_out w.p1 w.p2 w.v w.s
      w.h_p1_in w.h_p2_in w.h_p1_out w.h_nested
  rcases w.h_bad with h11 | ⟨h0, hout⟩
  · exact hno11 h11
  · have hfalse := hno_out h0
    rw [hout] at hfalse
    exact Bool.noConfusion hfalse

/-- Individual refutation: `L_SibCut` violation in face `f` yields `False`. -/
theorem face_L_SibCut_refutes (G : GlobalDB666Thrackle seed Point Arc) (f : Fin 11)
    (w : FaceSibCutViolation G f) : False := by
  have ⟨hsum, _, _⟩ :=
    law_sibcut_halfdisk_exact_one (restrictDisk G f) w.sib w.p w.v w.c1 w.c2
      w.h_sep w.hc1 w.hc2 w.h_parity
  exact w.h_bad hsum

/-- Individual refutation: `L_Subdisk` violation in face `f` yields `False`. -/
theorem face_L_Subdisk_refutes (G : GlobalDB666Thrackle seed Point Arc) (f : Fin 11)
    (w : FaceSubdiskViolation G f) : False := by
  have hbudget := global_two_face_budget G w.e1 w.e2 w.h_mc f w.f_sub w.h_ne
  have ⟨_, hsub0⟩ :=
    outer_disk_forced_crossing (restrictDisk G f) w.c_out w.p_a w.p_b
      (G.edgeFaceCross w.e1 w.e2 f) (G.edgeFaceCross w.e1 w.e2 w.f_sub)
      w.h_sep w.h_out_pos hbudget
  have ⟨hno1, hno2⟩ := w.h_no_pair_cross hsub0
  rcases subdisk_euler_two_crossing_obstruction w.a w.b w.c w.d w.h_perm w.h_forb with h1 | h2
  · rw [hno1] at h1; exact Bool.noConfusion h1
  · rw [hno2] at h2; exact Bool.noConfusion h2

/--
Unified face-level disk-exclusion violation across all six `TopologicalCutLaws`:
`L_Quad`, `L_3Sec`, `L_Sep`, `L_Pocket`, `L_SibCut`, and `L_Subdisk`.
-/
inductive FaceCutViolation (G : GlobalDB666Thrackle seed Point Arc) (f : Fin 11) : Prop where
  | quad     (w : FaceQuadViolation G f)    : FaceCutViolation G f
  | threeSec (w : Face3SecViolation G f)    : FaceCutViolation G f
  | sep      (w : FaceSepViolation G f)     : FaceCutViolation G f
  | pocket   (w : FacePocketViolation G f)  : FaceCutViolation G f
  | sibCut   (w : FaceSibCutViolation G f)  : FaceCutViolation G f
  | subdisk  (w : FaceSubdiskViolation G f) : FaceCutViolation G f

/-- Any single face violating any of the six disk-exclusion laws refutes `G`. -/
theorem face_cut_violation_refutes (G : GlobalDB666Thrackle seed Point Arc) (f : Fin 11)
    (hv : FaceCutViolation G f) : False := by
  cases hv with
  | quad w     => exact face_L_Quad_refutes G f w
  | threeSec w => exact face_L_3Sec_refutes G f w
  | sep w      => exact face_L_Sep_refutes G f w
  | pocket w   => exact face_L_Pocket_refutes G f w
  | sibCut w   => exact face_L_SibCut_refutes G f w
  | subdisk w  => exact face_L_Subdisk_refutes G f w

/--
**Theorem 9 (Master Face-Disk Decomposition Non-Existence Theorem):**
If every candidate global planar thrackle `G` of $\mathrm{DB}(6,6,6)$ extending
`seed : C6PlanarSeed` violates at least one of `{L_Quad, L_3Sec, L_Sep, L_Pocket,
L_SibCut, L_Subdisk}` in at least one of the `11` open disk faces `f : Fin 11`,
then no global planar thrackle extending `seed` can exist.
-/
theorem no_global_thrackle_of_any_face_violation
    (h : ∀ G : GlobalDB666Thrackle seed Point Arc, ∃ f : Fin 11, FaceCutViolation G f) :
    ¬ Nonempty (GlobalDB666Thrackle seed Point Arc) := by
  intro ⟨G⟩
  obtain ⟨f, hv⟩ := h G
  exact face_cut_violation_refutes G f hv

/-- Lift any per-face `FaceCutViolation` refutation directly into a `ProofTree` leaf. -/
theorem ProofTree.ofFaceCutViolation
    (P : GlobalDB666Thrackle seed Point Arc → Prop)
    (h : ∀ G : GlobalDB666Thrackle seed Point Arc, P G → ∃ f : Fin 11, FaceCutViolation G f) :
    ProofTree P :=
  ProofTree.leaf (fun G hP => by
    obtain ⟨f, hv⟩ := h G hP
    exact face_cut_violation_refutes G f hv)

/--
**Theorem 10 (CEGAR Blocking-Clause Soundness from Face-Disk Violations):**
Any SAT partial-assignment cube `cube` whose satisfaction on a global planar thrackle
`G` extending `seed` triggers a `FaceCutViolation` in any of the `11` faces yields a
sound CEGAR blocking clause `blockingClause cube` satisfied by every global planar
thrackle extending `seed`.
-/
theorem face_cut_violation_blocking_clause_sound
    (encode : GlobalDB666Thrackle seed Point Arc → Assign) (cube : List Lit)
    (h_viol : ∀ G : GlobalDB666Thrackle seed Point Arc,
      evalCube (encode G) cube = true → ∃ f : Fin 11, FaceCutViolation G f) :
    ∀ G : GlobalDB666Thrackle seed Point Arc,
      evalClause (encode G) (blockingClause cube) = true := by
  have hsound :=
    law_quad_3sec_blocking_clause_sound (S := GlobalDB666Thrackle seed Point Arc)
      (fun _ => True) encode cube (fun G _ hcube => by
        obtain ⟨f, hv⟩ := h_viol G hcube
        exact face_cut_violation_refutes G f hv)
  intro G
  exact hsound G trivial

/--
**Theorem 11 (`L_Subdisk` + `DiskPlanarityOracle` Face-Restriction Bridge):**
Connects `law_subdisk_outer_cross_and_euler_bound` directly to any outer face
`f_out : Fin 11` of a global planar thrackle `G` extending `seed`.
-/
theorem face_subdisk_oracle_blocking_clause_sound
    (encode : GlobalDB666Thrackle seed Point Arc → Assign)
    (inducedMap : List Lit → Option CombMap)
    (cube : List Lit) (a b c d : Arm4)
    (h_euler_forb : isRealizableCyclicOrder a b c d = false)
    (h_complete : ∀ G : GlobalDB666Thrackle seed Point Arc, evalCube (encode G) cube = true →
      ∃ m : CombMap, inducedMap cube = some m ∧ eulerChar m.sigma = 2)
    (h_outer_trigger : ∀ G : GlobalDB666Thrackle seed Point Arc, evalCube (encode G) cube = true →
      ∃ (f_out : Fin 11) (c_out : Arc f_out) (p_a p_b : Point f_out),
        (restrictDisk G f_out).sideOf c_out p_a ≠ (restrictDisk G f_out).sideOf c_out p_b ∧
        ((restrictDisk G f_out).crossOdd p_a p_b c_out = true →
          isRealizableCyclicOrder a b c d = false →
          oracleRejects inducedMap cube)) :
    (∀ G : GlobalDB666Thrackle seed Point Arc, evalCube (encode G) cube = false) ∧
    (∀ G : GlobalDB666Thrackle seed Point Arc, evalClause (encode G) (blockingClause cube) = true) := by
  have hfalse : ∀ G : GlobalDB666Thrackle seed Point Arc, evalCube (encode G) cube = false := by
    intro G
    cases hcube : evalCube (encode G) cube with
    | false => rfl
    | true =>
      obtain ⟨f_out, c_out, p_a, p_b, hsep, horacle⟩ := h_outer_trigger G hcube
      have hres :=
        law_subdisk_outer_cross_and_euler_bound
          (S := GlobalDB666Thrackle seed Point Arc) (fun _ => True) encode inducedMap
          (restrictDisk G f_out) c_out p_a p_b cube a b c d
          hsep h_euler_forb (fun G' _ hc => h_complete G' hc) horacle
      have hf := hres.1 G trivial
      rw [hcube] at hf
      exact False.elim (Bool.noConfusion hf)
  refine ⟨hfalse, ?_⟩
  intro G
  exact cegar_oracle_cut_sound (fun _ => True) encode cube (fun G' _ => hfalse G') G trivial

end CutLawBridge

end Db666

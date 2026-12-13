import Db666Verify.TheoremQuad4Hub
import Db666Verify.Theorem6SubdiskOrderDip
import Db666Verify.SatGraphBridge

/-!
# Theorem7PairDual6: Formal Verification of Theorem 7 (`L_PairDual6_FaceChord`)

Formally verifies Theorem 7 (`L_PairDual6_FaceChord`) in pure Lean 4 core (`0 sorry`,
`0` custom axioms, `0 native_decide`, `0` warnings), reusing `DiskModel` /
`same_side_of_zero_cross` (`JordanBarriers.lean`), `chordsCross` / `cwStrictBetween`
(`DiskTopology.lean`), `BRIDGE_DUAL` / `armBit` / `unsetBits4` / `enumBridgeWalks`
(`TheoremQuad4Hub.lean`), `Seg` / `DipChordCrossings` / `dip_chord_zero_total_forces_all_zero`
(`Theorem6SubdiskOrderDip.lean`), `blockingClause` / `cegar_oracle_cut_sound`
(`CegarCutSoundness.lean`), and `Db666SatEncoding` / `db666_encoded_lrat_refutation_with_cuts`
(`SatGraphBridge.lean`):

1. **Lemma 7.1 (`L_DipPin`)**:
   Orientation pinning `b_first(γ) = b_{1-k}` of a dip arm `γ` across a 2-arm separator
   `B = (b_0, b_1)` whenever a sibling arm `x` (`cr(x, γ) = 0`) crosses uniquely `b_k`,
   plus the immediate conflict corollary (`L_DipPin_two_siblings_conflict`) when two
   sibling arms cross `b_0` and `b_1` uniquely.
2. **Corollary 7.2 (`DUAL_3CR : Fin 6`)**:
   Explicit 6-face dual graph (`4` boundary faces `0..3` + `2` interior triangles `4, 5`)
   for a 2-arm hub pair with exactly 3 transverse crossings
   (`cr(a0,b0) = cr(a0,b1) = cr(a1,b0) = 1`, `cr(a1,b1) = 0`), dual-edge symmetry
   (`dual_3cr_symm`), Euler/degree structure audit (`dual_3cr_structure_verified`), and
   sound-and-complete simple-walk enumeration `enumDual6Walks`
   (`enumDual6Walks_complete`, `enumDual6Walks_sound`).
3. **Face-Chord First-Exit Propagation (`Fin 5` and `Fin 6`)**:
   Monotonicity of clockwise first-exit ranks on boundary faces: if an arm `x₁` from
   `p₁` has a unique admissible first-exit rank `r*`, then every disjoint/sibling arm
   `x₂` from `p₂ <_{CW} p₁` satisfies `rank(first_exit(x₂)) ≥ r*` (and symmetrically
   `≤ r*` if `p₂ >_{CW} p₁`), with decidable filtered walk enumerators and face-sharing
   checkers for both `BRIDGE_DUAL` (`Fin 5`) and `DUAL_3CR` (`Fin 6`).
4. **Main Soundness & CEGAR / SAT Bridge (`law_pair_dual6_face_chord_sound`,
   `theorem7_blocking_clause_sound`, `theorem7_sat_encoding_lrat_refutation`)**:
   Unified refutation theorem, direct `blockingClause` soundness via `cegar_oracle_cut_sound`,
   `Db666SatEncoding` LRAT integration, and kernel-verified concrete obstruction witnesses
   (including Motif #1 of `(3, 0, False)`).
-/

namespace Db666

/-! ## 1. Lemma 7.1 (`L_DipPin`): Orientation Pinning of a Dip Arm -/

section Lemma71DipPin

/--
Arithmetic cyclic-order witness for `L_DipPin`: on a boundary circle of circumference `L`,
if `pGamma < r < q1 < q2 < L` (corresponding to `p_γ ∈ S¹_start`, `r ∈ b_k` closer to `S¹`
than `q_1 ∈ b_k`, and `q_2 ∈ b_{1-k}` past the separator apex `v_B`), then the chord
`(p_γ, q_1)` (sub-arc `γ_1`) alternates with `(r, q_2)`, i.e., `r` and `q_2` lie on
strictly opposite sides of `γ_1` (`chordsCross L pGamma q1 r q2 = true`).
-/
theorem dipPin_cyclic_separation
    (L pGamma r q1 q2 : Nat)
    (hp : pGamma < r)
    (hr : r < q1)
    (hq : q1 < q2)
    (hL : q2 < L) :
    chordsCross L pGamma q1 r q2 = true := by
  have hd_pr : cwDist L pGamma r = r - pGamma := by
    unfold cwDist
    have hEq : r + L - pGamma = (r - pGamma) + L := by omega
    rw [hEq, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  have hd_pq1 : cwDist L pGamma q1 = q1 - pGamma := by
    unfold cwDist
    have hEq : q1 + L - pGamma = (q1 - pGamma) + L := by omega
    rw [hEq, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  have hd_pq2 : cwDist L pGamma q2 = q2 - pGamma := by
    unfold cwDist
    have hEq : q2 + L - pGamma = (q2 - pGamma) + L := by omega
    rw [hEq, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  have hb_r : cwStrictBetween L pGamma r q1 = true := by
    unfold cwStrictBetween
    rw [hd_pr, hd_pq1]
    have h1 : 0 < r - pGamma := by omega
    have h2 : r - pGamma < q1 - pGamma := by omega
    simp [h1, h2]
  have hb_q2 : cwStrictBetween L pGamma q2 q1 = false := by
    unfold cwStrictBetween
    rw [hd_pq2, hd_pq1]
    have hnot : ¬ (q2 - pGamma < q1 - pGamma) := by omega
    simp [hnot]
  unfold chordsCross
  rw [hb_r, hb_q2]
  rfl

/--
**Lemma 7.1 (`L_DipPin`):**
Let `γ` be a dip arm of a vertex `V` across a 2-arm separator `B = (b_0, b_1)`
(decomposed into `(γ_1, γ_2, γ_3)` via `dc : DipChordCrossings`), and let `x` be a
sibling arm of `V` (`dc.crTotal = 0`, since sibling arms cannot cross) that crosses
uniquely segment `bk` of `B` at point `r ∈ bk`.

If `dc.bFirst = bk`, then:
1. In the dip sub-disk `D_dip`, `γ_2` connects `q_1 ∈ bk` to `q_2 ∈ bk.other` without
   crossing `x_dip` (`cr2 = 0`), forcing `q_1` and `q_2` onto the same side of `x_dip`
   (the apex side of `r` along `bk`).
2. Consequently, in the starting sub-disk `D_start`, `γ_1` (connecting `p_γ ∈ S¹_start`
   to `q_1 ∈ bk`) separates `r ∈ bk` from `q_2 ∈ bk.other`.
3. Yet both `x_start` (from `r` to `V`, `cr1 = 0`) and `γ_3` (from `q_2` to `V`, simple
   arm avoiding self-crossing `γ_1`) reach `V` without crossing `γ_1`, contradicting
   Jordan separation in `D_start`.

Hence `dc.bFirst` is **uniquely pinned** to `bk.other` (and `dc.bSecond = bk`).
-/
theorem L_DipPin {Point Arc : Type}
    (D_dip D_start : DiskModel Point Arc)
    (dc : DipChordCrossings) (bk : Seg)
    (x_dip gamma1 : Arc) (q1 q2 r v : Point)
    (h_sibling_disj : dc.crTotal = 0)
    (h_dip_par : dc.cr2 = 0 → D_dip.crossOdd q1 q2 x_dip = false)
    (h_sep_if_same_first :
      dc.bFirst = bk →
      D_dip.sideOf x_dip q1 = D_dip.sideOf x_dip q2 →
      D_start.sideOf gamma1 r ≠ D_start.sideOf gamma1 q2)
    (h_x_start_no_cross : dc.cr1 = 0 → D_start.crossOdd r v gamma1 = false)
    (h_gamma3_simple : D_start.crossOdd q2 v gamma1 = false) :
    dc.bFirst = bk.other ∧ dc.bSecond = bk := by
  have ⟨hcr1, hcr2, _hcr3⟩ := dip_chord_zero_total_forces_all_zero dc h_sibling_disj
  apply law_dip_chord_opposite_sides_fixes_bfirst dc bk
  intro h_eq
  have h_dip_same : D_dip.sideOf x_dip q1 = D_dip.sideOf x_dip q2 :=
    same_side_of_zero_cross D_dip (h_dip_par hcr2)
  have h_sep : D_start.sideOf gamma1 r ≠ D_start.sideOf gamma1 q2 :=
    h_sep_if_same_first h_eq h_dip_same
  have h_r_v : D_start.sideOf gamma1 r = D_start.sideOf gamma1 v :=
    same_side_of_zero_cross D_start (h_x_start_no_cross hcr1)
  have h_q2_v : D_start.sideOf gamma1 q2 = D_start.sideOf gamma1 v :=
    same_side_of_zero_cross D_start h_gamma3_simple
  exact h_sep (h_r_v.trans h_q2_v.symm)

/--
**Corollary (`L_DipPin_two_siblings_conflict`):**
If a dip arm `γ` (with orientation `bFirst : Seg`) is simultaneously pinned by a
sibling arm crossing uniquely `b_0` (`bFirst = .b1`) AND a sibling arm crossing
uniquely `b_1` (`bFirst = .b0`), then no planar realization can exist (`False`).
-/
theorem L_DipPin_two_siblings_conflict
    (bFirst : Seg)
    (h_pin_from_b0 : bFirst = Seg.b0.other)
    (h_pin_from_b1 : bFirst = Seg.b1.other) :
    False := by
  rw [h_pin_from_b0] at h_pin_from_b1
  exact Seg.noConfusion h_pin_from_b1

end Lemma71DipPin

/-! ## 2. Corollary 7.2 (`DUAL_3CR : Fin 6`): 6-Face Dual Graph & Walk Enumeration -/

section Corollary72Dual3Cr

/--
Explicit 6-face dual graph `DUAL_3CR : Fin 6 → List (Fin 6 × Fin 4)` for a 2-arm hub
pair `V_a = (a_0, a_1)` and `V_b = (b_0, b_1)` in `D²` with exactly 3 transverse
crossings:
`cr(a_0, b_0) = 1`, `cr(a_0, b_1) = 1`, `cr(a_1, b_0) = 1`, `cr(a_1, b_1) = 0`.

- Arms `0, 1, 2, 3 : Fin 4` correspond to `a_0, a_1, b_0, b_1`.
- By Lemma 7.1 (`L_DipPin`), the dip arm `a_0` crosses `b_1` first (`x_{01}`) and `b_0`
  second (`x_{00}`), with `x_{00}` closer to `V_b` than `x_{10} = a_1 ∩ b_0`.
- Boundary endpoints on `S¹` in CW order: `B_0, A_0, B_1, A_1`.
- Boundary faces `0, 1, 2, 3 : Fin 6` are incident to CW boundary arcs
  `(B_0, A_0)`, `(A_0, B_1)`, `(B_1, A_1)`, `(A_1, B_0)` respectively, and their
  neighbor lists are ordered in **exact CW exit-rank order** along `∂F \ S¹`:
  - Face `0` (deg 6): `(1, a0), (5, b1), (5, b0), (4, a0), (4, a1), (3, b0)`
  - Face `1` (deg 2): `(2, b1), (0, a0)`
  - Face `2` (deg 4): `(3, a1), (4, b0), (5, a0), (1, b1)`
  - Face `3` (deg 2): `(0, b0), (2, a1)`
- Interior triangular faces `4, 5 : Fin 6`:
  - Face `4` (top triangle `V_a - x_{00} - x_{10}`, deg 3): `(0, a0), (0, a1), (2, b0)`
  - Face `5` (bottom triangle `V_b - x_{01} - x_{00}`, deg 3): `(0, b1), (0, b0), (2, a0)`
- Total: `10` undirected dual edges (`3` on `a_0`, `2` on `a_1`, `3` on `b_0`, `2` on `b_1`),
  matching Euler's formula `V - E + F = 9 - 14 + 7 = 2` on `S²`.
-/
def DUAL_3CR : Fin 6 → List (Fin 6 × Fin 4)
  | ⟨0, _⟩ => [(⟨1, by omega⟩, ⟨0, by omega⟩),
               (⟨5, by omega⟩, ⟨3, by omega⟩),
               (⟨5, by omega⟩, ⟨2, by omega⟩),
               (⟨4, by omega⟩, ⟨0, by omega⟩),
               (⟨4, by omega⟩, ⟨1, by omega⟩),
               (⟨3, by omega⟩, ⟨2, by omega⟩)]
  | ⟨1, _⟩ => [(⟨2, by omega⟩, ⟨3, by omega⟩),
               (⟨0, by omega⟩, ⟨0, by omega⟩)]
  | ⟨2, _⟩ => [(⟨3, by omega⟩, ⟨1, by omega⟩),
               (⟨4, by omega⟩, ⟨2, by omega⟩),
               (⟨5, by omega⟩, ⟨0, by omega⟩),
               (⟨1, by omega⟩, ⟨3, by omega⟩)]
  | ⟨3, _⟩ => [(⟨0, by omega⟩, ⟨2, by omega⟩),
               (⟨2, by omega⟩, ⟨1, by omega⟩)]
  | ⟨4, _⟩ => [(⟨0, by omega⟩, ⟨0, by omega⟩),
               (⟨0, by omega⟩, ⟨1, by omega⟩),
               (⟨2, by omega⟩, ⟨2, by omega⟩)]
  | ⟨5, _⟩ => [(⟨0, by omega⟩, ⟨3, by omega⟩),
               (⟨0, by omega⟩, ⟨2, by omega⟩),
               (⟨2, by omega⟩, ⟨0, by omega⟩)]

/-- `DUAL_3CR` is symmetric: `(f2, arm)` is a dual neighbor of `f1` iff `(f1, arm)` is a dual neighbor of `f2`. -/
theorem dual_3cr_symm (f1 f2 : Fin 6) (arm : Fin 4) :
    (f2, arm) ∈ DUAL_3CR f1 ↔ (f1, arm) ∈ DUAL_3CR f2 := by
  revert f1 f2 arm
  decide

/--
Kernel-verified Euler and arm-subdivision structure of `DUAL_3CR`:
- 20 directed dual edges (= 10 undirected dual edges);
- Interior faces `4` and `5` are triangles (degree 3);
- Directed edge counts per arm are `(6, 4, 6, 4)` (i.e., `3, 2, 3, 2` undirected segments
  for `a_0, a_1, b_0, b_1`, matching `2, 1, 2, 1` crossings respectively).
-/
theorem dual_3cr_structure_verified :
    let allEdges := (List.finRange 6).flatMap DUAL_3CR
    allEdges.length = 20 ∧
    (DUAL_3CR ⟨4, by omega⟩).length = 3 ∧
    (DUAL_3CR ⟨5, by omega⟩).length = 3 ∧
    (allEdges.filter fun p => p.2 == ⟨0, by omega⟩).length = 6 ∧
    (allEdges.filter fun p => p.2 == ⟨1, by omega⟩).length = 4 ∧
    (allEdges.filter fun p => p.2 == ⟨2, by omega⟩).length = 6 ∧
    (allEdges.filter fun p => p.2 == ⟨3, by omega⟩).length = 4 := by
  decide

/-- Decidable edge membership in `DUAL_3CR`. -/
def isDual6Edge (cur nxt : Fin 6) (arm : Fin 4) : Bool :=
  (DUAL_3CR cur).any fun p => (p.1 == nxt) && (p.2 == arm)

theorem isDual6Edge_eq_true_iff (cur nxt : Fin 6) (arm : Fin 4) :
    isDual6Edge cur nxt arm = true ↔ (nxt, arm) ∈ DUAL_3CR cur := by
  unfold isDual6Edge
  rw [List.any_eq_true]
  constructor
  · rintro ⟨⟨f, a⟩, hmem, hcond⟩
    simp only [Bool.and_eq_true, beq_iff_eq] at hcond
    rcases hcond with ⟨rfl, rfl⟩
    exact hmem
  · intro hmem
    exact ⟨(nxt, arm), hmem, by simp⟩

/--
Valid simple dual walk predicate in `DUAL_3CR` from face `cur`, accumulated arm bitmask
`used`, targeting exact crossing mask `reqMask`, with `cr ≤ 1` per arm (each arm bit
crossed at most once).
-/
def isValidDual6WalkFrom (cur : Fin 6) (used reqMask : Nat) :
    List (Fin 6 × Fin 4) → Bool
  | [] => used == reqMask
  | (nxt, arm) :: rest =>
    let bit := armBit arm
    isDual6Edge cur nxt arm &&
    ((used &&& bit) == 0) &&
    isValidDual6WalkFrom nxt (used ||| bit) reqMask rest

/-- A valid simple dual walk in `DUAL_3CR` starting at `start : Fin 6` with exact mask `reqMask`. -/
def isValidDual6Walk (start : Fin 6) (reqMask : Nat)
    (steps : List (Fin 6 × Fin 4)) : Bool :=
  isValidDual6WalkFrom start 0 reqMask steps

/-- Sequence of faces visited by a `DUAL_3CR` walk starting at `start`. -/
def walk6Faces (start : Fin 6) (steps : List (Fin 6 × Fin 4)) : List (Fin 6) :=
  start :: steps.map Prod.fst

/-- Decidable check whether two `DUAL_3CR` walks share at least one common face `f ∈ Fin 6`. -/
def walks6ShareFace (s1 : Fin 6) (w1 : List (Fin 6 × Fin 4))
    (s2 : Fin 6) (w2 : List (Fin 6 × Fin 4)) : Bool :=
  (walk6Faces s1 w1).any fun f1 => (walk6Faces s2 w2).any fun f2 => f1 == f2

theorem walks6ShareFace_eq_true_iff (s1 : Fin 6) (w1 : List (Fin 6 × Fin 4))
    (s2 : Fin 6) (w2 : List (Fin 6 × Fin 4)) :
    walks6ShareFace s1 w1 s2 w2 = true ↔
      ∃ f : Fin 6, f ∈ walk6Faces s1 w1 ∧ f ∈ walk6Faces s2 w2 := by
  unfold walks6ShareFace
  rw [List.any_eq_true]
  constructor
  · rintro ⟨f1, hf1, h2⟩
    rw [List.any_eq_true] at h2
    rcases h2 with ⟨f2, hf2, heq⟩
    simp only [beq_iff_eq] at heq
    subst heq
    exact ⟨f1, hf1, hf2⟩
  · rintro ⟨f, hf1, hf2⟩
    refine ⟨f, hf1, ?_⟩
    rw [List.any_eq_true]
    exact ⟨f, hf2, by simp⟩

/-- Bounded-fuel DFS enumerator of all valid simple dual walks in `DUAL_3CR`. -/
def enumDual6WalksAux : Nat → Fin 6 → Nat → Nat → List (List (Fin 6 × Fin 4))
  | 0, _cur, used, req => if used == req then [[]] else []
  | fuel + 1, cur, used, req =>
    let here := if used == req then [[]] else []
    let step := (DUAL_3CR cur).flatMap fun p =>
      let bit := armBit p.2
      if (used &&& bit) == 0 then
        (enumDual6WalksAux fuel p.1 (used ||| bit) req).map (fun rest => p :: rest)
      else
        []
    here ++ step

/-- Exact enumerator of all valid simple dual walks in `DUAL_3CR` from `start` with mask `reqMask`. -/
def enumDual6Walks (start : Fin 6) (reqMask : Nat) : List (List (Fin 6 × Fin 4)) :=
  enumDual6WalksAux 4 start 0 reqMask

/-- Completeness of `enumDual6WalksAux`: every valid walk is enumerated whenever `unsetBits4 used ≤ fuel`. -/
theorem enumDual6WalksAux_complete :
    ∀ (steps : List (Fin 6 × Fin 4)) (fuel : Nat) (cur : Fin 6) (used req : Nat),
      unsetBits4 used ≤ fuel →
      isValidDual6WalkFrom cur used req steps = true →
      steps ∈ enumDual6WalksAux fuel cur used req
  | [], 0, cur, used, req, _hfuel, hval => by
    simp only [isValidDual6WalkFrom] at hval
    simp [enumDual6WalksAux, hval]
  | [], fuel + 1, cur, used, req, _hfuel, hval => by
    simp only [isValidDual6WalkFrom] at hval
    simp [enumDual6WalksAux, hval]
  | (nxt, arm) :: rest, 0, cur, used, req, hfuel, hval => by
    simp only [isValidDual6WalkFrom, Bool.and_eq_true] at hval
    have hdec := unsetBits4_or_armBit used arm hval.1.2
    omega
  | (nxt, arm) :: rest, fuel + 1, cur, used, req, hfuel, hval => by
    simp only [isValidDual6WalkFrom, Bool.and_eq_true] at hval
    rcases hval with ⟨⟨hedge, hfree⟩, hrest⟩
    have hmem_dual : (nxt, arm) ∈ DUAL_3CR cur :=
      (isDual6Edge_eq_true_iff cur nxt arm).mp hedge
    have hdec := unsetBits4_or_armBit used arm hfree
    have hfuel' : unsetBits4 (used ||| armBit arm) ≤ fuel := by omega
    have hih : rest ∈ enumDual6WalksAux fuel nxt (used ||| armBit arm) req :=
      enumDual6WalksAux_complete rest fuel nxt (used ||| armBit arm) req hfuel' hrest
    unfold enumDual6WalksAux
    apply List.mem_append_right
    rw [List.mem_flatMap]
    refine ⟨(nxt, arm), hmem_dual, ?_⟩
    simp only [hfree, ↓reduceIte, List.mem_map]
    exact ⟨rest, hih, rfl⟩

/-- **Exact Completeness of `enumDual6Walks`**: every valid `DUAL_3CR` walk is enumerated. -/
theorem enumDual6Walks_complete (start : Fin 6) (reqMask : Nat)
    (steps : List (Fin 6 × Fin 4))
    (hval : isValidDual6Walk start reqMask steps = true) :
    steps ∈ enumDual6Walks start reqMask :=
  enumDual6WalksAux_complete steps 4 start 0 reqMask (by decide) hval

/-- Soundness of `enumDual6WalksAux`: every enumerated walk is valid. -/
theorem enumDual6WalksAux_sound :
    ∀ (fuel : Nat) (cur : Fin 6) (used req : Nat) (steps : List (Fin 6 × Fin 4)),
      steps ∈ enumDual6WalksAux fuel cur used req →
      isValidDual6WalkFrom cur used req steps = true
  | 0, cur, used, req, steps, hmem => by
    unfold enumDual6WalksAux at hmem
    cases h : (used == req) with
    | false => simp [h] at hmem
    | true =>
      simp only [h, ↓reduceIte, List.mem_singleton] at hmem
      subst hmem
      simp [isValidDual6WalkFrom, h]
  | fuel + 1, cur, used, req, steps, hmem => by
    unfold enumDual6WalksAux at hmem
    rcases List.mem_append.mp hmem with hhere | hstep
    · cases h : (used == req) with
      | false => simp [h] at hhere
      | true =>
        simp only [h, ↓reduceIte, List.mem_singleton] at hhere
        subst hhere
        simp [isValidDual6WalkFrom, h]
    · rw [List.mem_flatMap] at hstep
      rcases hstep with ⟨⟨nxt, arm⟩, hdual, hbranch⟩
      cases hfree : ((used &&& armBit arm) == 0) with
      | false => simp [hfree] at hbranch
      | true =>
        simp only [hfree, ↓reduceIte, List.mem_map] at hbranch
        rcases hbranch with ⟨rest, hrest_mem, rfl⟩
        have hedge : isDual6Edge cur nxt arm = true :=
          (isDual6Edge_eq_true_iff cur nxt arm).mpr hdual
        have hrest_val : isValidDual6WalkFrom nxt (used ||| armBit arm) req rest = true :=
          enumDual6WalksAux_sound fuel nxt (used ||| armBit arm) req rest hrest_mem
        simp [isValidDual6WalkFrom, hedge, hfree, hrest_val]

/-- **Exact Soundness of `enumDual6Walks`**: every enumerated `DUAL_3CR` walk is valid. -/
theorem enumDual6Walks_sound (start : Fin 6) (reqMask : Nat)
    (steps : List (Fin 6 × Fin 4))
    (hmem : steps ∈ enumDual6Walks start reqMask) :
    isValidDual6Walk start reqMask steps = true :=
  enumDual6WalksAux_sound 4 start 0 reqMask steps hmem

/-- Decidable check whether two `DUAL_3CR` walks with `(s1, m1)` and `(s2, m2)` can share a face. -/
def dual6HasCompatiblePair (s1 : Fin 6) (m1 : Nat) (s2 : Fin 6) (m2 : Nat) : Bool :=
  (enumDual6Walks s1 m1).any fun w1 =>
    (enumDual6Walks s2 m2).any fun w2 =>
      walks6ShareFace s1 w1 s2 w2

theorem dual6HasCompatiblePair_complete
    (s1 : Fin 6) (m1 : Nat) (w1 : List (Fin 6 × Fin 4))
    (s2 : Fin 6) (m2 : Nat) (w2 : List (Fin 6 × Fin 4))
    (hval1 : isValidDual6Walk s1 m1 w1 = true)
    (hval2 : isValidDual6Walk s2 m2 w2 = true)
    (hshare : ∃ f : Fin 6, f ∈ walk6Faces s1 w1 ∧ f ∈ walk6Faces s2 w2) :
    dual6HasCompatiblePair s1 m1 s2 m2 = true := by
  unfold dual6HasCompatiblePair
  rw [List.any_eq_true]
  refine ⟨w1, enumDual6Walks_complete s1 m1 w1 hval1, ?_⟩
  rw [List.any_eq_true]
  refine ⟨w2, enumDual6Walks_complete s2 m2 w2 hval2, ?_⟩
  exact (walks6ShareFace_eq_true_iff s1 w1 s2 w2).mpr hshare

end Corollary72Dual3Cr

/-! ## 3. Face-Chord First-Exit Propagation (`Fin 5` and `Fin 6`) -/

section FaceChordFirstExit

/--
**Geometric Face-Chord Alternation Theorem:**
On the cyclic boundary `∂F` of a boundary face `F` (circumference `L`), let boundary
points along `S¹ ∩ ∂F` occupy `[0, M)` in CW order and interior exit edges along
`∂F \ S¹` occupy `[M, L)` in CW exit-rank order (`exitPos r = M + r`).

If `p2 < p1 < M` and `r2 < r1` (with `M + r1 < L`), then the chords `(p2, M + r2)` and
`(p1, M + r1)` alternate on `∂F` (`chordsCross L p2 (M + r2) p1 (M + r1) = true`),
forcing an interior crossing inside `F`.
-/
theorem faceChord_strict_inversion_crosses
    (L M p1 p2 r1 r2 : Nat)
    (hp : p2 < p1)
    (hpM : p1 < M)
    (hr : r2 < r1)
    (hL : M + r1 < L) :
    chordsCross L p2 (M + r2) p1 (M + r1) = true :=
  dipPin_cyclic_separation L p2 p1 (M + r2) (M + r1) hp (by omega) (by omega) hL

/--
**Face-Chord Monotonicity (`p2 <_{CW} p1 → r2 ≥ r1`):**
For two arms `x1` (from `p1`) and `x2` (from `p2 < p1`) that are disjoint inside
boundary face `F` (`crFace = 0`), where boundary chord alternation forces at least one
crossing in `F`, the first-exit rank of `x2` MUST satisfy `r1 ≤ r2`.
-/
theorem faceChord_disjoint_rank_ge_of_lt
    (L M p1 p2 r1 r2 crFace : Nat)
    (hp : p2 < p1)
    (hpM : p1 < M)
    (hL1 : M + r1 < L)
    (h_disj : crFace = 0)
    (h_alt_cross : chordsCross L p2 (M + r2) p1 (M + r1) = true → 1 ≤ crFace) :
    r1 ≤ r2 := by
  by_cases hlt : r2 < r1
  · have hcross := faceChord_strict_inversion_crosses L M p1 p2 r1 r2 hp hpM hlt hL1
    have hge := h_alt_cross hcross
    omega
  · omega

/--
**Symmetric Face-Chord Monotonicity (`p2 >_{CW} p1 → r2 ≤ r1`):**
For two arms `x1` (from `p1`) and `x2` (from `p2 > p1`) that are disjoint inside
boundary face `F` (`crFace = 0`), the first-exit rank of `x2` MUST satisfy `r2 ≤ r1`.
-/
theorem faceChord_disjoint_rank_le_of_gt
    (L M p1 p2 r1 r2 crFace : Nat)
    (hp : p1 < p2)
    (hpM : p2 < M)
    (hL2 : M + r2 < L)
    (h_disj : crFace = 0)
    (h_alt_cross : chordsCross L p1 (M + r1) p2 (M + r2) = true → 1 ≤ crFace) :
    r2 ≤ r1 :=
  faceChord_disjoint_rank_ge_of_lt L M p2 p1 r2 r1 crFace hp hpM hL2 h_disj h_alt_cross

/-- Generic index lookup returning `some r` for the first position of `target` in `xs`. -/
def findRankAux {α : Type} [BEq α] (target : α) : Nat → List α → Option Nat
  | _, [] => none
  | idx, x :: rest => if x == target then some idx else findRankAux target (idx + 1) rest

/-- Generic rank extraction of the first exit step of a non-empty walk relative to an ordered exit list. -/
def walkFirstExitRank {α : Type} [BEq α] (exitOrder : List α) : List α → Option Nat
  | [] => none
  | step :: _ => findRankAux step 0 exitOrder

/--
Extracts the unique admissible first-exit rank `r*` from a list of candidate walks:
returns `some r*` iff the list is non-empty and EVERY walk in the list has first-exit
rank equal to `some r*`.
-/
def uniqueFirstExitRankOfWalks {α : Type} [BEq α] (exitOrder : List α)
    (walks : List (List α)) : Option Nat :=
  match walks with
  | [] => none
  | w0 :: rest =>
    match walkFirstExitRank exitOrder w0 with
    | none => none
    | some rStar =>
      if rest.all (fun w => walkFirstExitRank exitOrder w == some rStar) then
        some rStar
      else
        none

theorem uniqueFirstExitRankOfWalks_spec {α : Type} [BEq α]
    (exitOrder : List α) (walks : List (List α)) (rStar : Nat)
    (huniq : uniqueFirstExitRankOfWalks exitOrder walks = some rStar) :
    ∀ w ∈ walks, walkFirstExitRank exitOrder w = some rStar := by
  cases walks with
  | nil => simp [uniqueFirstExitRankOfWalks] at huniq
  | cons w0 rest =>
    unfold uniqueFirstExitRankOfWalks at huniq
    cases hw0 : walkFirstExitRank exitOrder w0 with
    | none => simp [hw0] at huniq
    | some r0 =>
      simp only [hw0] at huniq
      cases hall : rest.all (fun w => walkFirstExitRank exitOrder w == some r0) with
      | false => simp [hall] at huniq
      | true =>
        simp only [hall, ↓reduceIte, Option.some.injEq] at huniq
        subst huniq
        intro w hw
        rcases List.mem_cons.mp hw with rfl | hmem
        · exact hw0
        · rw [List.all_eq_true] at hall
          exact eq_of_beq (hall w hmem)

/-! ### 3a. Clockwise Exit Ranks & Propagation for `BRIDGE_DUAL` (`Fin 5`) -/

/--
Clockwise exit-edge order along `∂F \ S¹` for each boundary face `0..3` of `BRIDGE_DUAL`
(`Fin 5`, from `TheoremQuad4Hub.lean`). Interior face `4` has no `S¹` boundary arc.
-/
def bridge5ExitOrder : Fin 5 → List (Fin 5 × Fin 4)
  | ⟨0, _⟩ => [(⟨1, by omega⟩, ⟨0, by omega⟩),
               (⟨4, by omega⟩, ⟨2, by omega⟩),
               (⟨4, by omega⟩, ⟨3, by omega⟩),
               (⟨3, by omega⟩, ⟨1, by omega⟩)]
  | ⟨1, _⟩ => [(⟨2, by omega⟩, ⟨2, by omega⟩),
               (⟨0, by omega⟩, ⟨0, by omega⟩)]
  | ⟨2, _⟩ => [(⟨3, by omega⟩, ⟨3, by omega⟩),
               (⟨4, by omega⟩, ⟨1, by omega⟩),
               (⟨4, by omega⟩, ⟨0, by omega⟩),
               (⟨1, by omega⟩, ⟨2, by omega⟩)]
  | ⟨3, _⟩ => [(⟨0, by omega⟩, ⟨1, by omega⟩),
               (⟨2, by omega⟩, ⟨3, by omega⟩)]
  | ⟨4, _⟩ => []

/-- First-exit CW rank of a `BRIDGE_DUAL` walk starting at boundary face `f`. -/
def bridge5FirstExitRank (f : Fin 5) (w : List (Fin 5 × Fin 4)) : Option Nat :=
  walkFirstExitRank (bridge5ExitOrder f) w

/-- Unique admissible first-exit rank for `(f, reqMask)` in `BRIDGE_DUAL` (`Fin 5`). -/
def uniqueFirstExitRank5 (f : Fin 5) (reqMask : Nat) : Option Nat :=
  uniqueFirstExitRankOfWalks (bridge5ExitOrder f) (enumBridgeWalks f reqMask)

/--
**Face-Chord First-Exit Propagation on `BRIDGE_DUAL` (`Fin 5`, `p2 <_{CW} p1`):**
If `x1` from `(f, p1, m1)` has unique admissible first-exit rank `r*`, then for any valid
walk `w1` of `x1` and any valid walk `w2` of a disjoint/sibling arm `x2` from `(f, p2, m2)`
with `p2 < p1`, `w2`'s first-exit rank `r2` satisfies `r* ≤ r2`.
-/
theorem faceChord5_unique_first_exit_forces_rank_ge
    (f : Fin 5) (m1 : Nat) (rStar : Nat)
    (w1 : List (Fin 5 × Fin 4))
    (huniq : uniqueFirstExitRank5 f m1 = some rStar)
    (hval1 : isValidBridgeWalk f m1 w1 = true)
    (L M p1 p2 r2 crFace : Nat)
    (hp : p2 < p1) (hpM : p1 < M) (hL : M + rStar < L)
    (h_disj : crFace = 0)
    (h_alt_cross : chordsCross L p2 (M + r2) p1 (M + rStar) = true → 1 ≤ crFace) :
    bridge5FirstExitRank f w1 = some rStar ∧ rStar ≤ r2 := by
  have hw1_mem : w1 ∈ enumBridgeWalks f m1 := enumBridgeWalks_complete f m1 w1 hval1
  have hr1 : bridge5FirstExitRank f w1 = some rStar :=
    uniqueFirstExitRankOfWalks_spec (bridge5ExitOrder f) (enumBridgeWalks f m1) rStar huniq w1 hw1_mem
  exact ⟨hr1, faceChord_disjoint_rank_ge_of_lt L M p1 p2 rStar r2 crFace hp hpM hL h_disj h_alt_cross⟩

/--
**Symmetric Face-Chord First-Exit Propagation on `BRIDGE_DUAL` (`Fin 5`, `p2 >_{CW} p1`):**
If `x1` from `(f, p1, m1)` has unique admissible first-exit rank `r*`, then for any valid
walk `w1` of `x1` and any disjoint/sibling arm `x2` from `p2 > p1`, `x2`'s first-exit rank
`r2` satisfies `r2 ≤ r*`.
-/
theorem faceChord5_unique_first_exit_forces_rank_le
    (f : Fin 5) (m1 : Nat) (rStar : Nat)
    (w1 : List (Fin 5 × Fin 4))
    (huniq : uniqueFirstExitRank5 f m1 = some rStar)
    (hval1 : isValidBridgeWalk f m1 w1 = true)
    (L M p1 p2 r2 crFace : Nat)
    (hp : p1 < p2) (hpM : p2 < M) (hL : M + r2 < L)
    (h_disj : crFace = 0)
    (h_alt_cross : chordsCross L p1 (M + rStar) p2 (M + r2) = true → 1 ≤ crFace) :
    bridge5FirstExitRank f w1 = some rStar ∧ r2 ≤ rStar := by
  have hw1_mem : w1 ∈ enumBridgeWalks f m1 := enumBridgeWalks_complete f m1 w1 hval1
  have hr1 : bridge5FirstExitRank f w1 = some rStar :=
    uniqueFirstExitRankOfWalks_spec (bridge5ExitOrder f) (enumBridgeWalks f m1) rStar huniq w1 hw1_mem
  exact ⟨hr1, faceChord_disjoint_rank_le_of_gt L M p1 p2 rStar r2 crFace hp hpM hL h_disj h_alt_cross⟩

/-- Filter `BRIDGE_DUAL` walks of `(f, m)` to those with first-exit rank `≥ minRank`. -/
def filterBridge5WalksMin (f : Fin 5) (m minRank : Nat) : List (List (Fin 5 × Fin 4)) :=
  (enumBridgeWalks f m).filter fun w =>
    match bridge5FirstExitRank f w with
    | some r => decide (minRank ≤ r)
    | none => false

/-- Filter `BRIDGE_DUAL` walks of `(f, m)` to those with first-exit rank `≤ maxRank`. -/
def filterBridge5WalksMax (f : Fin 5) (m maxRank : Nat) : List (List (Fin 5 × Fin 4)) :=
  (enumBridgeWalks f m).filter fun w =>
    match bridge5FirstExitRank f w with
    | some r => decide (r ≤ maxRank)
    | none => false

/-- Decidable face-sharing checker for `BRIDGE_DUAL` after `minRank` first-exit filtering. -/
def bridge5FaceChordMinHasCompatiblePair
    (f : Fin 5) (m minRank : Nat) (sOther : Fin 5) (mOther : Nat) : Bool :=
  (filterBridge5WalksMin f m minRank).any fun w1 =>
    (enumBridgeWalks sOther mOther).any fun w2 =>
      walksShareFace f w1 sOther w2

/-- Decidable face-sharing checker for `BRIDGE_DUAL` after `maxRank` first-exit filtering. -/
def bridge5FaceChordMaxHasCompatiblePair
    (f : Fin 5) (m maxRank : Nat) (sOther : Fin 5) (mOther : Nat) : Bool :=
  (filterBridge5WalksMax f m maxRank).any fun w1 =>
    (enumBridgeWalks sOther mOther).any fun w2 =>
      walksShareFace f w1 sOther w2

theorem filterBridge5WalksMin_complete
    (f : Fin 5) (m minRank r : Nat) (w : List (Fin 5 × Fin 4))
    (hval : isValidBridgeWalk f m w = true)
    (hrank : bridge5FirstExitRank f w = some r)
    (hge : minRank ≤ r) :
    w ∈ filterBridge5WalksMin f m minRank := by
  unfold filterBridge5WalksMin
  rw [List.mem_filter]
  refine ⟨enumBridgeWalks_complete f m w hval, ?_⟩
  simp [hrank, hge]

theorem filterBridge5WalksMax_complete
    (f : Fin 5) (m maxRank r : Nat) (w : List (Fin 5 × Fin 4))
    (hval : isValidBridgeWalk f m w = true)
    (hrank : bridge5FirstExitRank f w = some r)
    (hle : r ≤ maxRank) :
    w ∈ filterBridge5WalksMax f m maxRank := by
  unfold filterBridge5WalksMax
  rw [List.mem_filter]
  refine ⟨enumBridgeWalks_complete f m w hval, ?_⟩
  simp [hrank, hle]

theorem bridge5FaceChordMinHasCompatiblePair_complete
    (f : Fin 5) (m minRank r : Nat) (w1 : List (Fin 5 × Fin 4))
    (sOther : Fin 5) (mOther : Nat) (w2 : List (Fin 5 × Fin 4))
    (hval1 : isValidBridgeWalk f m w1 = true)
    (hrank1 : bridge5FirstExitRank f w1 = some r)
    (hge : minRank ≤ r)
    (hval2 : isValidBridgeWalk sOther mOther w2 = true)
    (hshare : ∃ fc : Fin 5, fc ∈ walkFaces f w1 ∧ fc ∈ walkFaces sOther w2) :
    bridge5FaceChordMinHasCompatiblePair f m minRank sOther mOther = true := by
  unfold bridge5FaceChordMinHasCompatiblePair
  rw [List.any_eq_true]
  refine ⟨w1, filterBridge5WalksMin_complete f m minRank r w1 hval1 hrank1 hge, ?_⟩
  rw [List.any_eq_true]
  refine ⟨w2, enumBridgeWalks_complete sOther mOther w2 hval2, ?_⟩
  exact (walksShareFace_eq_true_iff f w1 sOther w2).mpr hshare

theorem bridge5FaceChordMaxHasCompatiblePair_complete
    (f : Fin 5) (m maxRank r : Nat) (w1 : List (Fin 5 × Fin 4))
    (sOther : Fin 5) (mOther : Nat) (w2 : List (Fin 5 × Fin 4))
    (hval1 : isValidBridgeWalk f m w1 = true)
    (hrank1 : bridge5FirstExitRank f w1 = some r)
    (hle : r ≤ maxRank)
    (hval2 : isValidBridgeWalk sOther mOther w2 = true)
    (hshare : ∃ fc : Fin 5, fc ∈ walkFaces f w1 ∧ fc ∈ walkFaces sOther w2) :
    bridge5FaceChordMaxHasCompatiblePair f m maxRank sOther mOther = true := by
  unfold bridge5FaceChordMaxHasCompatiblePair
  rw [List.any_eq_true]
  refine ⟨w1, filterBridge5WalksMax_complete f m maxRank r w1 hval1 hrank1 hle, ?_⟩
  rw [List.any_eq_true]
  refine ⟨w2, enumBridgeWalks_complete sOther mOther w2 hval2, ?_⟩
  exact (walksShareFace_eq_true_iff f w1 sOther w2).mpr hshare

/-! ### 3b. Clockwise Exit Ranks & Propagation for `DUAL_3CR` (`Fin 6`) -/

/--
Clockwise exit-edge order along `∂F \ S¹` for each boundary face `0..3` of `DUAL_3CR`
(`Fin 6`). Interior triangles `4, 5` have no `S¹` boundary arc.
-/
def dual6ExitOrder : Fin 6 → List (Fin 6 × Fin 4)
  | ⟨0, h⟩ => DUAL_3CR ⟨0, h⟩
  | ⟨1, h⟩ => DUAL_3CR ⟨1, h⟩
  | ⟨2, h⟩ => DUAL_3CR ⟨2, h⟩
  | ⟨3, h⟩ => DUAL_3CR ⟨3, h⟩
  | ⟨4, _⟩ => []
  | ⟨5, _⟩ => []

/-- First-exit CW rank of a `DUAL_3CR` walk starting at boundary face `f`. -/
def dual6FirstExitRank (f : Fin 6) (w : List (Fin 6 × Fin 4)) : Option Nat :=
  walkFirstExitRank (dual6ExitOrder f) w

/-- Unique admissible first-exit rank for `(f, reqMask)` in `DUAL_3CR` (`Fin 6`). -/
def uniqueFirstExitRank6 (f : Fin 6) (reqMask : Nat) : Option Nat :=
  uniqueFirstExitRankOfWalks (dual6ExitOrder f) (enumDual6Walks f reqMask)

/--
**Face-Chord First-Exit Propagation on `DUAL_3CR` (`Fin 6`, `p2 <_{CW} p1`):**
If `x1` from `(f, p1, m1)` has unique admissible first-exit rank `r*`, then for any valid
walk `w1` of `x1` and any disjoint/sibling arm `x2` from `(f, p2, m2)` with `p2 < p1`,
`x2`'s first-exit rank `r2` satisfies `r* ≤ r2`.
-/
theorem faceChord6_unique_first_exit_forces_rank_ge
    (f : Fin 6) (m1 : Nat) (rStar : Nat)
    (w1 : List (Fin 6 × Fin 4))
    (huniq : uniqueFirstExitRank6 f m1 = some rStar)
    (hval1 : isValidDual6Walk f m1 w1 = true)
    (L M p1 p2 r2 crFace : Nat)
    (hp : p2 < p1) (hpM : p1 < M) (hL : M + rStar < L)
    (h_disj : crFace = 0)
    (h_alt_cross : chordsCross L p2 (M + r2) p1 (M + rStar) = true → 1 ≤ crFace) :
    dual6FirstExitRank f w1 = some rStar ∧ rStar ≤ r2 := by
  have hw1_mem : w1 ∈ enumDual6Walks f m1 := enumDual6Walks_complete f m1 w1 hval1
  have hr1 : dual6FirstExitRank f w1 = some rStar :=
    uniqueFirstExitRankOfWalks_spec (dual6ExitOrder f) (enumDual6Walks f m1) rStar huniq w1 hw1_mem
  exact ⟨hr1, faceChord_disjoint_rank_ge_of_lt L M p1 p2 rStar r2 crFace hp hpM hL h_disj h_alt_cross⟩

/--
**Symmetric Face-Chord First-Exit Propagation on `DUAL_3CR` (`Fin 6`, `p2 >_{CW} p1`):**
If `x1` from `(f, p1, m1)` has unique admissible first-exit rank `r*`, then for any valid
walk `w1` of `x1` and any disjoint/sibling arm `x2` from `p2 > p1`, `x2`'s first-exit rank
`r2` satisfies `r2 ≤ r*`.
-/
theorem faceChord6_unique_first_exit_forces_rank_le
    (f : Fin 6) (m1 : Nat) (rStar : Nat)
    (w1 : List (Fin 6 × Fin 4))
    (huniq : uniqueFirstExitRank6 f m1 = some rStar)
    (hval1 : isValidDual6Walk f m1 w1 = true)
    (L M p1 p2 r2 crFace : Nat)
    (hp : p1 < p2) (hpM : p2 < M) (hL : M + r2 < L)
    (h_disj : crFace = 0)
    (h_alt_cross : chordsCross L p1 (M + rStar) p2 (M + r2) = true → 1 ≤ crFace) :
    dual6FirstExitRank f w1 = some rStar ∧ r2 ≤ rStar := by
  have hw1_mem : w1 ∈ enumDual6Walks f m1 := enumDual6Walks_complete f m1 w1 hval1
  have hr1 : dual6FirstExitRank f w1 = some rStar :=
    uniqueFirstExitRankOfWalks_spec (dual6ExitOrder f) (enumDual6Walks f m1) rStar huniq w1 hw1_mem
  exact ⟨hr1, faceChord_disjoint_rank_le_of_gt L M p1 p2 rStar r2 crFace hp hpM hL h_disj h_alt_cross⟩

/-- Filter `DUAL_3CR` walks of `(f, m)` to those with first-exit rank `≥ minRank`. -/
def filterDual6WalksMin (f : Fin 6) (m minRank : Nat) : List (List (Fin 6 × Fin 4)) :=
  (enumDual6Walks f m).filter fun w =>
    match dual6FirstExitRank f w with
    | some r => decide (minRank ≤ r)
    | none => false

/-- Filter `DUAL_3CR` walks of `(f, m)` to those with first-exit rank `≤ maxRank`. -/
def filterDual6WalksMax (f : Fin 6) (m maxRank : Nat) : List (List (Fin 6 × Fin 4)) :=
  (enumDual6Walks f m).filter fun w =>
    match dual6FirstExitRank f w with
    | some r => decide (r ≤ maxRank)
    | none => false

/-- Decidable face-sharing checker for `DUAL_3CR` after `minRank` first-exit filtering. -/
def dual6FaceChordMinHasCompatiblePair
    (f : Fin 6) (m minRank : Nat) (sOther : Fin 6) (mOther : Nat) : Bool :=
  (filterDual6WalksMin f m minRank).any fun w1 =>
    (enumDual6Walks sOther mOther).any fun w2 =>
      walks6ShareFace f w1 sOther w2

/-- Decidable face-sharing checker for `DUAL_3CR` after `maxRank` first-exit filtering. -/
def dual6FaceChordMaxHasCompatiblePair
    (f : Fin 6) (m maxRank : Nat) (sOther : Fin 6) (mOther : Nat) : Bool :=
  (filterDual6WalksMax f m maxRank).any fun w1 =>
    (enumDual6Walks sOther mOther).any fun w2 =>
      walks6ShareFace f w1 sOther w2

theorem filterDual6WalksMin_complete
    (f : Fin 6) (m minRank r : Nat) (w : List (Fin 6 × Fin 4))
    (hval : isValidDual6Walk f m w = true)
    (hrank : dual6FirstExitRank f w = some r)
    (hge : minRank ≤ r) :
    w ∈ filterDual6WalksMin f m minRank := by
  unfold filterDual6WalksMin
  rw [List.mem_filter]
  refine ⟨enumDual6Walks_complete f m w hval, ?_⟩
  simp [hrank, hge]

theorem filterDual6WalksMax_complete
    (f : Fin 6) (m maxRank r : Nat) (w : List (Fin 6 × Fin 4))
    (hval : isValidDual6Walk f m w = true)
    (hrank : dual6FirstExitRank f w = some r)
    (hle : r ≤ maxRank) :
    w ∈ filterDual6WalksMax f m maxRank := by
  unfold filterDual6WalksMax
  rw [List.mem_filter]
  refine ⟨enumDual6Walks_complete f m w hval, ?_⟩
  simp [hrank, hle]

theorem dual6FaceChordMinHasCompatiblePair_complete
    (f : Fin 6) (m minRank r : Nat) (w1 : List (Fin 6 × Fin 4))
    (sOther : Fin 6) (mOther : Nat) (w2 : List (Fin 6 × Fin 4))
    (hval1 : isValidDual6Walk f m w1 = true)
    (hrank1 : dual6FirstExitRank f w1 = some r)
    (hge : minRank ≤ r)
    (hval2 : isValidDual6Walk sOther mOther w2 = true)
    (hshare : ∃ fc : Fin 6, fc ∈ walk6Faces f w1 ∧ fc ∈ walk6Faces sOther w2) :
    dual6FaceChordMinHasCompatiblePair f m minRank sOther mOther = true := by
  unfold dual6FaceChordMinHasCompatiblePair
  rw [List.any_eq_true]
  refine ⟨w1, filterDual6WalksMin_complete f m minRank r w1 hval1 hrank1 hge, ?_⟩
  rw [List.any_eq_true]
  refine ⟨w2, enumDual6Walks_complete sOther mOther w2 hval2, ?_⟩
  exact (walks6ShareFace_eq_true_iff f w1 sOther w2).mpr hshare

theorem dual6FaceChordMaxHasCompatiblePair_complete
    (f : Fin 6) (m maxRank r : Nat) (w1 : List (Fin 6 × Fin 4))
    (sOther : Fin 6) (mOther : Nat) (w2 : List (Fin 6 × Fin 4))
    (hval1 : isValidDual6Walk f m w1 = true)
    (hrank1 : dual6FirstExitRank f w1 = some r)
    (hle : r ≤ maxRank)
    (hval2 : isValidDual6Walk sOther mOther w2 = true)
    (hshare : ∃ fc : Fin 6, fc ∈ walk6Faces f w1 ∧ fc ∈ walk6Faces sOther w2) :
    dual6FaceChordMaxHasCompatiblePair f m maxRank sOther mOther = true := by
  unfold dual6FaceChordMaxHasCompatiblePair
  rw [List.any_eq_true]
  refine ⟨w1, filterDual6WalksMax_complete f m maxRank r w1 hval1 hrank1 hle, ?_⟩
  rw [List.any_eq_true]
  refine ⟨w2, enumDual6Walks_complete sOther mOther w2 hval2, ?_⟩
  exact (walks6ShareFace_eq_true_iff f w1 sOther w2).mpr hshare

end FaceChordFirstExit

/-! ## 4. Main Theorem 7 (`L_PairDual6_FaceChord`), CEGAR / SAT Bridge & Concrete Witnesses -/

section Theorem7Main

/--
Unified obstruction witness for Theorem 7 (`L_PairDual6_FaceChord`), covering:
- `dipPinConflict`: orientation-pinning contradiction from Lemma 7.1 (`L_DipPin`);
- `dual6NoPair`: bare `DUAL_3CR` 6-face walk incompatibility (`dual6HasCompatiblePair = false`);
- `dual6FaceChordMinEmpty` / `dual6FaceChordMaxEmpty`: Face-Chord First-Exit eliminates
  all valid `DUAL_3CR` walks of a disjoint/sibling arm;
- `dual6FaceChordMinNoPair` / `dual6FaceChordMaxNoPair`: Face-Chord First-Exit prunes
  all `DUAL_3CR` walks capable of sharing a face with a crossing arm;
- `bridge5FaceChordMinEmpty` / `bridge5FaceChordMaxEmpty` /
  `bridge5FaceChordMinNoPair` / `bridge5FaceChordMaxNoPair`: the corresponding
  Face-Chord First-Exit obstructions on `BRIDGE_DUAL` (`Fin 5`).
-/
inductive L_PairDual6_FaceChord : Prop where
  | dipPinConflict (bFirst : Seg)
      (h0 : bFirst = Seg.b0.other) (h1 : bFirst = Seg.b1.other) :
      L_PairDual6_FaceChord
  | dual6NoPair (s1 : Fin 6) (m1 : Nat) (s2 : Fin 6) (m2 : Nat)
      (h_no_pair : dual6HasCompatiblePair s1 m1 s2 m2 = false)
      (w1 w2 : List (Fin 6 × Fin 4))
      (hval1 : isValidDual6Walk s1 m1 w1 = true)
      (hval2 : isValidDual6Walk s2 m2 w2 = true)
      (hshare : ∃ f : Fin 6, f ∈ walk6Faces s1 w1 ∧ f ∈ walk6Faces s2 w2) :
      L_PairDual6_FaceChord
  | dual6FaceChordMinEmpty (f : Fin 6) (m minRank r : Nat)
      (h_empty : filterDual6WalksMin f m minRank = [])
      (w : List (Fin 6 × Fin 4))
      (hval : isValidDual6Walk f m w = true)
      (hrank : dual6FirstExitRank f w = some r)
      (hge : minRank ≤ r) :
      L_PairDual6_FaceChord
  | dual6FaceChordMaxEmpty (f : Fin 6) (m maxRank r : Nat)
      (h_empty : filterDual6WalksMax f m maxRank = [])
      (w : List (Fin 6 × Fin 4))
      (hval : isValidDual6Walk f m w = true)
      (hrank : dual6FirstExitRank f w = some r)
      (hle : r ≤ maxRank) :
      L_PairDual6_FaceChord
  | dual6FaceChordMinNoPair (f : Fin 6) (m minRank r : Nat) (sOther : Fin 6) (mOther : Nat)
      (h_no_pair : dual6FaceChordMinHasCompatiblePair f m minRank sOther mOther = false)
      (w1 w2 : List (Fin 6 × Fin 4))
      (hval1 : isValidDual6Walk f m w1 = true)
      (hrank1 : dual6FirstExitRank f w1 = some r)
      (hge : minRank ≤ r)
      (hval2 : isValidDual6Walk sOther mOther w2 = true)
      (hshare : ∃ fc : Fin 6, fc ∈ walk6Faces f w1 ∧ fc ∈ walk6Faces sOther w2) :
      L_PairDual6_FaceChord
  | dual6FaceChordMaxNoPair (f : Fin 6) (m maxRank r : Nat) (sOther : Fin 6) (mOther : Nat)
      (h_no_pair : dual6FaceChordMaxHasCompatiblePair f m maxRank sOther mOther = false)
      (w1 w2 : List (Fin 6 × Fin 4))
      (hval1 : isValidDual6Walk f m w1 = true)
      (hrank1 : dual6FirstExitRank f w1 = some r)
      (hle : r ≤ maxRank)
      (hval2 : isValidDual6Walk sOther mOther w2 = true)
      (hshare : ∃ fc : Fin 6, fc ∈ walk6Faces f w1 ∧ fc ∈ walk6Faces sOther w2) :
      L_PairDual6_FaceChord
  | bridge5FaceChordMinEmpty (f : Fin 5) (m minRank r : Nat)
      (h_empty : filterBridge5WalksMin f m minRank = [])
      (w : List (Fin 5 × Fin 4))
      (hval : isValidBridgeWalk f m w = true)
      (hrank : bridge5FirstExitRank f w = some r)
      (hge : minRank ≤ r) :
      L_PairDual6_FaceChord
  | bridge5FaceChordMaxEmpty (f : Fin 5) (m maxRank r : Nat)
      (h_empty : filterBridge5WalksMax f m maxRank = [])
      (w : List (Fin 5 × Fin 4))
      (hval : isValidBridgeWalk f m w = true)
      (hrank : bridge5FirstExitRank f w = some r)
      (hle : r ≤ maxRank) :
      L_PairDual6_FaceChord
  | bridge5FaceChordMinNoPair (f : Fin 5) (m minRank r : Nat) (sOther : Fin 5) (mOther : Nat)
      (h_no_pair : bridge5FaceChordMinHasCompatiblePair f m minRank sOther mOther = false)
      (w1 w2 : List (Fin 5 × Fin 4))
      (hval1 : isValidBridgeWalk f m w1 = true)
      (hrank1 : bridge5FirstExitRank f w1 = some r)
      (hge : minRank ≤ r)
      (hval2 : isValidBridgeWalk sOther mOther w2 = true)
      (hshare : ∃ fc : Fin 5, fc ∈ walkFaces f w1 ∧ fc ∈ walkFaces sOther w2) :
      L_PairDual6_FaceChord
  | bridge5FaceChordMaxNoPair (f : Fin 5) (m maxRank r : Nat) (sOther : Fin 5) (mOther : Nat)
      (h_no_pair : bridge5FaceChordMaxHasCompatiblePair f m maxRank sOther mOther = false)
      (w1 w2 : List (Fin 5 × Fin 4))
      (hval1 : isValidBridgeWalk f m w1 = true)
      (hrank1 : bridge5FirstExitRank f w1 = some r)
      (hle : r ≤ maxRank)
      (hval2 : isValidBridgeWalk sOther mOther w2 = true)
      (hshare : ∃ fc : Fin 5, fc ∈ walkFaces f w1 ∧ fc ∈ walkFaces sOther w2) :
      L_PairDual6_FaceChord

/--
**Main Theorem 7 (`law_pair_dual6_face_chord_sound`):**
Every `L_PairDual6_FaceChord` obstruction — whether from `L_DipPin`, bare `DUAL_3CR`
walk incompatibility, or Face-Chord First-Exit pruning on `DUAL_3CR` (`Fin 6`) or
`BRIDGE_DUAL` (`Fin 5`) — refutes planarity unconditionally (`False`).
-/
theorem law_pair_dual6_face_chord_sound (h : L_PairDual6_FaceChord) : False := by
  cases h with
  | dipPinConflict bFirst h0 h1 =>
    exact L_DipPin_two_siblings_conflict bFirst h0 h1
  | dual6NoPair s1 m1 s2 m2 h_no w1 w2 hv1 hv2 hsh =>
    have ht := dual6HasCompatiblePair_complete s1 m1 w1 s2 m2 w2 hv1 hv2 hsh
    rw [h_no] at ht
    exact Bool.noConfusion ht
  | dual6FaceChordMinEmpty f m minRank r h_emp w hv hr hge =>
    have hmem := filterDual6WalksMin_complete f m minRank r w hv hr hge
    rw [h_emp] at hmem
    exact List.not_mem_nil hmem
  | dual6FaceChordMaxEmpty f m maxRank r h_emp w hv hr hle =>
    have hmem := filterDual6WalksMax_complete f m maxRank r w hv hr hle
    rw [h_emp] at hmem
    exact List.not_mem_nil hmem
  | dual6FaceChordMinNoPair f m minRank r sO mO h_no w1 w2 hv1 hr1 hge hv2 hsh =>
    have ht := dual6FaceChordMinHasCompatiblePair_complete f m minRank r w1 sO mO w2 hv1 hr1 hge hv2 hsh
    rw [h_no] at ht
    exact Bool.noConfusion ht
  | dual6FaceChordMaxNoPair f m maxRank r sO mO h_no w1 w2 hv1 hr1 hle hv2 hsh =>
    have ht := dual6FaceChordMaxHasCompatiblePair_complete f m maxRank r w1 sO mO w2 hv1 hr1 hle hv2 hsh
    rw [h_no] at ht
    exact Bool.noConfusion ht
  | bridge5FaceChordMinEmpty f m minRank r h_emp w hv hr hge =>
    have hmem := filterBridge5WalksMin_complete f m minRank r w hv hr hge
    rw [h_emp] at hmem
    exact List.not_mem_nil hmem
  | bridge5FaceChordMaxEmpty f m maxRank r h_emp w hv hr hle =>
    have hmem := filterBridge5WalksMax_complete f m maxRank r w hv hr hle
    rw [h_emp] at hmem
    exact List.not_mem_nil hmem
  | bridge5FaceChordMinNoPair f m minRank r sO mO h_no w1 w2 hv1 hr1 hge hv2 hsh =>
    have ht := bridge5FaceChordMinHasCompatiblePair_complete f m minRank r w1 sO mO w2 hv1 hr1 hge hv2 hsh
    rw [h_no] at ht
    exact Bool.noConfusion ht
  | bridge5FaceChordMaxNoPair f m maxRank r sO mO h_no w1 w2 hv1 hr1 hle hv2 hsh =>
    have ht := bridge5FaceChordMaxHasCompatiblePair_complete f m maxRank r w1 sO mO w2 hv1 hr1 hle hv2 hsh
    rw [h_no] at ht
    exact Bool.noConfusion ht

/--
**CEGAR Blocking-Clause Bridge (`theorem7_blocking_clause_sound`):**
If every planar realization `s` satisfying partial assignment `cube` triggers a
Theorem 7 obstruction (`L_PairDual6_FaceChord`), then:
1. `cube` is falsified by every planar realization (`evalCube (encode s) cube = false`), and
2. `blockingClause cube` is sound for every planar realization via `cegar_oracle_cut_sound`.
-/
theorem theorem7_blocking_clause_sound {S : Type}
    (IsPlanar : S → Prop) (encode : S → Assign) (cube : List Lit)
    (h_th7 : ∀ s : S, IsPlanar s → evalCube (encode s) cube = true → L_PairDual6_FaceChord) :
    (∀ s : S, IsPlanar s → evalCube (encode s) cube = false) ∧
    (∀ s : S, IsPlanar s → evalClause (encode s) (blockingClause cube) = true) := by
  have h_nonplanar : ∀ s : S, IsPlanar s → evalCube (encode s) cube = false := by
    intro s hs
    cases hc : evalCube (encode s) cube with
    | false => rfl
    | true => exact False.elim (law_pair_dual6_face_chord_sound (h_th7 s hs hc))
  exact ⟨h_nonplanar, cegar_oracle_cut_sound IsPlanar encode cube h_nonplanar⟩

/--
**`Db666SatEncoding` + LRAT Bridge (`theorem7_sat_encoding_lrat_refutation`):**
Given a `Db666SatEncoding S P`, a list of Theorem 7 obstructed cubes `cubes`, and a
kernel-verified LRAT refutation of `enc.fullDB ++ clauseListToDB startId (cubes.map blockingClause)`,
no realization `s` satisfies `P s`.
-/
theorem theorem7_sat_encoding_lrat_refutation {S : Type} {P : S → Prop}
    (enc : Db666SatEncoding S P) (startId : Nat) (cubes : List (List Lit))
    (steps : List LratStep)
    (h_cubes : ∀ cube ∈ cubes, ∀ s : S, P s → evalCube (enc.encode s) cube = true → L_PairDual6_FaceChord)
    (h_lrat : checkLratProof (enc.fullDB ++ clauseListToDB startId (cubes.map blockingClause)) steps = true) :
    ∀ s : S, ¬ P s := by
  apply db666_encoded_lrat_refutation_with_cuts enc (clauseListToDB startId (cubes.map blockingClause)) steps
  · intro s hs
    rw [dbEval_clauseListToDB]
    intro c hc
    rw [List.mem_map] at hc
    rcases hc with ⟨cube, hcube_mem, rfl⟩
    exact (theorem7_blocking_clause_sound P enc.encode cube (h_cubes cube hcube_mem)).2 s hs
  · exact h_lrat

/-! ### Decidable Kernel-Verified Witnesses (Motif #1 of `(3, 0, False)` & `Fin 5`/`Fin 6`) -/

/--
**Motif #1 of `(3, 0, False)` — Strict Strengthening by Face-Chord First-Exit on `DUAL_3CR`:**
In Face `0` of `DUAL_3CR`:
- Without Face-Chord First-Exit, arm `x2` (starting at Face `0`, mask `4` = `{b_0}`)
  and crossing arm `y` (starting at Face `2`, mask `1` = `{a_0}`) ARE dual-compatible
  (`dual6HasCompatiblePair 0 4 2 1 = true`), because `x2` can enter interior triangle `5`
  via rank `2` `(5, b0)` and share Face `5` with `y`'s walk `[(5, a0)]`.
- However, sibling arm `x1` (starting at `p1 >_{CW} p2` in Face `0`, mask `2` = `{a_1}`)
  has **unique** first-exit rank `r* = 4` (`(4, a1)`).
- Face-Chord First-Exit forces `rank(first_exit(x2)) ≥ 4`, pruning `(5, b0)` (rank `2 < 4`)
  and leaving only `[(3, b0)]` (visiting `{0, 3}`), which shares NO face with `y` (`{2, 5}`):
  `dual6FaceChordMinHasCompatiblePair 0 4 4 2 1 = false`!
-/
theorem dual6_motif1_face_chord_prunes_triangle5_unsat :
    dual6HasCompatiblePair ⟨0, by omega⟩ 4 ⟨2, by omega⟩ 1 = true ∧
    uniqueFirstExitRank6 ⟨0, by omega⟩ 2 = some 4 ∧
    dual6FaceChordMinHasCompatiblePair ⟨0, by omega⟩ 4 4 ⟨2, by omega⟩ 1 = false :=
  ⟨rfl, rfl, rfl⟩

/--
**Motif #1 of `(3, 0, False)` — Direct Empty-Walk Refutation via `maxRank` on `DUAL_3CR`:**
In Face `0`, sibling `x1` (mask `8` = `{b_1}`) has unique first-exit rank `r* = 1` (`(5, b1)`).
For any sibling `x2` with `p2 >_{CW} p1` and mask `2` = `{a_1}` (whose only exit from Face `0`
is `(4, a1)` at rank `4 > 1`), `filterDual6WalksMax 0 2 1 = []` (zero admissible walks).
-/
theorem dual6_motif1_face_chord_max_empty_unsat :
    uniqueFirstExitRank6 ⟨0, by omega⟩ 8 = some 1 ∧
    filterDual6WalksMax ⟨0, by omega⟩ 2 1 = [] :=
  ⟨rfl, rfl⟩

/-- Bare `DUAL_3CR` witness: opposite boundary corners `1` and `3` with mask `0` cannot share a face. -/
theorem dual6_opposite_corners_unsat :
    dual6HasCompatiblePair ⟨1, by omega⟩ 0 ⟨3, by omega⟩ 0 = false :=
  rfl

/-- `BRIDGE_DUAL` (`Fin 5`) Face-Chord First-Exit witness (`minRank` and `maxRank` empty filters). -/
theorem bridge5_face_chord_empty_witnesses_unsat :
    uniqueFirstExitRank5 ⟨0, by omega⟩ 2 = some 3 ∧
    filterBridge5WalksMin ⟨0, by omega⟩ 4 3 = [] ∧
    uniqueFirstExitRank5 ⟨0, by omega⟩ 4 = some 1 ∧
    filterBridge5WalksMax ⟨0, by omega⟩ 8 1 = [] :=
  ⟨rfl, rfl, rfl, rfl⟩

end Theorem7Main

end Db666

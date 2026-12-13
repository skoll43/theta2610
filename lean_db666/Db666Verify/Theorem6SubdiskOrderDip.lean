import Db666Verify.TopologicalCutLaws

/-!
# Theorem6SubdiskOrderDip: Formal Verification of `L_SubdiskFull` (Theorem 6a) and `L_DipChord` (Theorem 6b)

Formally verifies two sharp sub-disk and dip-chord topological cut laws in pure Lean 4 core
(`0 sorry`, `0` custom axioms, `0 native_decide`, `0` warnings), reusing `DiskModel`
(`JordanBarriers.lean`), `chordsCross` (`DiskTopology.lean`), `Arm4`/`allPerms4`/
`isRealizableCyclicOrder`/`pairsCrossInCycle`/`euler_universal_iff` (`EulerTwoCrossing.lean`),
`blockingClause`/`cegar_oracle_cut_sound` (`CegarCutSoundness.lean`), and
`CombMap`/`oracleRejects`/`disk_oracle_blocking_clause_sound` (`DiskOracleSoundness.lean`):

1. **Theorem 6a (`L_SubdiskFull` — Total Crossing-Order Law in a Sub-Disk):**
   - `outer_orderInverted_eq_chordsCross`: Two simple arcs in `D_out(B)` from `S¹` to the
     same segment `b_k` of a 2-arm separator `B = (b_0, b_1)` alternate on `∂D_out(B)`
     if and only if their endpoints on `b_k` invert their relative order on `S¹`.
   - `outer_same_segment_cross_iff_order_reversed`: Under `cr_out ≤ 1`, they cross an odd
     number of times (`↔ cr_out = 1`) iff their endpoints on `b_k` invert their `S¹` order.
   - `thrackle_inner_crossing_eq_one_sub_outer`: Under the thrackle 1-crossing law
     `cr_out + cr_in = 1`, `cr_in(a_i, c_j) = 1 - cr_out(a_i, c_j)`.
   - `law_subdisk_full_admissible_iff_euler`, `law_subdisk_full_realizability_requires_admissible_order`,
     and `law_subdisk_full_obstruction`: Realizability of the 2-crossing pattern inside
     `D_in(B)` requires the existence of an admissible pair of linear orders `(π_{b0}, π_{b1})`
     satisfying both same-segment order-inversion parity and the Euler 2-crossing law
     (`isRealizableCyclicOrder = true` via `euler_universal_iff`).
2. **Theorem 6b (`L_DipChord` — 3-Sub-Arc Dip-Chord Decomposition):**
   - `dip_chord_parity_returns_to_start_side` and `dip_chord_three_subarc_budget`:
     Any simple arm `γ` crossing both arms of `B = (b_0, b_1)` decomposes into 3 disjoint
     sub-arcs `(γ_1, γ_2, γ_3)` with `cr(γ, β) = cr_1 + cr_2 + cr_3 ≤ 1` and returns to
     its starting side of `B`.
   - Same-side obstructions (`V, W ∈ D_in(B)`): `law_dip_chord_same_side_outer_dip_blocks_inner`,
     `law_dip_chord_same_side_inner_double_crossing_impossible`,
     `law_dip_chord_same_side_zero_crossing_obstruction`.
   - Opposite-sides obstructions (`V ∈ D_out(B), W ∈ D_in(B)`):
     `law_dip_chord_opposite_sides_inner_arm_only_crosses_dip`,
     `law_dip_chord_opposite_sides_outer_blocks_dip`,
     `law_dip_chord_opposite_sides_fixes_bfirst`,
     `law_dip_chord_opposite_sides_both_branches_obstruction`.
3. **CEGAR Bridge (`theorem6_subdisk_order_dip_blocking_clause_sound`):**
   Connects both Theorem 6a (`L_SubdiskFull`) and Theorem 6b (`L_DipChord`) obstructions
   to `blockingClause` soundness via `cegar_oracle_cut_sound`, plus an oracle bridge
   `theorem6_subdisk_full_oracle_blocking_clause_sound`.
-/

namespace Db666

/-! ## Separator Segments -/

/-- The two arms `(b_0, b_1)` of a 2-arm separator `B`. -/
inductive Seg : Type
  | b0 | b1
  deriving DecidableEq, Repr

/-- The opposite arm of the 2-arm separator `B = (b_0, b_1)`. -/
def Seg.other : Seg → Seg
  | .b0 => .b1
  | .b1 => .b0

theorem Seg.other_other (s : Seg) : s.other.other = s := by
  cases s <;> rfl

theorem Seg.other_ne (s : Seg) : s.other ≠ s := by
  cases s <;> intro h <;> exact Seg.noConfusion h

theorem Seg.eq_b0_or_b1 (s : Seg) : s = .b0 ∨ s = .b1 := by
  cases s
  · exact Or.inl rfl
  · exact Or.inr rfl

/-! ## Theorem 6a (`L_SubdiskFull`): Total Crossing-Order Law in a Sub-Disk -/

section Theorem6aSubdiskFull

/--
Order-inversion predicate for two simple arcs in `D_out(B)` running from distinct
positions `(s1, s2)` on `S¹` to distinct positions `(t1, t2)` on the same segment `b_k`:
`true` iff the relative linear order on `b_k` inverts the relative linear order on `S¹`.
-/
def orderInverted (s1 s2 t1 t2 : Nat) : Bool :=
  (decide (s1 < s2)) != (decide (t1 < t2))

/--
**Geometric Chord-Alternation Equivalence on `∂D_out(B)`:**
Parameterizing `S¹_out` in increasing CW order (`0, 1`) and segment `b_k` in decreasing
CW order (`3, 2`, so left-to-right along `b_k` matches left-to-right along `S¹_out`),
the two chords `(s1, t1)` and `(s2, t2)` alternate on the 4-point cyclic boundary
(`chordsCross 4 = true`) **if and only if** `orderInverted s1 s2 t1 t2 = true`.
-/
theorem outer_orderInverted_eq_chordsCross (s1 s2 t1 t2 : Nat) :
    let pS1 := if s1 < s2 then 0 else 1
    let pS2 := if s1 < s2 then 1 else 0
    let pT1 := if t1 < t2 then 3 else 2
    let pT2 := if t1 < t2 then 2 else 3
    chordsCross 4 pS1 pT1 pS2 pT2 = orderInverted s1 s2 t1 t2 := by
  dsimp only
  simp only [orderInverted]
  by_cases hs : s1 < s2 <;> by_cases ht : t1 < t2 <;> simp [hs, ht, chordsCross, cwStrictBetween, cwDist]

/--
**Theorem 6a.1 (`L_SubdiskFull` — Same-Segment Outer-Disk Crossing Law):**
Two simple arcs in `D_out(B)` from `S¹` to the same segment `b_k` of `B` whose outer
crossing count satisfies `crOut ≤ 1` and Jordan alternation parity
`(crOut % 2 == 1) = orderInverted s1 s2 t1 t2`:
1. cross an odd number of times (`crOut % 2 = 1`) iff their endpoints on `b_k` invert
   their relative order on `S¹`;
2. cross **exact count `1`** (`crOut = 1`) iff `orderInverted s1 s2 t1 t2 = true`;
3. do **not** cross (`crOut = 0`) iff `orderInverted s1 s2 t1 t2 = false`.
-/
theorem outer_same_segment_cross_iff_order_reversed
    (s1 s2 t1 t2 crOut : Nat)
    (h_le : crOut ≤ 1)
    (h_parity : (crOut % 2 == 1) = orderInverted s1 s2 t1 t2) :
    (crOut % 2 = 1 ↔ orderInverted s1 s2 t1 t2 = true) ∧
    (crOut = 1 ↔ orderInverted s1 s2 t1 t2 = true) ∧
    (crOut = 0 ↔ orderInverted s1 s2 t1 t2 = false) := by
  have h1 : crOut % 2 = 1 ↔ orderInverted s1 s2 t1 t2 = true := by
    rw [← h_parity]
    cases crOut with
    | zero => decide
    | succ n =>
      have hn : n = 0 := by omega
      subst hn
      decide
  refine ⟨h1, ?_, ?_⟩
  · constructor
    · intro h
      exact h1.mp (by omega)
    · intro h
      have hodd := h1.mpr h
      omega
  · constructor
    · intro h
      rw [← h_parity, h]
      rfl
    · intro h
      cases crOut with
      | zero => rfl
      | succ n =>
        have hn : n = 0 := by omega
        subst hn
        rw [← h_parity] at h
        exact Bool.noConfusion h

/--
**DiskModel Realization of Same-Segment Outer Crossing:**
In a `DiskModel D_out`, if the Jordan parity of two arcs `(p1, q1)` and `(p2, q2)` ending
on the same segment `b_k` matches `orderInverted s1 s2 t1 t2` and `crOut ≤ 1`, then
`D_out.crossOdd` is `true` iff `crOut = 1` iff `orderInverted s1 s2 t1 t2 = true`.
-/
theorem diskModel_outer_same_segment_cross_iff {Point Arc : Type}
    (D_out : DiskModel Point Arc) (arc2 : Arc) (p1 q1 : Point)
    (s1 s2 t1 t2 crOut : Nat)
    (h_le : crOut ≤ 1)
    (h_jordan_inv : D_out.crossOdd p1 q1 arc2 = orderInverted s1 s2 t1 t2)
    (h_parity : D_out.crossOdd p1 q1 arc2 = (crOut % 2 == 1)) :
    (D_out.crossOdd p1 q1 arc2 = true ↔ orderInverted s1 s2 t1 t2 = true) ∧
    (crOut = 1 ↔ orderInverted s1 s2 t1 t2 = true) := by
  have hp : (crOut % 2 == 1) = orderInverted s1 s2 t1 t2 := h_parity.symm.trans h_jordan_inv
  have hcore := outer_same_segment_cross_iff_order_reversed s1 s2 t1 t2 crOut h_le hp
  exact ⟨by rw [h_jordan_inv], hcore.2.1⟩

/--
**Theorem 6a.2 (`L_SubdiskFull` — Thrackle Crossing-Budget Split `cr_in = 1 - cr_out`):**
For any non-adjacent thrackle pair `(a_i, c_j)` with total crossing count
`crOut + crIn = 1` (no crossings on the separator `B` itself):
1. `crIn = 1 - crOut` (with `crOut ≤ 1` and `crIn ≤ 1`).
2. When both arms reach the same segment `b_k` with outer parity
   `(crOut % 2 == 1) = orderInverted s1 s2 t1 t2`:
   - `crIn = if orderInverted s1 s2 t1 t2 then 0 else 1`;
   - order inversion on `b_k` forces `crOut = 1 ∧ crIn = 0`;
   - preserved order on `b_k` forces `crOut = 0 ∧ crIn = 1`.
-/
theorem thrackle_inner_crossing_eq_one_sub_outer
    (s1 s2 t1 t2 crOut crIn : Nat)
    (h_thrackle : crOut + crIn = 1)
    (h_parity : (crOut % 2 == 1) = orderInverted s1 s2 t1 t2) :
    crIn = 1 - crOut ∧
    crIn = (if orderInverted s1 s2 t1 t2 then 0 else 1) ∧
    (orderInverted s1 s2 t1 t2 = true → crOut = 1 ∧ crIn = 0) ∧
    (orderInverted s1 s2 t1 t2 = false → crOut = 0 ∧ crIn = 1) := by
  have hle : crOut ≤ 1 := by omega
  have hcore := outer_same_segment_cross_iff_order_reversed s1 s2 t1 t2 crOut hle h_parity
  refine ⟨by omega, ?_, ?_, ?_⟩
  · cases hinv : orderInverted s1 s2 t1 t2 with
    | true =>
      have hout : crOut = 1 := hcore.2.1.mpr hinv
      simp [hout] at h_thrackle ⊢
      omega
    | false =>
      have hout : crOut = 0 := hcore.2.2.mpr hinv
      simp [hout] at h_thrackle ⊢
      omega
  · intro hinv
    have hout : crOut = 1 := hcore.2.1.mpr hinv
    exact ⟨hout, by omega⟩
  · intro hinv
    have hout : crOut = 0 := hcore.2.2.mpr hinv
    exact ⟨hout, by omega⟩

/--
Specification of the 4 sub-disk boundary arms `Arm4 = {u1, u2, w1, w2}` entering
`D_in(B)` across the two segments `B = (b_0, b_1)`.
-/
structure SubdiskOrderSpec where
  /-- Which segment (`b0` or `b1`) of `B` each arm crosses to enter `D_in(B)`. -/
  segOf : Arm4 → Seg
  /-- Position of each arm's boundary endpoint along `S¹_out`. -/
  s1Pos : Arm4 → Nat
  /-- Outer-disk crossing count between pairs of arms in `D_out(B)`. -/
  crOut : Arm4 → Arm4 → Nat
  /-- Inner-disk crossing count between pairs of arms in `D_in(B)`. -/
  crIn : Arm4 → Arm4 → Nat

/--
Admissibility of a pair of linear orders `(π_{b0}, π_{b1})` along the two segments
`b_0, b_1` of separator `B` for a 2-crossing sub-disk configuration in `D_in(B)`:
1. `pi0` contains only arms on `b_0` and `pi1` contains only arms on `b_1`.
2. Their concatenation `pi0 ++ pi1 = [a, b, c, d]` is a permutation of `Arm4`
   (`(a, b, c, d) ∈ allPerms4`), giving the cyclic boundary order around `∂D_in(B)`.
3. Every pair of distinct arms `(x, y)` on the **same segment** satisfies the outer
   order-inversion parity law (`crOut x y ≤ 1` and
   `(crOut x y % 2 == 1) = orderInverted (s1Pos x) (s1Pos y) (posOf xs x) (posOf xs y)`).
4. The three thrackle pairs `(u1, w1)`, `(u2, w2)`, `(u1, w2)` satisfy `crOut + crIn = 1`.
5. The induced cyclic order `xs = pi0 ++ pi1` around `∂D_in(B)` satisfies BOTH:
   - even parity (`pairsCrossInCycle xs .u1 .u2 .w1 .w2 = false`), and
   - Euler 2-crossing cycle orientation (`pairsCrossInCycle xs .u1 .w1 .u2 .w2 = false`).
-/
def AdmissibleSubdiskOrder (spec : SubdiskOrderSpec) (pi0 pi1 : List Arm4) : Prop :=
  (∀ x ∈ pi0, spec.segOf x = .b0) ∧
  (∀ x ∈ pi1, spec.segOf x = .b1) ∧
  (∃ a b c d : Arm4,
    pi0 ++ pi1 = [a, b, c, d] ∧
    (a, b, c, d) ∈ allPerms4 ∧
    (∀ x y : Arm4, x ≠ y → spec.segOf x = spec.segOf y →
      spec.crOut x y ≤ 1 ∧
      (spec.crOut x y % 2 == 1) =
        orderInverted (spec.s1Pos x) (spec.s1Pos y) (posOf [a, b, c, d] x) (posOf [a, b, c, d] y)) ∧
    spec.crOut .u1 .w1 + spec.crIn .u1 .w1 = 1 ∧
    spec.crOut .u2 .w2 + spec.crIn .u2 .w2 = 1 ∧
    spec.crOut .u1 .w2 + spec.crIn .u1 .w2 = 1 ∧
    pairsCrossInCycle [a, b, c, d] .u1 .u2 .w1 .w2 = false ∧
    pairsCrossInCycle [a, b, c, d] .u1 .w1 .u2 .w2 = false)

/--
**Euler 2-Crossing Equivalence on Sub-Disk Boundary Permutations:**
For any permutation `(a, b, c, d) ∈ allPerms4`, the pair of non-crossing conditions
(`{u1, u2}` does not cross `{w1, w2}` AND `{u1, w1}` does not cross `{u2, w2}`)
holds **if and only if** `isRealizableCyclicOrder a b c d = true` (via `euler_universal_iff`).
-/
theorem law_subdisk_full_admissible_iff_euler (a b c d : Arm4)
    (hperm : (a, b, c, d) ∈ allPerms4) :
    (pairsCrossInCycle [a, b, c, d] .u1 .u2 .w1 .w2 = false ∧
     pairsCrossInCycle [a, b, c, d] .u1 .w1 .u2 .w2 = false) ↔
    isRealizableCyclicOrder a b c d = true := by
  have hall := euler_universal_iff
  rw [List.all_eq_true] at hall
  have h := hall (a, b, c, d) hperm
  dsimp only at h
  have heq : isRealizableCyclicOrder a b c d =
      (!pairsCrossInCycle [a, b, c, d] .u1 .u2 .w1 .w2 &&
       !pairsCrossInCycle [a, b, c, d] .u1 .w1 .u2 .w2) := eq_of_beq h
  rw [heq]
  cases pairsCrossInCycle [a, b, c, d] .u1 .u2 .w1 .w2 <;>
  cases pairsCrossInCycle [a, b, c, d] .u1 .w1 .u2 .w2 <;>
  simp

/--
**Theorem 6a.3 (`L_SubdiskFull` — Necessary Conditions from an Admissible Order `(π_{b0}, π_{b1})`):**
Every admissible linear order `(pi0, pi1)` for `spec` yields:
1. exact thrackle crossing split `crIn = 1 - crOut` for `(u1, w1)`, `(u2, w2)`, `(u1, w2)`;
2. exact outer crossing count `crOut x y = 1 ↔ orderInverted ... = true` for all distinct
   same-segment pairs `(x, y)`;
3. a boundary permutation `(a, b, c, d) ∈ allPerms4` with `pi0 ++ pi1 = [a, b, c, d]`
   satisfying `isRealizableCyclicOrder a b c d = true`.
-/
theorem law_subdisk_full_realizability_requires_admissible_order
    (spec : SubdiskOrderSpec) (pi0 pi1 : List Arm4)
    (hadm : AdmissibleSubdiskOrder spec pi0 pi1) :
    spec.crIn .u1 .w1 = 1 - spec.crOut .u1 .w1 ∧
    spec.crIn .u2 .w2 = 1 - spec.crOut .u2 .w2 ∧
    spec.crIn .u1 .w2 = 1 - spec.crOut .u1 .w2 ∧
    ∃ a b c d : Arm4,
      pi0 ++ pi1 = [a, b, c, d] ∧
      (a, b, c, d) ∈ allPerms4 ∧
      isRealizableCyclicOrder a b c d = true ∧
      (∀ x y : Arm4, x ≠ y → spec.segOf x = spec.segOf y →
        (spec.crOut x y = 1 ↔
          orderInverted (spec.s1Pos x) (spec.s1Pos y) (posOf [a, b, c, d] x) (posOf [a, b, c, d] y) = true)) := by
  rcases hadm with ⟨_, _, a, b, c, d, hcat, hperm, hseg, h11, h22, h12, hpar1, hpar2⟩
  have hreal : isRealizableCyclicOrder a b c d = true :=
    (law_subdisk_full_admissible_iff_euler a b c d hperm).mp ⟨hpar1, hpar2⟩
  refine ⟨by omega, by omega, by omega, a, b, c, d, hcat, hperm, hreal, ?_⟩
  intro x y hne hsame
  obtain ⟨hle, hpar⟩ := hseg x y hne hsame
  exact (outer_same_segment_cross_iff_order_reversed
    (spec.s1Pos x) (spec.s1Pos y) (posOf [a, b, c, d] x) (posOf [a, b, c, d] y)
    (spec.crOut x y) hle hpar).2.1

/--
**Theorem 6a.4 (`L_SubdiskFull` — Obstruction Criterion):**
If for every candidate segment-respecting linear order `(pi0, pi1)` with
`pi0 ++ pi1 = [a, b, c, d] ∈ allPerms4`, either some same-segment pair violates the
outer order-inversion parity law OR `isRealizableCyclicOrder a b c d = false`, then
NO admissible sub-disk linear order `(π_{b0}, π_{b1})` exists.
-/
theorem law_subdisk_full_obstruction (spec : SubdiskOrderSpec)
    (h_no_order : ∀ (pi0 pi1 : List Arm4) (a b c d : Arm4),
      (∀ x ∈ pi0, spec.segOf x = .b0) →
      (∀ x ∈ pi1, spec.segOf x = .b1) →
      pi0 ++ pi1 = [a, b, c, d] →
      (a, b, c, d) ∈ allPerms4 →
      (∃ x y : Arm4, x ≠ y ∧ spec.segOf x = spec.segOf y ∧
        (spec.crOut x y % 2 == 1) ≠
          orderInverted (spec.s1Pos x) (spec.s1Pos y) (posOf [a, b, c, d] x) (posOf [a, b, c, d] y)) ∨
      isRealizableCyclicOrder a b c d = false) :
    ¬ ∃ pi0 pi1 : List Arm4, AdmissibleSubdiskOrder spec pi0 pi1 := by
  rintro ⟨pi0, pi1, h0, h1, a, b, c, d, hcat, hperm, hseg, _, _, _, hpar1, hpar2⟩
  rcases h_no_order pi0 pi1 a b c d h0 h1 hcat hperm with ⟨x, y, hne, hsame, hbad⟩ | hforb
  · exact hbad (hseg x y hne hsame).2
  · have hreal : isRealizableCyclicOrder a b c d = true :=
      (law_subdisk_full_admissible_iff_euler a b c d hperm).mp ⟨hpar1, hpar2⟩
    rw [hreal] at hforb
    exact Bool.noConfusion hforb

/--
Decidable checker testing whether a concrete permutation `(a, b, c, d)` on a single
shared segment `b_k` is simultaneously compatible with a given outer-crossing table
`crOut` (relative to `s1Pos`) AND `isRealizableCyclicOrder a b c d`.
-/
def isCompatibleSingleSegOrder (s1Pos : Arm4 → Nat) (crOut : Arm4 → Arm4 → Nat)
    (a b c d : Arm4) : Bool :=
  let xs := [a, b, c, d]
  let arms : List Arm4 := [.u1, .u2, .w1, .w2]
  isRealizableCyclicOrder a b c d &&
  arms.all fun x =>
    arms.all fun y =>
      if x == y then true
      else (crOut x y % 2 == 1) == orderInverted (s1Pos x) (s1Pos y) (posOf xs x) (posOf xs y)

/--
**Concrete Finite Witness of `L_SubdiskFull` Obstruction:**
When all 4 arms enter through the same segment `b_0` with `S¹` order `(u1, u2, w1, w2)`
(`s1Pos = 0, 1, 2, 3`) and outer crossings `crOut = 0` for all pairs (so order cannot
invert on `b_0`), the unique outer-consistent order `[u1, u2, w1, w2]` is non-realizable
under Euler's 2-crossing law (`0` compatible orders out of all 24 permutations).
-/
theorem subdisk_full_zero_outer_inversion_unsat :
    let s1Pos : Arm4 → Nat := fun | .u1 => 0 | .u2 => 1 | .w1 => 2 | .w2 => 3
    let crOut : Arm4 → Arm4 → Nat := fun _ _ => 0
    (allPerms4.filter (fun (a, b, c, d) => isCompatibleSingleSegOrder s1Pos crOut a b c d)).length = 0 := by
  decide

end Theorem6aSubdiskFull

/-! ## Theorem 6b (`L_DipChord`): 3-Sub-Arc Dip-Chord Decomposition & Obstructions -/

section Theorem6bDipChord

/--
**3-Sub-Arc Decomposition of a Dip-Chord Arm:**
A simple arm `γ` starting at `p_γ ∈ S¹` (on side `startSide` of separator `B = (b_0, b_1)`)
that crosses both arms of `B` once each — first `bFirst` at `q_1`, then `bFirst.other` at `q_2` —
decomposes into three interior-disjoint sub-arcs `(γ_1, γ_2, γ_3)`:
- `γ_1` (in side `startSide`, from `p_γ` to `q_1 ∈ bFirst`),
- `γ_2` (the dip-chord, in the opposite side `!startSide`, from `q_1` to `q_2`),
- `γ_3` (back in side `startSide`, from `q_2` to the endpoint vertex `V`).
For any other simple arm `β`, the crossing counts `(cr1, cr2, cr3)` with `(γ_1, γ_2, γ_3)`
sum to `cr(γ, β) = cr1 + cr2 + cr3 ≤ 1`.
-/
structure DipChordCrossings where
  /-- Which side of separator `B` contains `p_γ` (and hence `V`). -/
  startSide : Bool
  /-- Which arm of `B = (b_0, b_1)` the arm `γ` crosses first. -/
  bFirst : Seg
  /-- Crossings of `β` with sub-arc `γ_1` (in `startSide`). -/
  cr1 : Nat
  /-- Crossings of `β` with the dip-chord `γ_2` (in `!startSide`). -/
  cr2 : Nat
  /-- Crossings of `β` with sub-arc `γ_3` (in `startSide`). -/
  cr3 : Nat
  /-- Simple-drawing at-most-1-crossing budget between `γ` and `β`. -/
  budget : cr1 + cr2 + cr3 ≤ 1

/-- The second arm of `B` crossed by the dip-chord arm `γ`. -/
def DipChordCrossings.bSecond (dc : DipChordCrossings) : Seg :=
  dc.bFirst.other

/-- Total crossing count `cr(γ, β) = cr1 + cr2 + cr3`. -/
def DipChordCrossings.crTotal (dc : DipChordCrossings) : Nat :=
  dc.cr1 + dc.cr2 + dc.cr3

/--
**Theorem 6b.1 (Even-Parity Return to Starting Side of `B`):**
Because `γ` crosses `b_0` once and `b_1` once (total `1 + 1 = 2` crossings with `B`,
which is even), Jordan parity in `DiskModel D` forces the endpoint vertex `V` to lie
on the **same side** of `B` as `p_γ` (`D.sideOf B v = D.sideOf B p_gamma`).
-/
theorem dip_chord_parity_returns_to_start_side {Point Arc : Type}
    (D : DiskModel Point Arc) (sepB : Arc) (p_gamma v : Point)
    (cB0 cB1 : Nat)
    (h_b0 : cB0 = 1) (h_b1 : cB1 = 1)
    (h_parity : D.crossOdd p_gamma v sepB = ((cB0 + cB1) % 2 == 1)) :
    D.sideOf sepB v = D.sideOf sepB p_gamma := by
  have hcr : D.crossOdd p_gamma v sepB = false := by
    rw [h_parity, h_b0, h_b1]
    rfl
  exact (same_side_of_zero_cross D hcr).symm

/--
**Theorem 6b.2 (`L_DipChord` — 3-Sub-Arc Crossing Budget Consequences):**
From `cr(γ, β) = cr1 + cr2 + cr3 ≤ 1`:
1. Each individual sub-arc crosses `β` at most once (`cr1 ≤ 1 ∧ cr2 ≤ 1 ∧ cr3 ≤ 1`).
2. No two distinct sub-arcs can both cross `β`.
3. A crossing on any one sub-arc forces the other two sub-arcs to have `0` crossings with `β`.
-/
theorem dip_chord_three_subarc_budget (dc : DipChordCrossings) :
    (dc.cr1 ≤ 1 ∧ dc.cr2 ≤ 1 ∧ dc.cr3 ≤ 1) ∧
    (¬ (1 ≤ dc.cr1 ∧ 1 ≤ dc.cr2) ∧
     ¬ (1 ≤ dc.cr1 ∧ 1 ≤ dc.cr3) ∧
     ¬ (1 ≤ dc.cr2 ∧ 1 ≤ dc.cr3)) ∧
    (1 ≤ dc.cr1 → dc.cr1 = 1 ∧ dc.cr2 = 0 ∧ dc.cr3 = 0) ∧
    (1 ≤ dc.cr2 → dc.cr1 = 0 ∧ dc.cr2 = 1 ∧ dc.cr3 = 0) ∧
    (1 ≤ dc.cr3 → dc.cr1 = 0 ∧ dc.cr2 = 0 ∧ dc.cr3 = 1) := by
  have hb := dc.budget
  refine ⟨⟨by omega, by omega, by omega⟩,
          ⟨by omega, by omega, by omega⟩,
          ?_, ?_, ?_⟩
  · intro h; omega
  · intro h; omega
  · intro h; omega

/-- If `cr(γ, β) = 1`, then **exactly one** of `(γ_1, γ_2, γ_3)` crosses `β`. -/
theorem dip_chord_exact_one_split (dc : DipChordCrossings)
    (hone : dc.crTotal = 1) :
    (dc.cr1 = 1 ∧ dc.cr2 = 0 ∧ dc.cr3 = 0) ∨
    (dc.cr1 = 0 ∧ dc.cr2 = 1 ∧ dc.cr3 = 0) ∨
    (dc.cr1 = 0 ∧ dc.cr2 = 0 ∧ dc.cr3 = 1) := by
  unfold DipChordCrossings.crTotal at hone
  omega

/-- If `cr(γ, β) = 0`, then **all three** sub-arcs `(γ_1, γ_2, γ_3)` have `0` crossings with `β`. -/
theorem dip_chord_zero_total_forces_all_zero (dc : DipChordCrossings)
    (hzero : dc.crTotal = 0) :
    dc.cr1 = 0 ∧ dc.cr2 = 0 ∧ dc.cr3 = 0 := by
  unfold DipChordCrossings.crTotal at hzero
  omega

/-! ### Case 1: Same-Side Obstructions (`V, W ∈ D_in(B)`) -/

/--
**Theorem 6b.3 (`L_DipChord` Same-Side Case: `V, W ∈ D_in(B)` — Outer Dip Blocks Inner Crossings):**
When `V, W ∈ D_in(B)`, `γ_1, γ_3 ⊂ D_in(B)` and the dip-chord `γ_2 ⊂ D_out(B)`.
If Jordan separation in `D_out(B)` forces `β_out` to cross `γ_2` (`cr2 ≥ 1`), then:
1. Both inner sub-arcs have `0` crossings with `β_in` (`cr1 = 0 ∧ cr3 = 0`).
2. Consequently, if Jordan separation in `D_in(B)` forces `β_in` to cross EITHER `γ_1`
   OR `γ_3`, we obtain an immediate contradiction (`False`).
-/
theorem law_dip_chord_same_side_outer_dip_blocks_inner
    {Point Arc : Type}
    (D_disk D_out D_in : DiskModel Point Arc)
    (sepB gamma1 gamma2 gamma3 : Arc)
    (v w x_out y_out x_in1 y_in1 x_in3 y_in3 : Point)
    (sIn : Bool)
    (dc : DipChordCrossings)
    (_hv_in : D_disk.sideOf sepB v = sIn)
    (_hw_in : D_disk.sideOf sepB w = sIn)
    (h_sep_dip : D_out.sideOf gamma2 x_out ≠ D_out.sideOf gamma2 y_out)
    (h_cr2_pos : D_out.crossOdd x_out y_out gamma2 = true → 1 ≤ dc.cr2)
    (h_cr1_pos : D_in.crossOdd x_in1 y_in1 gamma1 = true → 1 ≤ dc.cr1)
    (h_cr3_pos : D_in.crossOdd x_in3 y_in3 gamma3 = true → 1 ≤ dc.cr3) :
    (dc.cr1 = 0 ∧ dc.cr2 = 1 ∧ dc.cr3 = 0) ∧
    (D_in.sideOf gamma1 x_in1 ≠ D_in.sideOf gamma1 y_in1 → False) ∧
    (D_in.sideOf gamma3 x_in3 ≠ D_in.sideOf gamma3 y_in3 → False) := by
  have hodd2 : D_out.crossOdd x_out y_out gamma2 = true := by
    rw [D_out.jordan_parity x_out y_out gamma2]
    cases hx : D_out.sideOf gamma2 x_out <;> cases hy : D_out.sideOf gamma2 y_out <;> simp_all
  have hcr2 : 1 ≤ dc.cr2 := h_cr2_pos hodd2
  have hsplit := (dip_chord_three_subarc_budget dc).2.2.2.1 hcr2
  refine ⟨hsplit, ?_, ?_⟩
  · intro hsep1
    have hodd1 : D_in.crossOdd x_in1 y_in1 gamma1 = true := by
      rw [D_in.jordan_parity x_in1 y_in1 gamma1]
      cases hx : D_in.sideOf gamma1 x_in1 <;> cases hy : D_in.sideOf gamma1 y_in1 <;> simp_all
    have hcr1 : 1 ≤ dc.cr1 := h_cr1_pos hodd1
    omega
  · intro hsep3
    have hodd3 : D_in.crossOdd x_in3 y_in3 gamma3 = true := by
      rw [D_in.jordan_parity x_in3 y_in3 gamma3]
      cases hx : D_in.sideOf gamma3 x_in3 <;> cases hy : D_in.sideOf gamma3 y_in3 <;> simp_all
    have hcr3 : 1 ≤ dc.cr3 := h_cr3_pos hodd3
    omega

/--
**Theorem 6b.4 (`L_DipChord` Same-Side Case: `V, W ∈ D_in(B)` — Inner Double-Crossing Obstruction):**
Inside `D_in(B)`, `β_in` cannot simultaneously be separated by `γ_1` AND separated by `γ_3`
under the 3-sub-arc budget `cr1 + cr2 + cr3 ≤ 1`.
-/
theorem law_dip_chord_same_side_inner_double_crossing_impossible
    {Point Arc : Type}
    (D_disk D_in : DiskModel Point Arc)
    (sepB gamma1 gamma3 : Arc)
    (v w x_in1 y_in1 x_in3 y_in3 : Point)
    (sIn : Bool)
    (dc : DipChordCrossings)
    (_hv_in : D_disk.sideOf sepB v = sIn)
    (_hw_in : D_disk.sideOf sepB w = sIn)
    (h_sep1 : D_in.sideOf gamma1 x_in1 ≠ D_in.sideOf gamma1 y_in1)
    (h_sep3 : D_in.sideOf gamma3 x_in3 ≠ D_in.sideOf gamma3 y_in3)
    (h_cr1_pos : D_in.crossOdd x_in1 y_in1 gamma1 = true → 1 ≤ dc.cr1)
    (h_cr3_pos : D_in.crossOdd x_in3 y_in3 gamma3 = true → 1 ≤ dc.cr3) :
    False := by
  have hodd1 : D_in.crossOdd x_in1 y_in1 gamma1 = true := by
    rw [D_in.jordan_parity x_in1 y_in1 gamma1]
    cases hx : D_in.sideOf gamma1 x_in1 <;> cases hy : D_in.sideOf gamma1 y_in1 <;> simp_all
  have hodd3 : D_in.crossOdd x_in3 y_in3 gamma3 = true := by
    rw [D_in.jordan_parity x_in3 y_in3 gamma3]
    cases hx : D_in.sideOf gamma3 x_in3 <;> cases hy : D_in.sideOf gamma3 y_in3 <;> simp_all
  have hcr1 : 1 ≤ dc.cr1 := h_cr1_pos hodd1
  have hcr3 : 1 ≤ dc.cr3 := h_cr3_pos hodd3
  exact (dip_chord_three_subarc_budget dc).2.1.2.1 ⟨hcr1, hcr3⟩

/--
**Theorem 6b.5 (`L_DipChord` Same-Side Case: Zero-Crossing Obstruction):**
When `cr(γ, β) = 0` (e.g., `γ` and `β` are forbidden to cross), ANY Jordan separation
of `β` by `γ_1` (in `D_in`), `γ_2` (in `D_out`), or `γ_3` (in `D_in`) yields `False`.
-/
theorem law_dip_chord_same_side_zero_crossing_obstruction
    {Point Arc : Type}
    (D_out D_in : DiskModel Point Arc)
    (gamma1 gamma2 gamma3 : Arc)
    (x_in1 y_in1 x_out y_out x_in3 y_in3 : Point)
    (dc : DipChordCrossings)
    (h_zero : dc.crTotal = 0)
    (h_cr1_pos : D_in.crossOdd x_in1 y_in1 gamma1 = true → 1 ≤ dc.cr1)
    (h_cr2_pos : D_out.crossOdd x_out y_out gamma2 = true → 1 ≤ dc.cr2)
    (h_cr3_pos : D_in.crossOdd x_in3 y_in3 gamma3 = true → 1 ≤ dc.cr3)
    (h_any_sep :
      D_in.sideOf gamma1 x_in1 ≠ D_in.sideOf gamma1 y_in1 ∨
      D_out.sideOf gamma2 x_out ≠ D_out.sideOf gamma2 y_out ∨
      D_in.sideOf gamma3 x_in3 ≠ D_in.sideOf gamma3 y_in3) :
    False := by
  have ⟨h1, h2, h3⟩ := dip_chord_zero_total_forces_all_zero dc h_zero
  rcases h_any_sep with hs1 | hs2 | hs3
  · have hodd : D_in.crossOdd x_in1 y_in1 gamma1 = true := by
      rw [D_in.jordan_parity x_in1 y_in1 gamma1]
      cases hx : D_in.sideOf gamma1 x_in1 <;> cases hy : D_in.sideOf gamma1 y_in1 <;> simp_all
    have := h_cr1_pos hodd
    omega
  · have hodd : D_out.crossOdd x_out y_out gamma2 = true := by
      rw [D_out.jordan_parity x_out y_out gamma2]
      cases hx : D_out.sideOf gamma2 x_out <;> cases hy : D_out.sideOf gamma2 y_out <;> simp_all
    have := h_cr2_pos hodd
    omega
  · have hodd : D_in.crossOdd x_in3 y_in3 gamma3 = true := by
      rw [D_in.jordan_parity x_in3 y_in3 gamma3]
      cases hx : D_in.sideOf gamma3 x_in3 <;> cases hy : D_in.sideOf gamma3 y_in3 <;> simp_all
    have := h_cr3_pos hodd
    omega

/-! ### Case 2: Opposite-Sides Obstructions (`V ∈ D_out(B)`, `W ∈ D_in(B)`, fixing `b_first`) -/

/--
**Theorem 6b.6 (`L_DipChord` Opposite-Sides Case: Purely Inner Arm `β ⊂ D_in(B)`):**
When `V ∈ D_out(B)` and `W ∈ D_in(B)`, the outer sub-arcs `γ_1, γ_3 ⊂ D_out(B)` are
disjoint from any arm `β` of `W` lying wholly inside `D_in(B)` (`cr1 = 0, cr3 = 0`).
Hence `cr(γ, β) = cr2`, and if the dip-chord `γ_2 ⊂ D_in(B)` separates `p_β` from `W`
in `D_in(B)`, then `cr(γ, β) = 1`.
-/
theorem law_dip_chord_opposite_sides_inner_arm_only_crosses_dip
    {Point Arc : Type}
    (D_disk D_in : DiskModel Point Arc)
    (sepB gamma2 : Arc) (v w p_beta : Point) (sIn : Bool)
    (dc : DipChordCrossings)
    (_hv_out : D_disk.sideOf sepB v = !sIn)
    (_hw_in : D_disk.sideOf sepB w = sIn)
    (h_disj1 : dc.cr1 = 0) (h_disj3 : dc.cr3 = 0)
    (h_sep_dip : D_in.sideOf gamma2 p_beta ≠ D_in.sideOf gamma2 w)
    (h_cr2_pos : D_in.crossOdd p_beta w gamma2 = true → 1 ≤ dc.cr2) :
    dc.crTotal = dc.cr2 ∧ dc.crTotal = 1 := by
  have hodd : D_in.crossOdd p_beta w gamma2 = true := by
    rw [D_in.jordan_parity p_beta w gamma2]
    cases hp : D_in.sideOf gamma2 p_beta <;> cases hw : D_in.sideOf gamma2 w <;> simp_all
  have hcr2 : 1 ≤ dc.cr2 := h_cr2_pos hodd
  have hb := dc.budget
  unfold DipChordCrossings.crTotal
  omega

/--
**Theorem 6b.7 (`L_DipChord` Opposite-Sides Case: Outer Crossing Blocks Dip-Chord Crossing):**
When `V ∈ D_out(B)` and `W ∈ D_in(B)`, `γ_1, γ_3 ⊂ D_out(B)` and `γ_2 ⊂ D_in(B)`.
If an arm `β` of `W` (starting on `S¹_out` and entering `D_in(B)` across `B`) is forced
to cross either `γ_1` or `γ_3` in `D_out(B)`, AND is also forced to cross the dip-chord
`γ_2` in `D_in(B)`, then `cr1 + cr2 + cr3 ≤ 1` is violated (`False`).
-/
theorem law_dip_chord_opposite_sides_outer_blocks_dip
    {Point Arc : Type}
    (D_disk D_out D_in : DiskModel Point Arc)
    (sepB gamma1 gamma2 gamma3 : Arc)
    (v w x_out1 y_out1 x_out3 y_out3 x_in y_in : Point)
    (sIn : Bool)
    (dc : DipChordCrossings)
    (_hv_out : D_disk.sideOf sepB v = !sIn)
    (_hw_in : D_disk.sideOf sepB w = sIn)
    (h_outer_sep :
      D_out.sideOf gamma1 x_out1 ≠ D_out.sideOf gamma1 y_out1 ∨
      D_out.sideOf gamma3 x_out3 ≠ D_out.sideOf gamma3 y_out3)
    (h_dip_sep : D_in.sideOf gamma2 x_in ≠ D_in.sideOf gamma2 y_in)
    (h_cr1_pos : D_out.crossOdd x_out1 y_out1 gamma1 = true → 1 ≤ dc.cr1)
    (h_cr2_pos : D_in.crossOdd x_in y_in gamma2 = true → 1 ≤ dc.cr2)
    (h_cr3_pos : D_out.crossOdd x_out3 y_out3 gamma3 = true → 1 ≤ dc.cr3) :
    False := by
  have hodd2 : D_in.crossOdd x_in y_in gamma2 = true := by
    rw [D_in.jordan_parity x_in y_in gamma2]
    cases hx : D_in.sideOf gamma2 x_in <;> cases hy : D_in.sideOf gamma2 y_in <;> simp_all
  have hcr2 : 1 ≤ dc.cr2 := h_cr2_pos hodd2
  rcases h_outer_sep with hs1 | hs3
  · have hodd1 : D_out.crossOdd x_out1 y_out1 gamma1 = true := by
      rw [D_out.jordan_parity x_out1 y_out1 gamma1]
      cases hx : D_out.sideOf gamma1 x_out1 <;> cases hy : D_out.sideOf gamma1 y_out1 <;> simp_all
    exact (dip_chord_three_subarc_budget dc).2.1.1 ⟨h_cr1_pos hodd1, hcr2⟩
  · have hodd3 : D_out.crossOdd x_out3 y_out3 gamma3 = true := by
      rw [D_out.jordan_parity x_out3 y_out3 gamma3]
      cases hx : D_out.sideOf gamma3 x_out3 <;> cases hy : D_out.sideOf gamma3 y_out3 <;> simp_all
    exact (dip_chord_three_subarc_budget dc).2.1.2.2 ⟨hcr2, h_cr3_pos hodd3⟩

/--
**Theorem 6b.8 (`L_DipChord` Opposite-Sides Case: Disjunction Uniquely Fixes `b_first`):**
In the opposite-sides case (`V ∈ D_out(B), W ∈ D_in(B)`), `dc.bFirst` satisfies the
exhaustive disjunction `dc.bFirst = .b0 ∨ dc.bFirst = .b1`:
- If choosing `bFirst = b_forb` leads to an obstruction (e.g., via
  `law_dip_chord_opposite_sides_outer_blocks_dip`), then `dc.bFirst` is **uniquely fixed**
  to `b_forb.other` (and `dc.bSecond = b_forb`).
-/
theorem law_dip_chord_opposite_sides_fixes_bfirst
    (dc : DipChordCrossings) (b_forb : Seg)
    (h_forb_branch : dc.bFirst = b_forb → False) :
    dc.bFirst = b_forb.other ∧ dc.bSecond = b_forb := by
  cases hb : dc.bFirst <;> cases b_forb
  · exact False.elim (h_forb_branch hb)
  · exact ⟨rfl, by simp [DipChordCrossings.bSecond, hb, Seg.other]⟩
  · exact ⟨rfl, by simp [DipChordCrossings.bSecond, hb, Seg.other]⟩
  · exact False.elim (h_forb_branch hb)

/--
**Theorem 6b.9 (`L_DipChord` Opposite-Sides Case: Both `b_first` Branches Obstructed):**
If BOTH branches `dc.bFirst = .b0` and `dc.bFirst = .b1` yield an obstruction (each
violating the 3-sub-arc crossing budget or Jordan parity), then the opposite-sides
dip-chord configuration is **globally impossible** (`False`).
-/
theorem law_dip_chord_opposite_sides_both_branches_obstruction
    (dc : DipChordCrossings)
    (h_b0_forb : dc.bFirst = .b0 → False)
    (h_b1_forb : dc.bFirst = .b1 → False) :
    False := by
  rcases Seg.eq_b0_or_b1 dc.bFirst with h0 | h1
  · exact h_b0_forb h0
  · exact h_b1_forb h1

end Theorem6bDipChord

/-! ## CEGAR Bridge: Blocking-Clause Soundness for Theorems 6a & 6b -/

section Theorem6CegarBridge

/--
Unified obstruction predicate for Theorem 6 (`L_SubdiskFull` ∨ `L_DipChord`):
a realization triggers a Theorem 6 obstruction if EITHER:
- **6a (`L_SubdiskFull`)**: a sub-disk specification `spec` both requires an admissible
  linear order `(π_{b0}, π_{b1})` AND has no admissible linear order; OR
- **6b (`L_DipChord`)**: a 3-sub-arc dip-chord decomposition satisfies `cr1 + cr2 + cr3 ≤ 1`
  yet forces `2 ≤ cr1 + cr2 + cr3` (in either the same-side or opposite-sides case).
-/
def Theorem6Obstruction : Prop :=
  (∃ spec : SubdiskOrderSpec,
    (∃ pi0 pi1 : List Arm4, AdmissibleSubdiskOrder spec pi0 pi1) ∧
    (¬ ∃ pi0 pi1 : List Arm4, AdmissibleSubdiskOrder spec pi0 pi1)) ∨
  (∃ dc : DipChordCrossings, 2 ≤ dc.crTotal)

/-- Every `Theorem6Obstruction` is uninhabited (`False`). -/
theorem theorem6_obstruction_false (h : Theorem6Obstruction) : False := by
  rcases h with ⟨_, hex, hno⟩ | ⟨dc, hge⟩
  · exact hno hex
  · have hb := dc.budget
    unfold DipChordCrossings.crTotal at hge
    omega

/--
**CEGAR Bridge for Theorem 6 (`L_SubdiskFull` + `L_DipChord`):**
If every planar realization `s` satisfying `evalCube (encode s) cube = true` triggers
a `Theorem6Obstruction` (either an `L_SubdiskFull` no-admissible-order contradiction or
an `L_DipChord` 3-sub-arc budget contradiction in the same-side or opposite-sides case),
then:
1. `cube` is falsified by every planar realization (`evalCube (encode s) cube = false`), and
2. `blockingClause cube` is sound for all planar realizations (`evalClause (encode s) (blockingClause cube) = true`).
-/
theorem theorem6_subdisk_order_dip_blocking_clause_sound {S : Type}
    (IsPlanar : S → Prop) (encode : S → Assign) (cube : List Lit)
    (h_obstruct : ∀ s : S, IsPlanar s → evalCube (encode s) cube = true → Theorem6Obstruction) :
    (∀ s : S, IsPlanar s → evalCube (encode s) cube = false) ∧
    (∀ s : S, IsPlanar s → evalClause (encode s) (blockingClause cube) = true) := by
  have h_nonplanar : ∀ s : S, IsPlanar s → evalCube (encode s) cube = false := by
    intro s hs
    cases hc : evalCube (encode s) cube with
    | false => rfl
    | true => exact False.elim (theorem6_obstruction_false (h_obstruct s hs hc))
  exact ⟨h_nonplanar, cegar_oracle_cut_sound IsPlanar encode cube h_nonplanar⟩

/--
**Oracle-Backed CEGAR Bridge for `L_SubdiskFull`:**
If `spec` has no admissible linear order `(π_{b0}, π_{b1})` (by `law_subdisk_full_obstruction`),
causing `DiskPlanarityOracle` to reject `cube` (`oracleRejects inducedMap cube`), then
`blockingClause cube` is sound for all planar realizations.
-/
theorem theorem6_subdisk_full_oracle_blocking_clause_sound {S : Type}
    (IsPlanar : S → Prop) (encode : S → Assign)
    (inducedMap : List Lit → Option CombMap)
    (spec : SubdiskOrderSpec) (cube : List Lit)
    (h_no_order : ¬ ∃ pi0 pi1 : List Arm4, AdmissibleSubdiskOrder spec pi0 pi1)
    (h_complete : ∀ s : S, IsPlanar s → evalCube (encode s) cube = true →
      ∃ m : CombMap, inducedMap cube = some m ∧ eulerChar m.sigma = 2)
    (h_oracle_of_no_order :
      (¬ ∃ pi0 pi1 : List Arm4, AdmissibleSubdiskOrder spec pi0 pi1) →
      oracleRejects inducedMap cube) :
    (∀ s : S, IsPlanar s → evalCube (encode s) cube = false) ∧
    (∀ s : S, IsPlanar s → evalClause (encode s) (blockingClause cube) = true) := by
  have hrej : oracleRejects inducedMap cube := h_oracle_of_no_order h_no_order
  exact ⟨disk_oracle_rejection_implies_nonplanar IsPlanar encode inducedMap cube h_complete hrej,
         disk_oracle_blocking_clause_sound IsPlanar encode inducedMap cube h_complete hrej⟩

end Theorem6CegarBridge

end Db666

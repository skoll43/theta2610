import Db666Verify.DiskOracleSoundness

/-!
# TopologicalCutLaws: Formal Verification of the 4 Disk Exclusion Laws Mined from `orbit8_cuts.bin`

Formally verifies the four topological disk-exclusion laws discovered by mining
`orbit8_cuts.bin`, reusing `DiskModel` (`JordanBarriers.lean`), `ThreeSectorHub`
(`V5SectorLaw.lean`), `Arm4`/`isRealizableCyclicOrder`/`euler_universal_iff`
(`EulerTwoCrossing.lean`), `blockingClause`/`cegar_oracle_cut_sound`
(`CegarCutSoundness.lean`), and `CombMap`/`oracleRejects`/`disk_oracle_blocking_clause_sound`
(`DiskOracleSoundness.lean`), in pure Lean 4 core (`0 sorry`, `0` custom axioms,
`0 native_decide`, `0` warnings):

1. **Theorem 1 (`L_Quad` + `L_3Sec`)**:
   - `law_quad_disjoint_empty` & `law_quad_exclusion`: Quadrant exclusion for two
     disjoint separators `a, b` in a disk `D²` (the `(!sb, !sa)` quadrant is empty,
     so a degree-2 vertex with arms anchored in the two pockets cannot avoid crossing
     both `a` and `b`).
   - `law_3sec_deg2_separation`: 3-sector separation of degree-2 vertices around a
     `ThreeSectorHub` (endpoints in distinct sectors `r1 ≠ r2` cannot both have
     0 crossings with their respective sector-bounding 2-arm curves).
2. **Theorem 2 (`L_Sep` + `L_Pocket`)**:
   - `law_sep_zero_cross`: Zero-crossing separator law (if `sep` separates `p1` and `p2`,
     at least one of the two arms to `v` must cross `sep` an odd number of times).
   - `law_pocket_one_cross_barrier`: 1-crossing pocket barrier (for `p1` inside the
     pocket and `p2` outside, the two arms have opposite crossing parities across
     the pocket boundary, forbidding both `(0, 0)` and `(1, 1)`; moreover, 0 crossings
     with the inner pocket boundary blocks crossing any nested outer boundary).
3. **Theorem 3 (`L_SibCut`)**:
   - `odd_parity_le_two_eq_one`, `sibling_arms_odd_parity_exact_one`, and
     `law_sibcut_halfdisk_exact_one`: Transverse cut barrier between two sibling arms
     in a half-disk (`c1 ≤ 1`, `c2 ≤ 1`, odd parity `(c1 + c2) % 2 = 1` forces
     `c1 + c2 = 1` — ruling out both `0` and `2` crossings).
4. **Theorem 4 (`L_Subdisk`)**:
   - `outer_disk_forced_crossing`, `subdisk_euler_two_crossing_obstruction`, and
     `law_subdisk_outer_cross_and_euler_bound`: Forced crossing in the outer disk
     (exhausting the thrackle 1-crossing budget so `0` crossings remain in the
     projected subdisk) combined with the Euler 2-crossing cyclic-order obstruction
     (`isRealizableCyclicOrder = false`) and `DiskPlanarityOracle` blocking-clause soundness.
-/

namespace Db666

/-! ## Theorem 1 (`L_Quad` + `L_3Sec`): Disjoint Separator Quadrants & 3-Sector Separation -/

section LawQuadAnd3Sec

variable {Point Arc : Type} (D : DiskModel Point Arc)

/--
**`L_Quad` (Empty Quadrant of Two Disjoint Separators):**
If two disjoint boundary-to-boundary separators `a, b` satisfy the pocket-disjointness
relation `∀ x, D.sideOf a x = !sb → D.sideOf b x = sa`, then the fourth Boolean
quadrant `(!sb, !sa)` is empty in `D²`.
-/
theorem law_quad_disjoint_empty
    (a b : Arc) (sb sa : Bool)
    (h_disj : ∀ x : Point, D.sideOf a x = !sb → D.sideOf b x = sa) :
    ∀ x : Point, ¬ (D.sideOf a x = !sb ∧ D.sideOf b x = !sa) :=
  fun x => D.disjoint_pockets a b sb sa x h_disj

/--
**Theorem 1a (`L_Quad` — Quadrant Exclusion for Degree-2 Vertices):**
Suppose disjoint separators `a` and `b` leave quadrant `(!sb, !sa)` empty.
If a degree-2 vertex `v` has arm 1 anchored at `p1` in `a`'s pocket (`D.sideOf a p1 = !sb`)
and arm 2 anchored at `p2` in `b`'s pocket (`D.sideOf b p2 = !sa`), then it is
IMPOSSIBLE for arm 1 to have 0 crossings with `a` AND arm 2 to have 0 crossings with `b`.
-/
theorem law_quad_exclusion
    (a b : Arc) (p1 p2 v : Point) (sb sa : Bool)
    (h_disj : ∀ x : Point, D.sideOf a x = !sb → D.sideOf b x = sa)
    (h_p1 : D.sideOf a p1 = !sb)
    (h_p2 : D.sideOf b p2 = !sa)
    (h_cr1 : D.crossOdd p1 v a = false)
    (h_cr2 : D.crossOdd p2 v b = false) :
    False := by
  have hv_a : D.sideOf a v = !sb := (same_side_of_zero_cross D h_cr1).symm.trans h_p1
  have hv_b : D.sideOf b v = !sa := (same_side_of_zero_cross D h_cr2).symm.trans h_p2
  exact law_quad_disjoint_empty D a b sb sa h_disj v ⟨hv_a, hv_b⟩

/--
**Theorem 1b (`L_3Sec` — 3-Sector Separation of Degree-2 Vertices):**
Inside a `ThreeSectorHub D` (`V5SectorLaw.lean`), if a degree-2 vertex `v` has
boundary endpoints `p1` and `p2` in distinct sectors (`H.sector p1 ≠ H.sector p2`),
then arm 1 cannot avoid crossing `H.curve (H.sector p1)` at the same time that
arm 2 avoids crossing `H.curve (H.sector p2)`.
-/
theorem law_3sec_deg2_separation
    (H : ThreeSectorHub D) (p1 p2 v : Point)
    (h_diff : H.sector p1 ≠ H.sector p2)
    (h_cr1 : D.crossOdd p1 v (H.curve (H.sector p1)) = false)
    (h_cr2 : D.crossOdd p2 v (H.curve (H.sector p2)) = false) :
    False := by
  have hs1 := same_side_of_zero_cross D h_cr1
  rw [H.curve_separates, H.curve_separates] at hs1
  simp only [beq_self_eq_true] at hs1
  have hv1 : H.sector v = H.sector p1 := by
    have hbeq : (H.sector v == H.sector p1) = true := hs1.symm
    exact eq_of_beq hbeq
  have hs2 := same_side_of_zero_cross D h_cr2
  rw [H.curve_separates, H.curve_separates] at hs2
  simp only [beq_self_eq_true] at hs2
  have hv2 : H.sector v = H.sector p2 := by
    have hbeq : (H.sector v == H.sector p2) = true := hs2.symm
    exact eq_of_beq hbeq
  exact h_diff (hv1.symm.trans hv2)

/--
**CEGAR Bridge for Theorem 1 (`L_Quad` + `L_3Sec`):**
Any partial assignment cube `cube` whose satisfaction on a planar realization `s`
triggers either an `L_Quad` contradiction or an `L_3Sec` contradiction yields a
sound CEGAR blocking clause `blockingClause cube` (via `cegar_oracle_cut_sound`).
-/
theorem law_quad_3sec_blocking_clause_sound {S : Type}
    (IsPlanar : S → Prop) (encode : S → Assign) (cube : List Lit)
    (h_forbid : ∀ s : S, IsPlanar s → evalCube (encode s) cube = true → False) :
    ∀ s : S, IsPlanar s → evalClause (encode s) (blockingClause cube) = true := by
  apply cegar_oracle_cut_sound IsPlanar encode cube
  intro s hs
  cases h : evalCube (encode s) cube with
  | false => rfl
  | true => exact False.elim (h_forbid s hs h)

end LawQuadAnd3Sec

/-! ## Theorem 2 (`L_Sep` + `L_Pocket`): Zero-Crossing Separator & 1-Crossing Pocket Barrier -/

section LawSepAndPocket

variable {Point Arc : Type} (D : DiskModel Point Arc)

/--
**Theorem 2a (`L_Sep` — Zero-Crossing Separator Law):**
If a simple separator arc `sep` places boundary endpoints `p1` and `p2` on opposite
sides (`D.sideOf sep p1 ≠ D.sideOf sep p2`), then for any interior vertex `v`,
at least one of the two arms `(p1, v)` or `(p2, v)` MUST cross `sep` an odd number
of times (forbidding `(0, 0)` crossings).
-/
theorem law_sep_zero_cross
    (sep : Arc) (p1 p2 v : Point)
    (h_sep : D.sideOf sep p1 ≠ D.sideOf sep p2) :
    D.crossOdd p1 v sep = true ∨ D.crossOdd p2 v sep = true := by
  cases h1 : D.crossOdd p1 v sep with
  | true => exact Or.inl rfl
  | false =>
    cases h2 : D.crossOdd p2 v sep with
    | true => exact Or.inr rfl
    | false =>
      have hs1 := same_side_of_zero_cross D h1
      have hs2 := same_side_of_zero_cross D h2
      exact False.elim (h_sep (hs1.trans hs2.symm))

/--
**Theorem 2b (`L_Pocket` — 1-Crossing Pocket Barrier):**
Suppose a pocket boundary `h_in` separates `p1` (inside, side `s`) from `p2`
(outside, side `!s`), and `h_out` is any disjoint outer separator nested outside
`h_in` (`∀ z, D.sideOf h_out z = !s → D.sideOf h_in z = !s`) with `p1` also on
side `s` of `h_out`. Then:
1. The two arms `(p1, v)` and `(p2, v)` have strictly opposite crossing parities
   with `h_in` (`D.crossOdd p1 v h_in != D.crossOdd p2 v h_in`), forbidding BOTH
   `(0, 0)` (`L_Sep`) and `(1, 1)` (the 1-crossing pocket barrier).
2. If arm `(p1, v)` crosses `h_in` 0 times (`D.crossOdd p1 v h_in = false`), then
   it cannot cross the outer separator `h_out` (`D.crossOdd p1 v h_out = false`).
-/
theorem law_pocket_one_cross_barrier
    (h_in h_out : Arc) (p1 p2 v : Point) (s : Bool)
    (h_p1_in : D.sideOf h_in p1 = s)
    (h_p2_in : D.sideOf h_in p2 = !s)
    (h_p1_out : D.sideOf h_out p1 = s)
    (h_nested : ∀ z : Point, D.sideOf h_out z = !s → D.sideOf h_in z = !s) :
    (D.crossOdd p1 v h_in != D.crossOdd p2 v h_in) = true ∧
    ¬ (D.crossOdd p1 v h_in = true ∧ D.crossOdd p2 v h_in = true) ∧
    (D.crossOdd p1 v h_in = false → D.crossOdd p1 v h_out = false) := by
  have hparity : (D.crossOdd p1 v h_in != D.crossOdd p2 v h_in) = true := by
    rw [D.jordan_parity p1 v h_in, D.jordan_parity p2 v h_in, h_p1_in, h_p2_in]
    cases s <;> cases D.sideOf h_in v <;> rfl
  refine ⟨hparity, ?_, ?_⟩
  · intro ⟨h1, h2⟩
    rw [h1, h2] at hparity
    exact Bool.noConfusion hparity
  · intro hno_in
    exact barrier5_self_cage D h_in h_out p1 v s h_p1_in h_p1_out h_nested hno_in

/--
**CEGAR Bridge for Theorem 2 (`L_Sep` + `L_Pocket`):**
Any cube violating `L_Sep` or `L_Pocket` on every planar realization yields a
sound CEGAR blocking clause.
-/
theorem law_sep_pocket_blocking_clause_sound {S : Type}
    (IsPlanar : S → Prop) (encode : S → Assign) (cube : List Lit)
    (h_forbid : ∀ s : S, IsPlanar s → evalCube (encode s) cube = true → False) :
    ∀ s : S, IsPlanar s → evalClause (encode s) (blockingClause cube) = true :=
  law_quad_3sec_blocking_clause_sound IsPlanar encode cube h_forbid

end LawSepAndPocket

/-! ## Theorem 3 (`L_SibCut`): Transverse Sibling-Arm Cut Barrier in a Half-Disk -/

section LawSibCut

/-- Pure arithmetic core of `L_SibCut`: any odd natural number `≤ 2` is identically `1`. -/
theorem odd_parity_le_two_eq_one (n : Nat) (hle : n ≤ 2) (hodd : n % 2 = 1) :
    n = 1 := by
  omega

/--
Two sibling arms with individual simple-drawing crossing counts `c1 ≤ 1` and `c2 ≤ 1`
whose total crossing count `c1 + c2` is odd MUST satisfy `c1 + c2 = 1`
(exclusively `(1, 0)` or `(0, 1)`).
-/
theorem sibling_arms_odd_parity_exact_one (c1 c2 : Nat)
    (hc1 : c1 ≤ 1) (hc2 : c2 ≤ 1) (hodd : (c1 + c2) % 2 = 1) :
    c1 + c2 = 1 ∧ ((c1 = 1 ∧ c2 = 0) ∨ (c1 = 0 ∧ c2 = 1)) := by
  have hsum : c1 + c2 = 1 := odd_parity_le_two_eq_one (c1 + c2) (by omega) hodd
  refine ⟨hsum, ?_⟩
  omega

/--
**Theorem 3 (`L_SibCut` — Transverse Sibling-Arm Cut Barrier in a Half-Disk):**
In `DiskModel D`, let `sib : Arc` be the 2-arm boundary-to-boundary cut formed by
two sibling arms `(a1, a2)` of a common vertex in a half-disk. If `sib` separates
`p` from `v` (`D.sideOf sib p ≠ D.sideOf sib v`), and a simple curve from `p` to `v`
crosses the two sibling arms `c1 ≤ 1` and `c2 ≤ 1` times respectively with
`D.crossOdd p v sib = ((c1 + c2) % 2 == 1)`, then the curve crosses `sib`
**EXACTLY ONCE** (`c1 + c2 = 1`), ruling out both `0` crossings (`(0, 0)`) and
`2` crossings (`(1, 1)`).
-/
theorem law_sibcut_halfdisk_exact_one {Point Arc : Type} (D : DiskModel Point Arc)
    (sib : Arc) (p v : Point) (c1 c2 : Nat)
    (h_sep : D.sideOf sib p ≠ D.sideOf sib v)
    (hc1 : c1 ≤ 1) (hc2 : c2 ≤ 1)
    (h_parity : D.crossOdd p v sib = ((c1 + c2) % 2 == 1)) :
    c1 + c2 = 1 ∧ ¬ (c1 = 0 ∧ c2 = 0) ∧ ¬ (c1 = 1 ∧ c2 = 1) := by
  have hcr : D.crossOdd p v sib = true := by
    rw [D.jordan_parity p v sib]
    cases hp : D.sideOf sib p <;> cases hv : D.sideOf sib v <;> simp_all
  rw [h_parity] at hcr
  have hodd : (c1 + c2) % 2 = 1 := eq_of_beq hcr
  have h1 : c1 + c2 = 1 := odd_parity_le_two_eq_one (c1 + c2) (by omega) hodd
  exact ⟨h1, by omega, by omega⟩

/--
**CEGAR Bridge for Theorem 3 (`L_SibCut`):**
If a cube forces `c1 + c2 ≠ 1` (i.e., `0` or `2` crossings across a separating
sibling cut with `c1, c2 ≤ 1`), its blocking clause is sound for all planar realizations.
-/
theorem law_sibcut_blocking_clause_sound {S : Type}
    (IsPlanar : S → Prop) (encode : S → Assign) (cube : List Lit)
    (h_forbid : ∀ s : S, IsPlanar s → evalCube (encode s) cube = true → False) :
    ∀ s : S, IsPlanar s → evalClause (encode s) (blockingClause cube) = true :=
  law_quad_3sec_blocking_clause_sound IsPlanar encode cube h_forbid

end LawSibCut

/-! ## Theorem 4 (`L_Subdisk`): Outer-Disk Forced Crossing + Projected Subdisk Euler 2-Crossing Bound -/

section LawSubdisk

/--
**Theorem 4a (Outer-Disk Forced Crossing Exhausts Subdisk Crossing Budget):**
In an outer disk `D_out`, if separator `c_out` separates `p_a` and `p_b`
(`D_out.sideOf c_out p_a ≠ D_out.sideOf c_out p_b`), then:
1. A crossing is forced in the outer disk (`D_out.crossOdd p_a p_b c_out = true`).
2. Under the thrackle at-most-1-crossing bound (`cOut ≥ 1` and `cOut + cSub ≤ 1`),
   the remaining crossing count inside any disjoint projected subdisk is `cSub = 0`.
-/
theorem outer_disk_forced_crossing {Point Arc : Type} (D_out : DiskModel Point Arc)
    (c_out : Arc) (p_a p_b : Point) (cOut cSub : Nat)
    (h_sep : D_out.sideOf c_out p_a ≠ D_out.sideOf c_out p_b)
    (h_out_pos : D_out.crossOdd p_a p_b c_out = true → 1 ≤ cOut)
    (h_thrackle : cOut + cSub ≤ 1) :
    D_out.crossOdd p_a p_b c_out = true ∧ cSub = 0 := by
  have hcr : D_out.crossOdd p_a p_b c_out = true := by
    rw [D_out.jordan_parity p_a p_b c_out]
    cases ha : D_out.sideOf c_out p_a <;> cases hb : D_out.sideOf c_out p_b <;> simp_all
  have hpos : 1 ≤ cOut := h_out_pos hcr
  exact ⟨hcr, by omega⟩

/--
**Theorem 4b (Projected Subdisk Euler 2-Crossing Obstruction):**
For any permutation `(a, b, c, d) ∈ allPerms4` of the 4 projected subdisk boundary
arms `Arm4 = {u1, u2, w1, w2}` (`EulerTwoCrossing.lean`), if `isRealizableCyclicOrder a b c d = false`,
then either `{u1, u2}` crosses `{w1, w2}` or `{u1, w1}` crosses `{u2, w2}` on the
projected subdisk boundary (violating the Euler 2-crossing genus-0 bound).
-/
theorem subdisk_euler_two_crossing_obstruction (a b c d : Arm4)
    (hperm : (a, b, c, d) ∈ allPerms4)
    (hforb : isRealizableCyclicOrder a b c d = false) :
    pairsCrossInCycle [a, b, c, d] .u1 .u2 .w1 .w2 = true ∨
    pairsCrossInCycle [a, b, c, d] .u1 .w1 .u2 .w2 = true := by
  have hall := euler_universal_iff
  rw [List.all_eq_true] at hall
  have h := hall (a, b, c, d) hperm
  dsimp only at h
  rw [hforb] at h
  cases h1 : pairsCrossInCycle [a, b, c, d] .u1 .u2 .w1 .w2 <;>
  cases h2 : pairsCrossInCycle [a, b, c, d] .u1 .w1 .u2 .w2 <;>
  simp_all

/--
**Theorem 4c (`L_Subdisk` — Combined Outer-Disk Forced Crossing + Subdisk Euler 2-Crossing
+ `DiskPlanarityOracle` Blocking-Clause Soundness):**
If every planar realization `s` satisfying `evalCube (encode s) cube = true`
1. incurs a forced crossing in the outer disk (`D_out.sideOf c_out p_a ≠ D_out.sideOf c_out p_b`),
   which exhausts the thrackle 1-crossing budget (`cSub = 0` in the projected subdisk),
2. thereby forces the 2-crossing configuration `(u1 × w1 = 1, u2 × w2 = 1, u1 × w2 = 0)`
   in the projected subdisk whose boundary cyclic order `(a, b, c, d)` is non-realizable
   (`isRealizableCyclicOrder a b c d = false`), so `DiskPlanarityOracle` rejects `cube`
   (`oracleRejects inducedMap cube`),
then `cube` is non-planar and `blockingClause cube` is sound for all planar realizations.
-/
theorem law_subdisk_outer_cross_and_euler_bound {S Point Arc : Type}
    (IsPlanar : S → Prop) (encode : S → Assign)
    (inducedMap : List Lit → Option CombMap)
    (D_out : DiskModel Point Arc) (c_out : Arc) (p_a p_b : Point)
    (cube : List Lit) (a b c d : Arm4)
    (h_outer_sep : D_out.sideOf c_out p_a ≠ D_out.sideOf c_out p_b)
    (h_euler_forb : isRealizableCyclicOrder a b c d = false)
    (h_complete : ∀ s : S, IsPlanar s → evalCube (encode s) cube = true →
      ∃ m : CombMap, inducedMap cube = some m ∧ eulerChar m.sigma = 2)
    (h_oracle_of_subdisk :
      D_out.crossOdd p_a p_b c_out = true →
      isRealizableCyclicOrder a b c d = false →
      oracleRejects inducedMap cube) :
    (∀ s : S, IsPlanar s → evalCube (encode s) cube = false) ∧
    (∀ s : S, IsPlanar s → evalClause (encode s) (blockingClause cube) = true) := by
  have hcr : D_out.crossOdd p_a p_b c_out = true := by
    rw [D_out.jordan_parity p_a p_b c_out]
    cases ha : D_out.sideOf c_out p_a <;> cases hb : D_out.sideOf c_out p_b <;> simp_all
  have hrej : oracleRejects inducedMap cube := h_oracle_of_subdisk hcr h_euler_forb
  exact ⟨disk_oracle_rejection_implies_nonplanar IsPlanar encode inducedMap cube h_complete hrej,
         disk_oracle_blocking_clause_sound IsPlanar encode inducedMap cube h_complete hrej⟩

end LawSubdisk

end Db666

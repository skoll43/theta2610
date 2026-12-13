import Db666Verify.GlobalTheorem

/-!
# GlobalDb666CubeCover: Kernel-Verified 33-Leaf Tautology Cover & Global LRAT Composition for DB(6,6,6)

Formalizes the exact 33-leaf cube-and-conquer partition from `db666_global_100pct_manifest.json`
for the global DB(6,6,6) refutation CNF (`(K) + D2(chord-only) + SymBreak(sgn, order 16) + R-III sink`,
`p cnf 82977 363610`, SHA-256 `40fdd238e60d32f9...`) in pure Lean 4 core
(`0 sorry`, `0` custom axioms, `0 native_decide`, `0` warnings):

1. **Exact 33-Cube Partition (`db666GlobalCubes33`)** & base CNF metadata constants.
2. **Pure Boolean Shannon Tautology-Cover Checker (`checkTautCover`)** with induction-on-fuel
   soundness proof (`checkTautCover_sound`).
3. **Kernel-Verified Partition Certificates (`by decide`, zero `native_decide`)**:
   - `db666_33_cubes_count`: `db666GlobalCubes33.length = 33`.
   - `db666_33_cubes_tautology_cover`: every assignment `a : Assign` satisfies at least one cube.
   - `db666_33_cubes_pairwise_disjoint` + `pairwiseDisjointCubes_sound`: no assignment satisfies
     two distinct cubes.
4. **Global LRAT Composition (`db666_33_cubes_global_unsat_from_lrat`)**:
   Composes `db666_33_cubes_tautology_cover`, `checkLratProof_sound`, and `dbEval_append` to
   deduce `∀ a : Assign, dbEval a baseDB = false` from 33 verified per-cube LRAT proofs.
-/

namespace Db666

/-! ## 1. Base CNF Metadata & Exact 33-Leaf Cube Partition -/

/-- Number of propositional variables in the global DB(6,6,6) base CNF (`p cnf 82977 363610`). -/
def db666BaseCnfVars : Nat := 82977

/-- Number of clauses in the global DB(6,6,6) base CNF (`p cnf 82977 363610`). -/
def db666BaseCnfClauses : Nat := 363610

/-- SHA-256 digest of the global DB(6,6,6) base CNF (`db666_global_100pct_manifest.json`). -/
def db666BaseCnfSha256 : String :=
  "40fdd238e60d32f9e0ffc639cdc68de7e4f3934e475787900e336eb990d15d47"

/-- Positive literal constructor for `Db666.Lit`. -/
def posLit (v : Nat) : Lit := ⟨v, true⟩

/-- Negative literal constructor for `Db666.Lit`. -/
def negLit (v : Nat) : Lit := ⟨v, false⟩

/-- Exact 33 cube literal lists from `db666_global_100pct_manifest.json`. -/
def db666GlobalCubes33 : List (List Lit) :=
  [ --  0: core1_part_a / +++
    [posLit 96, posLit 90, posLit 1932]
  , --  1: core1_part_a / ++-
    [posLit 96, posLit 90, negLit 1932]
  , --  2: core1_part_a / +-
    [posLit 96, negLit 90]
  , --  3: core1_part_a / -+-
    [negLit 96, posLit 90, negLit 1932]
  , --  4: core1_part_a / -+++
    [negLit 96, posLit 90, posLit 1932, posLit 117]
  , --  5: core1_part_a / -++-
    [negLit 96, posLit 90, posLit 1932, negLit 117]
  , --  6: core1_part_b / --+_p89_p97
    [negLit 96, negLit 90, posLit 117, posLit 89, posLit 97]
  , --  7: core1_part_b / --+_p89_m97_m88
    [negLit 96, negLit 90, posLit 117, posLit 89, negLit 97, negLit 88]
  , --  8: core1_part_b / --+_p89_m97_p88_p80
    [negLit 96, negLit 90, posLit 117, posLit 89, negLit 97, posLit 88, posLit 80]
  , --  9: core1_part_b / --+_m89_m88
    [negLit 96, negLit 90, posLit 117, negLit 89, negLit 88]
  , -- 10: core1_part_b / --+_m89_p88_p97
    [negLit 96, negLit 90, posLit 117, negLit 89, posLit 88, posLit 97]
  , -- 11: core1_part_b / --+_m89_p88_m97_p80
    [negLit 96, negLit 90, posLit 117, negLit 89, posLit 88, negLit 97, posLit 80]
  , -- 12: core1_part_b / --+_m89_p88_m97_m80_m105
    [negLit 96, negLit 90, posLit 117, negLit 89, posLit 88, negLit 97, negLit 80, negLit 105]
  , -- 13: core1_part_b / --+_p89_m97_p88_m80_p98
    [negLit 96, negLit 90, posLit 117, posLit 89, negLit 97, posLit 88, negLit 80, posLit 98]
  , -- 14: core1_part_b / --+_p89_m97_p88_m80_m98_p104
    [negLit 96, negLit 90, posLit 117, posLit 89, negLit 97, posLit 88, negLit 80, negLit 98, posLit 104]
  , -- 15: core1_part_b / --+_p89_m97_p88_m80_m98_m104_p81
    [negLit 96, negLit 90, posLit 117, posLit 89, negLit 97, posLit 88, negLit 80, negLit 98, negLit 104, posLit 81]
  , -- 16: core1_part_b / --+_p89_m97_p88_m80_m98_m104_m81_p111
    [negLit 96, negLit 90, posLit 117, posLit 89, negLit 97, posLit 88, negLit 80, negLit 98, negLit 104, negLit 81, posLit 111]
  , -- 17: core1_part_b / --+_m89_p88_m97_m80_p105
    [negLit 96, negLit 90, posLit 117, negLit 89, posLit 88, negLit 97, negLit 80, posLit 105]
  , -- 18: core1_final / --+_p89_m97_p88_m80_m98_m104_m81_m111
    [negLit 96, negLit 90, posLit 117, posLit 89, negLit 97, posLit 88, negLit 80, negLit 98, negLit 104, negLit 81, negLit 111]
  , -- 19: core2 / pppp
    [negLit 96, negLit 90, negLit 117, posLit 87, posLit 95, posLit 82, posLit 89]
  , -- 20: core2 / pppmm
    [negLit 96, negLit 90, negLit 117, posLit 87, posLit 95, posLit 82, negLit 89, negLit 111]
  , -- 21: core2 / ppm
    [negLit 96, negLit 90, negLit 117, posLit 87, posLit 95, negLit 82]
  , -- 22: core2 / pmpp
    [negLit 96, negLit 90, negLit 117, posLit 87, negLit 95, posLit 82, posLit 89]
  , -- 23: core2 / pmpmp
    [negLit 96, negLit 90, negLit 117, posLit 87, negLit 95, posLit 82, negLit 89, posLit 111]
  , -- 24: core2 / pmpmm
    [negLit 96, negLit 90, negLit 117, posLit 87, negLit 95, posLit 82, negLit 89, negLit 111]
  , -- 25: core2 / pmm
    [negLit 96, negLit 90, negLit 117, posLit 87, negLit 95, negLit 82]
  , -- 26: core2 / mppp
    [negLit 96, negLit 90, negLit 117, negLit 87, posLit 122, posLit 116, posLit 82]
  , -- 27: core2 / mppm
    [negLit 96, negLit 90, negLit 117, negLit 87, posLit 122, posLit 116, negLit 82]
  , -- 28: core2 / mpm
    [negLit 96, negLit 90, negLit 117, negLit 87, posLit 122, negLit 116]
  , -- 29: core2 / mm
    [negLit 96, negLit 90, negLit 117, negLit 87, negLit 122]
  , -- 30: core2 / pppmppp
    [negLit 96, negLit 90, negLit 117, posLit 87, posLit 95, posLit 82, negLit 89, posLit 111, posLit 105, posLit 80]
  , -- 31: core2 / pppmppm
    [negLit 96, negLit 90, negLit 117, posLit 87, posLit 95, posLit 82, negLit 89, posLit 111, posLit 105, negLit 80]
  , -- 32: core2 / pppmpm
    [negLit 96, negLit 90, negLit 117, posLit 87, posLit 95, posLit 82, negLit 89, posLit 111, negLit 105]
  ]

/-- Exact leaf count of the 33-cube partition. -/
theorem db666_33_cubes_count : db666GlobalCubes33.length = 33 := rfl

/-! ## 2. Cube Semantics & Unit-Clause Database Encoding -/

/-- A cube (conjunction of literals) is satisfied by assignment `a` iff every literal evaluates to `true`. -/
def cubeSat (a : Assign) (c : List Lit) : Bool :=
  c.all (Lit.eval a)

/-- Encode a cube `c` as 1-based unit clauses starting at `startId`. -/
def cubeUnitClausesFrom (startId : Nat) : List Lit → ClauseDB
  | [] => []
  | l :: rest => (startId, [l]) :: cubeUnitClausesFrom (startId + 1) rest

/-- Encode a cube `c` as 1-based unit clauses appended after `db666BaseCnfClauses`. -/
def cubeUnitClauses (c : List Lit) : ClauseDB :=
  cubeUnitClausesFrom (db666BaseCnfClauses + 1) c

theorem dbEval_cubeUnitClausesFrom (a : Assign) (startId : Nat) (c : List Lit) :
    dbEval a (cubeUnitClausesFrom startId c) = cubeSat a c := by
  induction c generalizing startId with
  | nil => rfl
  | cons l rest ih =>
    simp only [cubeUnitClausesFrom, dbEval, cubeSat, List.all_cons, Clause.eval,
      List.any_cons, List.any_nil, Bool.or_false]
    change (l.eval a && dbEval a (cubeUnitClausesFrom (startId + 1) rest)) =
      (l.eval a && cubeSat a rest)
    rw [ih (startId + 1)]

theorem dbEval_cubeUnitClauses (a : Assign) (c : List Lit) :
    dbEval a (cubeUnitClauses c) = cubeSat a c :=
  dbEval_cubeUnitClausesFrom a (db666BaseCnfClauses + 1) c

/-! ## 3. Pure Boolean Shannon Tautology-Cover Checker & Soundness -/

/-- Restrict a single cube under `var = val`:
    returns `none` if the cube contains a falsified literal on `var`,
    and otherwise `some c'` with all satisfied literals on `var` removed. -/
def restrictCube (v : Nat) (val : Bool) : List Lit → Option (List Lit)
  | [] => some []
  | l :: rest =>
    if l.var == v then
      if l.pol == val then restrictCube v val rest else none
    else
      match restrictCube v val rest with
      | none => none
      | some rest' => some (l :: rest')

/-- Restrict a list of cubes under `var = val`. -/
def restrictCubes (v : Nat) (val : Bool) (cubes : List (List Lit)) : List (List Lit) :=
  cubes.filterMap (restrictCube v val)

/-- Pick a branching variable appearing in the first non-empty cube. -/
def pickBranchVar : List (List Lit) → Option Nat
  | [] => none
  | [] :: rest => pickBranchVar rest
  | (l :: _) :: _ => some l.var

/-- Pure Boolean Shannon expansion tautology-cover checker over a DNF of cubes. -/
def checkTautCover : Nat → List (List Lit) → Bool
  | 0, cubes => cubes.any List.isEmpty
  | n + 1, cubes =>
    if cubes.any List.isEmpty then true
    else
      match pickBranchVar cubes with
      | none => false
      | some v =>
        checkTautCover n (restrictCubes v true cubes) &&
        checkTautCover n (restrictCubes v false cubes)

theorem restrictCube_sound (v : Nat) (a : Assign) (c c' : List Lit)
    (hres : restrictCube v (a v) c = some c')
    (hsat : cubeSat a c' = true) :
    cubeSat a c = true := by
  induction c generalizing c' with
  | nil => rfl
  | cons l rest ih =>
    unfold restrictCube at hres
    split at hres
    · rename_i hv
      split at hres
      · rename_i hp
        have hvar : l.var = v := eq_of_beq hv
        have hpol : l.pol = a v := eq_of_beq hp
        have hl : l.eval a = true := by
          simp [Lit.eval, hvar, hpol]
        simp only [cubeSat, List.all_cons, Bool.and_eq_true]
        exact ⟨hl, ih c' hres hsat⟩
      · simp at hres
    · cases hr : restrictCube v (a v) rest with
      | none =>
        rw [hr] at hres
        simp at hres
      | some rest' =>
        rw [hr] at hres
        have hc' : l :: rest' = c' := Option.some.inj hres
        subst hc'
        simp only [cubeSat, List.all_cons, Bool.and_eq_true] at hsat ⊢
        exact ⟨hsat.1, ih rest' hr hsat.2⟩

theorem exists_empty_cube_sat (cubes : List (List Lit)) (h : cubes.any List.isEmpty = true)
    (a : Assign) : ∃ c ∈ cubes, cubeSat a c = true := by
  simp only [List.any_eq_true] at h
  obtain ⟨c, hc_mem, hc_emp⟩ := h
  cases c with
  | nil => exact ⟨[], hc_mem, rfl⟩
  | cons _ _ => exact Bool.noConfusion hc_emp

/--
**Theorem 1 (`checkTautCover_sound`):**
If `checkTautCover fuel cubes = true`, then every Boolean assignment `a : Assign`
satisfies at least one cube `c ∈ cubes`.
-/
theorem checkTautCover_sound (fuel : Nat) (cubes : List (List Lit))
    (h : checkTautCover fuel cubes = true) :
    ∀ a : Assign, ∃ c ∈ cubes, cubeSat a c = true := by
  induction fuel generalizing cubes with
  | zero =>
    intro a
    exact exists_empty_cube_sat cubes h a
  | succ n ih =>
    intro a
    unfold checkTautCover at h
    split at h
    · rename_i hemp
      exact exists_empty_cube_sat cubes hemp a
    · cases hp : pickBranchVar cubes with
      | none =>
        rw [hp] at h
        exact Bool.noConfusion h
      | some v =>
        rw [hp] at h
        simp only [Bool.and_eq_true] at h
        cases hav : a v with
        | true =>
          obtain ⟨c', hc'_mem, hc'_sat⟩ := ih (restrictCubes v true cubes) h.1 a
          simp only [restrictCubes, List.mem_filterMap] at hc'_mem
          obtain ⟨c, hc_mem, hres⟩ := hc'_mem
          rw [← hav] at hres
          exact ⟨c, hc_mem, restrictCube_sound v a c c' hres hc'_sat⟩
        | false =>
          obtain ⟨c', hc'_mem, hc'_sat⟩ := ih (restrictCubes v false cubes) h.2 a
          simp only [restrictCubes, List.mem_filterMap] at hc'_mem
          obtain ⟨c, hc_mem, hres⟩ := hc'_mem
          rw [← hav] at hres
          exact ⟨c, hc_mem, restrictCube_sound v a c c' hres hc'_sat⟩

/--
**Theorem 2 (`db666_33_cubes_tautology_cover`):**
Pure Lean 4 kernel certificate (`by decide`, zero `native_decide`) that the 33 cubes
in `db666GlobalCubes33` cover 100% of all Boolean assignments `Assign`.
-/
theorem db666_33_cubes_tautology_cover :
    ∀ a : Assign, ∃ c ∈ db666GlobalCubes33, cubeSat a c = true :=
  checkTautCover_sound 16 db666GlobalCubes33 (by decide)

/-! ## 4. Pairwise Disjointness Checker & Soundness -/

/-- Two cubes are syntactically disjoint if one contains the negation of a literal in the other. -/
def cubesDisjoint (c1 c2 : List Lit) : Bool :=
  c1.any (fun l => c2.contains l.neg)

/-- Check that every distinct pair of cubes in `cubes` is syntactically disjoint. -/
def pairwiseDisjointCubes : List (List Lit) → Bool
  | [] => true
  | c :: rest => rest.all (cubesDisjoint c) && pairwiseDisjointCubes rest

theorem cubesDisjoint_sound (c1 c2 : List Lit) (h : cubesDisjoint c1 c2 = true) :
    ∀ a : Assign, ¬ (cubeSat a c1 = true ∧ cubeSat a c2 = true) := by
  intro a ⟨h1, h2⟩
  simp only [cubesDisjoint, List.any_eq_true] at h
  obtain ⟨l, hl1, hl2c⟩ := h
  have hl2 : l.neg ∈ c2 := List.contains_iff_mem.mp hl2c
  simp only [cubeSat, List.all_eq_true] at h1 h2
  have hev1 : l.eval a = true := h1 l hl1
  have hev2 : l.neg.eval a = true := h2 l.neg hl2
  rw [lit_eval_neg, hev1] at hev2
  exact Bool.noConfusion hev2

/--
**Theorem 3 (`pairwiseDisjointCubes_sound`):**
If `pairwiseDisjointCubes cubes = true`, then no assignment `a : Assign` satisfies
two distinct cubes `cubes[i]` and `cubes[j]` (`i ≠ j`).
-/
theorem pairwiseDisjointCubes_sound (cubes : List (List Lit))
    (h : pairwiseDisjointCubes cubes = true) :
    ∀ (i j : Nat) (hi : i < cubes.length) (hj : j < cubes.length),
      i ≠ j → ∀ a : Assign, ¬ (cubeSat a cubes[i] = true ∧ cubeSat a cubes[j] = true) := by
  induction cubes with
  | nil =>
    intro i _ hi
    exact absurd hi (Nat.not_lt_zero i)
  | cons c rest ih =>
    simp only [pairwiseDisjointCubes, Bool.and_eq_true] at h
    intro i j hi hj hne a
    cases i with
    | zero =>
      cases j with
      | zero => exact absurd rfl hne
      | succ j' =>
        have hj' : j' < rest.length := Nat.lt_of_succ_lt_succ hj
        have hmem : rest[j'] ∈ rest := List.getElem_mem hj'
        have hdisj : cubesDisjoint c rest[j'] = true :=
          (List.all_eq_true.mp h.1) rest[j'] hmem
        exact cubesDisjoint_sound c rest[j'] hdisj a
    | succ i' =>
      cases j with
      | zero =>
        have hi' : i' < rest.length := Nat.lt_of_succ_lt_succ hi
        have hmem : rest[i'] ∈ rest := List.getElem_mem hi'
        have hdisj : cubesDisjoint c rest[i'] = true :=
          (List.all_eq_true.mp h.1) rest[i'] hmem
        intro ⟨h1, h2⟩
        exact cubesDisjoint_sound c rest[i'] hdisj a ⟨h2, h1⟩
      | succ j' =>
        have hi' : i' < rest.length := Nat.lt_of_succ_lt_succ hi
        have hj' : j' < rest.length := Nat.lt_of_succ_lt_succ hj
        have hne' : i' ≠ j' := fun heq => hne (congrArg Nat.succ heq)
        exact ih h.2 i' j' hi' hj' hne' a

/--
**Theorem 4 (`db666_33_cubes_pairwise_disjoint`):**
Pure Lean 4 kernel certificate (`by decide`, zero `native_decide`) that all 33 cubes
in `db666GlobalCubes33` are pairwise disjoint (forming an exact partition of `{0,1}^N`).
-/
theorem db666_33_cubes_pairwise_disjoint :
    pairwiseDisjointCubes db666GlobalCubes33 = true := by
  decide

/-! ## 5. Global LRAT Composition Theorem -/

/--
**Theorem 5 (`db666_33_cubes_global_unsat_from_lrat`):**
If each of the 33 cubes `c_i = db666GlobalCubes33[i]` (`i < 33`) yields a verified LRAT
refutation `proofs[i]` of `baseDB ++ cubeUnitClauses c_i`, then `baseDB` is globally UNSAT
(`∀ a : Assign, dbEval a baseDB = false`).
-/
theorem db666_33_cubes_global_unsat_from_lrat
    (baseDB : ClauseDB)
    (proofs : List (List LratStep))
    (hlen : proofs.length = db666GlobalCubes33.length)
    (hcheck : ∀ i (hi : i < 33),
      checkLratProof
        (baseDB ++ cubeUnitClauses (db666GlobalCubes33[i]'(by rw [db666_33_cubes_count]; exact hi)))
        (proofs[i]'(by rw [hlen, db666_33_cubes_count]; exact hi)) = true) :
    ∀ a : Assign, dbEval a baseDB = false := by
  intro a
  cases hbase : dbEval a baseDB with
  | false => rfl
  | true =>
    exfalso
    obtain ⟨c, hc_mem, hc_sat⟩ := db666_33_cubes_tautology_cover a
    obtain ⟨i, hi_len, rfl⟩ := List.mem_iff_getElem.mp hc_mem
    have hi33 : i < 33 := by
      rw [← db666_33_cubes_count]
      exact hi_len
    have hlrat := hcheck i hi33
    have hunsat := checkLratProof_sound
      (baseDB ++ cubeUnitClauses (db666GlobalCubes33[i]'hi_len))
      (proofs[i]'(by rw [hlen]; exact hi_len))
      hlrat a
    rw [dbEval_append, hbase, dbEval_cubeUnitClauses, hc_sat] at hunsat
    exact Bool.noConfusion hunsat

end Db666

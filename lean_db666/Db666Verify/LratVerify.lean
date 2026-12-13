import Db666Verify.RupCertVerify

/-!
# LratVerify: Full Kernel-Verified LRAT Proof Checker (RUP + RAT + Deletion)

Extends `RupCertVerify.lean` to the complete **LRAT** (*Linear Resolution Asymmetric
Tautology*) proof format natively emitted by CaDiCaL 3.1.0 (`--lrat`) and Kissat 4.0.4:

1. **1-Based Sparse Clause Database (`ClauseDB := List (Nat × Clause)`)**:
   Matches exact DIMACS / LRAT 1-based clause identifiers with deletion support.
2. **All Three LRAT Operations (`LratStep`)**:
   - `addRup id c hints`: Reverse Unit Propagation addition.
   - `addRat id pivot c rupHints ratHints`: Full Resolution Asymmetric Tautology
     addition (proving equisatisfiability by flipping `pivot.var`!).
   - `delete ids`: Clause deletion (soundly preserves satisfiability).
3. **Complete Soundness Proof (`checkLratProof_sound`)**:
   Proves in Lean 4 core (`0 sorry`, `0` custom axioms, `0 native_decide`) that any
   database `db` admitting a verified LRAT refutation is unsatisfiable (`∀ a, dbEval a db = false`).
4. **Real CaDiCaL 3.1.0 Certificate Witness (`cadical_php32_lrat_verified`)**:
   Verifies the verbatim 7-step LRAT proof emitted by CaDiCaL 3.1.0 on `PHP(3, 2)`,
   plus an explicit witness exercising `addRat` + `delete` + `addRup` (`lrat_rat_delete_verified`).
-/

namespace Db666

/-! ## 1. 1-Based Clause Database & Evaluation -/

/-- Sparse LRAT clause database mapping 1-based clause IDs to clauses. -/
abbrev ClauseDB := List (Nat × Clause)

/-- Lookup a clause by its 1-based LRAT ID. -/
def dbLookup (db : ClauseDB) (id : Nat) : Option Clause :=
  match db.find? (fun p => p.1 == id) with
  | some (_, cl) => some cl
  | none => none

/-- Evaluate an entire LRAT clause database under assignment `a`. -/
def dbEval (a : Assign) (db : ClauseDB) : Bool :=
  db.all (fun p => p.2.eval a)

/-- Delete all clauses whose IDs appear in `ids`. -/
def dbDelete (db : ClauseDB) (ids : List Nat) : ClauseDB :=
  db.filter (fun p => !ids.contains p.1)

theorem dbLookup_mem {db : ClauseDB} {id : Nat} {cl : Clause}
    (h : dbLookup db id = some cl) : (id, cl) ∈ db := by
  unfold dbLookup at h
  cases hf : db.find? (fun p => p.1 == id) with
  | none => rw [hf] at h; simp at h
  | some p =>
    rw [hf] at h; dsimp only at h
    have hmem : p ∈ db := List.mem_of_find?_eq_some hf
    have hp1_b := List.find?_some hf
    have hp1 : p.1 = id := eq_of_beq hp1_b
    have hp2 : p.2 = cl := Option.some.inj h
    rcases p with ⟨k, c⟩
    simp only at hp1 hp2
    subst hp1; subst hp2
    exact hmem

theorem dbEval_of_lookup {a : Assign} {db : ClauseDB} {id : Nat} {cl : Clause}
    (hdb : dbEval a db = true) (hl : dbLookup db id = some cl) :
    cl.eval a = true := by
  have hmem := dbLookup_mem hl
  simp only [dbEval, List.all_eq_true] at hdb
  exact hdb (id, cl) hmem

theorem dbEval_delete {a : Assign} {db : ClauseDB} {ids : List Nat}
    (hdb : dbEval a db = true) :
    dbEval a (dbDelete db ids) = true := by
  simp only [dbEval, dbDelete, List.all_eq_true] at hdb ⊢
  intro p hp
  exact hdb p (List.mem_filter.mp hp).1

/-! ## 2. Hinted Unit Propagation over `ClauseDB` (with Unit Collection for RAT) -/

/--
Run hinted unit propagation over `db`, returning:
- `none` on hint failure,
- `some none` on conflict (contradiction derived),
- `some (some units')` on successful propagation without conflict (returning extended units).
-/
def runLratHints (db : ClauseDB) (units : List Lit) : List Nat → Option (Option (List Lit))
  | [] => some (some units)
  | id :: rest =>
    match dbLookup db id with
    | none => none
    | some cl =>
      let rem := cl.filter (fun l => !units.contains l.neg)
      match rem with
      | [] => some none
      | [u] => runLratHints db (u :: units) rest
      | _ => none

/-- Check that `hints` derives a conflict from `units` in `db`. -/
def runLratConflict (db : ClauseDB) (units : List Lit) (hints : List Nat) : Bool :=
  match runLratHints db units hints with
  | some none => true
  | _ => false

/-- Soundness of `runLratHints`: if `a` satisfies `db` and `units`, then
    (1) conflict (`some none`) is impossible, and
    (2) `some (some units')` implies `a` satisfies every literal in `units'`. -/
theorem runLratHints_sound (db : ClauseDB) (units : List Lit) (hints : List Nat)
    (a : Assign) (hdb : dbEval a db = true)
    (hu : ∀ u ∈ units, u.eval a = true) :
    (runLratHints db units hints ≠ some none) ∧
    (∀ units', runLratHints db units hints = some (some units') →
      ∀ u ∈ units', u.eval a = true) := by
  induction hints generalizing units with
  | nil =>
    refine ⟨?_, ?_⟩
    · simp [runLratHints]
    · intro units' heq
      simp [runLratHints] at heq
      subst heq
      exact hu
  | cons id rest ih =>
    simp only [runLratHints]
    cases hget : dbLookup db id with
    | none =>
      refine ⟨by simp, fun _ heq => by simp at heq⟩
    | some cl =>
      dsimp only
      have hcl : cl.eval a = true := dbEval_of_lookup hdb hget
      have ⟨l, hl_mem, hl_true⟩ := rup_filter_has_true hcl hu
      cases hrem : cl.filter (fun l => !units.contains l.neg) with
      | nil =>
        rw [hrem] at hl_mem
        exact absurd hl_mem List.not_mem_nil
      | cons u tail =>
        rw [hrem] at hl_mem
        cases tail with
        | nil =>
          have hlu : l = u := List.mem_singleton.mp hl_mem
          subst hlu
          have hu' : ∀ x ∈ l :: units, x.eval a = true := by
            intro x hx
            cases hx with
            | head => exact hl_true
            | tail _ hx' => exact hu x hx'
          exact ih (l :: units) hu'
        | cons _ _ =>
          refine ⟨by simp, fun _ heq => by simp at heq⟩

theorem runLratConflict_sound (db : ClauseDB) (units : List Lit) (hints : List Nat)
    (h : runLratConflict db units hints = true) :
    ∀ a : Assign, dbEval a db = true → (∀ u ∈ units, u.eval a = true) → False := by
  intro a hdb hu
  unfold runLratConflict at h
  cases hr : runLratHints db units hints with
  | none => rw [hr] at h; exact Bool.noConfusion h
  | some res =>
    cases res with
    | some _ => rw [hr] at h; exact Bool.noConfusion h
    | none =>
      exact (runLratHints_sound db units hints a hdb hu).1 hr

/-! ## 3. Full LRAT Step Checker (`addRup`, `addRat`, `delete`) & Equisatisfiability -/

/-- A single LRAT proof step. -/
inductive LratStep where
  | addRup (id : Nat) (clause : Clause) (hints : List Nat)
  | addRat (id : Nat) (pivot : Lit) (clause : Clause)
      (rupHints : List Nat) (ratHints : List (Nat × List Nat))
  | delete (ids : List Nat)
  deriving DecidableEq, Repr

/-- Check a RUP addition step on `db`. -/
def checkLratRup (db : ClauseDB) (c : Clause) (hints : List Nat) : Bool :=
  runLratConflict db (c.map Lit.neg) hints

/--
Check a RAT addition step `(pivot, c)` on `db`:
1. `pivot ∈ c`.
2. Run initial `rupHints` from `c.map Lit.neg`:
   - If conflict (`some none`), `c` is already RUP (valid!).
   - If `some (some u0)`, then for EVERY `(cid, cl) ∈ db` containing `pivot.neg`,
     there must be a hint `(cid, uhints) ∈ ratHints` deriving a conflict from
     `(cl.filter (· != pivot.neg)).map Lit.neg ++ u0`.
-/
def checkLratRat (db : ClauseDB) (pivot : Lit) (c : Clause)
    (rupHints : List Nat) (ratHints : List (Nat × List Nat)) : Bool :=
  if !c.contains pivot then false
  else
    match runLratHints db (c.map Lit.neg) rupHints with
    | none => false
    | some none => true
    | some (some u0) =>
      db.all fun (cid, cl) =>
        if !cl.contains pivot.neg then true
        else
          match ratHints.find? (fun p => p.1 == cid) with
          | none => false
          | some (_, uhints) =>
            let extra := (cl.filter (fun l => l != pivot.neg)).map Lit.neg
            runLratConflict db (extra ++ u0) uhints

/-- Verify a full LRAT proof ending with a verified empty-clause `addRup` or `addRat` step. -/
def checkLratProof (db : ClauseDB) : List LratStep → Bool
  | [] => false
  | [LratStep.addRup _ c hints] => c.isEmpty && checkLratRup db c hints
  | LratStep.addRup id c hints :: rest =>
    if checkLratRup db c hints then checkLratProof ((id, c) :: db) rest else false
  | LratStep.addRat id piv c rh rath :: rest =>
    if checkLratRat db piv c rh rath then checkLratProof ((id, c) :: db) rest else false
  | LratStep.delete ids :: rest =>
    checkLratProof (dbDelete db ids) rest

/-- Flipping `v` in assignment `a` to value `b`. -/
def flipAssign (a : Assign) (v : Nat) (b : Bool) : Assign :=
  fun x => if x == v then b else a x

theorem eval_flip_same (a : Assign) (l : Lit) :
    l.eval (flipAssign a l.var l.pol) = true := by
  simp [Lit.eval, flipAssign]

theorem eval_flip_other (a : Assign) (v : Nat) (b : Bool) (l : Lit)
    (hne : l.var ≠ v) :
    l.eval (flipAssign a v b) = l.eval a := by
  have hbeq : (l.var == v) = false := beq_false_of_ne hne
  simp [Lit.eval, flipAssign, hbeq]

/--
**Theorem 1 (Soundness of RUP Addition on `ClauseDB`):**
If `checkLratRup db c hints = true`, every satisfying assignment of `db` satisfies `(id, c) :: db`.
-/
theorem checkLratRup_sound (db : ClauseDB) (id : Nat) (c : Clause) (hints : List Nat)
    (h : checkLratRup db c hints = true) :
    ∀ a : Assign, dbEval a db = true → dbEval a ((id, c) :: db) = true := by
  intro a hdb
  simp only [dbEval, List.all_cons, Bool.and_eq_true]
  refine ⟨?_, hdb⟩
  cases hc : c.eval a with
  | true => rfl
  | false =>
    exfalso
    apply runLratConflict_sound db (c.map Lit.neg) hints h a hdb
    intro u hu
    obtain ⟨l, hl_mem, rfl⟩ := List.mem_map.mp hu
    rw [lit_eval_neg]
    cases hl : l.eval a with
    | false => rfl
    | true =>
      have hct : c.eval a = true := by
        simp only [Clause.eval, List.any_eq_true]
        exact ⟨l, hl_mem, hl⟩
      rw [hct] at hc
      exact Bool.noConfusion hc

/--
**Theorem 2 (Equisatisfiability of RAT Addition on `ClauseDB`):**
If `checkLratRat db pivot c rupHints ratHints = true` and `db` is satisfiable,
then `(id, c) :: db` is also satisfiable (by flipping `pivot.var` when `c.eval a = false`).
-/
theorem checkLratRat_equisat (db : ClauseDB) (id : Nat) (pivot : Lit) (c : Clause)
    (rupHints : List Nat) (ratHints : List (Nat × List Nat))
    (h : checkLratRat db pivot c rupHints ratHints = true) :
    (∃ a : Assign, dbEval a db = true) → (∃ a' : Assign, dbEval a' ((id, c) :: db) = true) := by
  rintro ⟨a, hdb⟩
  cases hc : c.eval a with
  | true =>
    refine ⟨a, ?_⟩
    simp only [dbEval, List.all_cons, Bool.and_eq_true]
    exact ⟨hc, hdb⟩
  | false =>
    unfold checkLratRat at h
    cases hpiv : c.contains pivot with
    | false => rw [hpiv] at h; simp at h
    | true =>
      rw [hpiv] at h; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
      have hpiv_mem : pivot ∈ c := List.contains_iff_mem.mp hpiv
      have hu_init : ∀ u ∈ c.map Lit.neg, u.eval a = true := by
        intro u hu
        obtain ⟨l, hl_mem, rfl⟩ := List.mem_map.mp hu
        rw [lit_eval_neg]
        cases hl : l.eval a with
        | false => rfl
        | true =>
          have hct : c.eval a = true := by
            simp only [Clause.eval, List.any_eq_true]
            exact ⟨l, hl_mem, hl⟩
          rw [hct] at hc
          exact Bool.noConfusion hc
      have hrun := runLratHints_sound db (c.map Lit.neg) rupHints a hdb hu_init
      cases hr : runLratHints db (c.map Lit.neg) rupHints with
      | none => rw [hr] at h; exact Bool.noConfusion h
      | some res =>
        rw [hr] at h
        cases res with
        | none => exact absurd hr hrun.1
        | some u0 =>
          have hu0 : ∀ u ∈ u0, u.eval a = true := hrun.2 u0 hr
          -- Construct flipped assignment a' = flipAssign a pivot.var pivot.pol
          let a' := flipAssign a pivot.var pivot.pol
          refine ⟨a', ?_⟩
          simp only [dbEval, List.all_cons, Bool.and_eq_true]
          constructor
          · -- c.eval a' = true because pivot ∈ c and pivot.eval a' = true
            simp only [Clause.eval, List.any_eq_true]
            exact ⟨pivot, hpiv_mem, eval_flip_same a pivot⟩
          · -- Every (cid, cl) ∈ db is satisfied by a'
            simp only [List.all_eq_true]
            intro p hp_mem
            rcases p with ⟨cid, cl⟩
            -- pivot.eval a = false because c.eval a = false and pivot ∈ c
            have hpiv_false : pivot.eval a = false := by
              cases hp : pivot.eval a with
              | false => rfl
              | true =>
                have hct : c.eval a = true := by
                  simp only [Clause.eval, List.any_eq_true]
                  exact ⟨pivot, hpiv_mem, hp⟩
                rw [hct] at hc
                exact Bool.noConfusion hc
            cases hcn : cl.contains pivot.neg with
            | false =>
              -- cl does not contain pivot.neg: its true literal under `a` stays true under `a'`
              simp only [dbEval, List.all_eq_true] at hdb
              have hcl_a : cl.eval a = true := hdb (cid, cl) hp_mem
              simp only [Clause.eval, List.any_eq_true] at hcl_a ⊢
              obtain ⟨l, hl_mem, hl_true⟩ := hcl_a
              refine ⟨l, hl_mem, ?_⟩
              by_cases hvar : l.var = pivot.var
              · -- Same variable as pivot: l cannot be pivot (since pivot.eval a = false)
                -- and l cannot be pivot.neg (since !cl.contains pivot.neg)!
                have hpol : l.pol = !pivot.pol := by
                  cases lp : l.pol <;> cases pp : pivot.pol
                  · have : l = pivot := by cases l; cases pivot; simp_all
                    subst this; rw [hl_true] at hpiv_false; exact Bool.noConfusion hpiv_false
                  · rfl
                  · rfl
                  · have : l = pivot := by cases l; cases pivot; simp_all
                    subst this; rw [hl_true] at hpiv_false; exact Bool.noConfusion hpiv_false
                have hl_eq_neg : l = pivot.neg := by
                  cases l; cases pivot; simp_all [Lit.neg]
                subst hl_eq_neg
                have hmem_c : cl.contains pivot.neg = true := List.contains_iff_mem.mpr hl_mem
                rw [hmem_c] at hcn
                exact Bool.noConfusion hcn
              · rw [eval_flip_other a pivot.var pivot.pol l hvar]
                exact hl_true
            | true =>
              -- cl contains pivot.neg: by RAT hint, some literal l ∈ cl with l ≠ pivot.neg is true under `a`!
              simp only [List.all_eq_true] at h
              have hcl_chk := h (cid, cl) hp_mem
              simp only [hcn, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hcl_chk
              cases hfind : ratHints.find? (fun p => p.1 == cid) with
              | none => rw [hfind] at hcl_chk; exact Bool.noConfusion hcl_chk
              | some pair =>
                rw [hfind] at hcl_chk
                rcases pair with ⟨_, uhints⟩
                let extra := (cl.filter (fun l => l != pivot.neg)).map Lit.neg
                -- Check if any literal in cl.filter (· != pivot.neg) is true under `a`
                cases hfilt : (cl.filter (fun l => l != pivot.neg)).any (Lit.eval a) with
                | true =>
                  simp only [List.any_eq_true] at hfilt
                  obtain ⟨l, hl_fmem, hl_true⟩ := hfilt
                  have ⟨hl_mem, hl_ne_b⟩ := List.mem_filter.mp hl_fmem
                  have hl_ne : l ≠ pivot.neg := by
                    intro heq; subst heq; simp at hl_ne_b
                  simp only [Clause.eval, List.any_eq_true]
                  refine ⟨l, hl_mem, ?_⟩
                  by_cases hvar : l.var = pivot.var
                  · cases lp : l.pol <;> cases pp : pivot.pol
                    · have : l = pivot := by cases l; cases pivot; simp_all
                      subst this; rw [hl_true] at hpiv_false; exact Bool.noConfusion hpiv_false
                    · have : l = pivot.neg := by cases l; cases pivot; simp_all [Lit.neg]
                      exact absurd this hl_ne
                    · have : l = pivot.neg := by cases l; cases pivot; simp_all [Lit.neg]
                      exact absurd this hl_ne
                    · have : l = pivot := by cases l; cases pivot; simp_all
                      subst this; rw [hl_true] at hpiv_false; exact Bool.noConfusion hpiv_false
                  · rw [eval_flip_other a pivot.var pivot.pol l hvar]
                    exact hl_true
                | false =>
                  -- All literals in cl \ {pivot.neg} are false under `a`, contradicting RAT conflict!
                  exfalso
                  apply runLratConflict_sound db (extra ++ u0) uhints hcl_chk a hdb
                  intro u hu_mem
                  cases List.mem_append.mp hu_mem with
                  | inr hu0_m => exact hu0 u hu0_m
                  | inl hex_m =>
                    obtain ⟨l, hl_fmem, rfl⟩ := List.mem_map.mp hex_m
                    rw [lit_eval_neg]
                    cases hl : l.eval a with
                    | false => rfl
                    | true =>
                      have hft : (cl.filter (fun l => l != pivot.neg)).any (Lit.eval a) = true := by
                        simp only [List.any_eq_true]
                        exact ⟨l, hl_fmem, hl⟩
                      rw [hft] at hfilt
                      exact Bool.noConfusion hfilt

/--
**Theorem 3 (Full LRAT Refutation Soundness — RUP + RAT + Deletion):**
If `checkLratProof db steps = true`, then `db` is UNSAT (`∀ a : Assign, dbEval a db = false`).
-/
theorem checkLratProof_sound (db : ClauseDB) (steps : List LratStep)
    (h : checkLratProof db steps = true) :
    ∀ a : Assign, dbEval a db = false := by
  induction steps generalizing db with
  | nil => simp [checkLratProof] at h
  | cons st rest ih =>
    intro a
    cases hdb : dbEval a db with
    | false => rfl
    | true =>
      exfalso
      cases st with
      | addRup id c hints =>
        cases rest with
        | nil =>
          simp only [checkLratProof, Bool.and_eq_true] at h
          obtain ⟨hempty, hrup⟩ := h
          have hdb' := checkLratRup_sound db id c hints hrup a hdb
          simp only [dbEval, List.all_cons, Bool.and_eq_true] at hdb'
          cases hc : c with
          | nil => rw [hc] at hdb'; exact Bool.noConfusion hdb'.1
          | cons _ _ => rw [hc] at hempty; exact Bool.noConfusion hempty
        | cons st2 rest2 =>
          simp only [checkLratProof] at h
          split at h
          · rename_i hrup
            have hdb' := checkLratRup_sound db id c hints hrup a hdb
            have hfalse := ih ((id, c) :: db) h a
            rw [hdb'] at hfalse
            exact Bool.noConfusion hfalse
          · exact Bool.noConfusion h
      | addRat id piv c rh rath =>
        simp only [checkLratProof] at h
        split at h
        · rename_i hrat
          obtain ⟨a', ha'⟩ := checkLratRat_equisat db id piv c rh rath hrat ⟨a, hdb⟩
          have hfalse := ih ((id, c) :: db) h a'
          rw [ha'] at hfalse
          exact Bool.noConfusion hfalse
        · exact Bool.noConfusion h
      | delete ids =>
        simp only [checkLratProof] at h
        have hdb' := dbEval_delete (ids := ids) hdb
        have hfalse := ih (dbDelete db ids) h a
        rw [hdb'] at hfalse
        exact Bool.noConfusion hfalse

/-! ## 4. Verbatim CaDiCaL 3.1.0 LRAT Certificate & RAT+Delete Witness -/

private def pLit (v : Nat) : Lit := ⟨v, true⟩
private def nLit (v : Nat) : Lit := ⟨v, false⟩

/-- 1-based DIMACS `PHP(3, 2)` clause database (`clauses 1..9`, matching `/tmp/php32.cnf`). -/
def php32DB : ClauseDB :=
  [ (1, [pLit 1, pLit 2])
  , (2, [pLit 3, pLit 4])
  , (3, [pLit 5, pLit 6])
  , (4, [nLit 1, nLit 3])
  , (5, [nLit 1, nLit 5])
  , (6, [nLit 3, nLit 5])
  , (7, [nLit 2, nLit 4])
  , (8, [nLit 2, nLit 6])
  , (9, [nLit 4, nLit 6]) ]

/--
Exact, verbatim 7-step LRAT proof emitted by **CaDiCaL 3.1.0 (`--lrat --no-binary`)**
on `/tmp/php32.cnf`:
```
10 -1 0 4 5 2 3 9 0
11 2 0 10 1 0
12 -4 0 11 7 0
13 -6 0 11 8 0
14 3 0 12 2 0
15 5 0 13 3 0
16 0 14 15 6 0
```
-/
def cadicalPhp32Lrat : List LratStep :=
  [ .addRup 10 [nLit 1] [4, 5, 2, 3, 9]
  , .addRup 11 [pLit 2] [10, 1]
  , .addRup 12 [nLit 4] [11, 7]
  , .addRup 13 [nLit 6] [11, 8]
  , .addRup 14 [pLit 3] [12, 2]
  , .addRup 15 [pLit 5] [13, 3]
  , .addRup 16 []       [14, 15, 6] ]

/--
**Theorem 4 (Real CaDiCaL 3.1.0 LRAT Certificate Verified in the Lean 4 Kernel):**
Proves `∀ a, dbEval a php32DB = false` directly from CaDiCaL 3.1.0's verbatim LRAT output.
-/
theorem cadical_php32_lrat_verified : ∀ a : Assign, dbEval a php32DB = false :=
  checkLratProof_sound php32DB cadicalPhp32Lrat (by decide)

/--
Concrete witness exercising ALL THREE LRAT operations (`addRat` introducing a fresh
pure literal `x₉₉`, `delete` removing an unused clause, and `addRup` deriving `[]`).
-/
def ratDeleteDemoDB : ClauseDB :=
  [ (1, [pLit 1])
  , (2, [nLit 1, pLit 2])
  , (3, [nLit 2])
  , (4, [pLit 3, pLit 4]) ]

def ratDeleteDemoProof : List LratStep :=
  [ .addRat 5 (pLit 99) [pLit 99, nLit 1] [] []  -- pure RAT clause on fresh pivot x99
  , .delete [4]                                   -- delete unused clause 4
  , .addRup 6 [pLit 2] [1, 2]
  , .addRup 7 [] [6, 3] ]

/--
**Theorem 5 (Full LRAT RUP + RAT + Deletion Kernel Witness):**
Exercises all three `LratStep` constructors (`addRat`, `delete`, `addRup`) end-to-end.
-/
theorem lrat_rat_delete_verified : ∀ a : Assign, dbEval a ratDeleteDemoDB = false :=
  checkLratProof_sound ratDeleteDemoDB ratDeleteDemoProof (by decide)

end Db666

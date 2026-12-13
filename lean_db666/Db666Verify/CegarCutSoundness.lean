import Db666Verify.GlobalTheorem

/-!
# CegarCutSoundness: Formal Soundness of `DiskPlanarityOracle` CEGAR Cuts,
  Cut Minimization, and `GlobalCutCache` Orbit-Wide Invariance

Formally verifies the CEGAR cut-generation, minimization, and orbit-wide caching
layer of the `DB(6,6,6)` global thrackle refutation pipeline in pure Lean 4 core
(`0 sorry`, `0` custom axioms, `0 native_decide`, `0` warnings):

1. **Cube & Blocking-Clause Semantics (`evalCube`, `negateLit`, `blockingClause`,
   `blockingClause_iff_not_cube`)**:
   Defines conjunction evaluation `evalCube` over partial assignments (cubes) and
   proves the exact De Morgan duality `evalClause a (blockingClause cube) = true ↔
   evalCube a cube = false`.
2. **Oracle Cut Soundness (`cegar_oracle_cut_sound`)**:
   Every cube certified non-planar by `DiskPlanarityOracle` yields a sound
   blocking clause satisfied by the SAT encoding of every planar realization.
3. **Cut Minimization Soundness & Subsumption (`cegar_cut_minimization_sound`)**:
   Replacing a non-planar cube `cube` with a non-planar subcube `subcube ⊆ cube`
   produces a blocking clause that is both sound and logically stronger
   (subsumes `blockingClause cube` under every assignment).
4. **`GlobalCutCache` Orbit Invariance (`OrbitKey`, `SymCut`, `interpretSymCut`,
   `global_cut_cache_orbit_invariant`, `dbEval_base_append_cache`)**:
   Proves that any symbolic cut keyed solely by an orbit-invariant `OrbitKey`
   `(combMapSig, va_v, d_corner, target_z)` and certified non-planar across that
   orbit instantiates to a sound blocking clause in ANY branch `b` of that orbit
   (independent of `p3/p4/p5/p6` indices), and appending the instantiated cache
   `cacheDB` to `baseDB` preserves `dbEval`.
5. **End-to-End CEGAR + Cache + LRAT Refutation (`cegar_cache_lrat_refutation`,
   `cegar_orbit_cache_lrat_refutation`)**:
   Combines `dbEval_base_append_cache` with `db666_leaf_lrat_refutation` to prove
   that a kernel-verified LRAT refutation of `baseDB ++ cacheDB` eliminates all
   candidate drawings in `BranchP`.
-/

namespace Db666

/-! ## 1. Cube Evaluation & Blocking-Clause Duality -/

/-- Literal evaluation alias matching `Lit.eval`. -/
abbrev evalLit (a : Assign) (l : Lit) : Bool :=
  l.eval a

/-- Clause evaluation alias matching `Clause.eval`. -/
abbrev evalClause (a : Assign) (c : Clause) : Bool :=
  c.eval a

/-- Literal negation alias matching `Lit.neg`. -/
abbrev negateLit (l : Lit) : Lit :=
  l.neg

/-- Evaluate a cube (conjunction of literals in a partial assignment/cut) under `a`. -/
def evalCube (a : Assign) (cube : List Lit) : Bool :=
  cube.all (evalLit a)

/-- Convert a non-planar cube into its blocking clause (disjunction of negated literals). -/
def blockingClause (cube : List Lit) : Clause :=
  cube.map negateLit

theorem evalCube_nil (a : Assign) : evalCube a [] = true := rfl

theorem evalCube_cons (a : Assign) (l : Lit) (rest : List Lit) :
    evalCube a (l :: rest) = (evalLit a l && evalCube a rest) := rfl

theorem blockingClause_nil : blockingClause [] = [] := rfl

theorem blockingClause_cons (l : Lit) (rest : List Lit) :
    blockingClause (l :: rest) = negateLit l :: blockingClause rest := rfl

/-- Exact Boolean De Morgan duality between `blockingClause` and `evalCube`. -/
theorem blockingClause_eval_eq_not_cube (a : Assign) (cube : List Lit) :
    evalClause a (blockingClause cube) = !evalCube a cube := by
  induction cube with
  | nil => rfl
  | cons l rest ih =>
    simp only [blockingClause, evalClause, Clause.eval, evalCube, List.map_cons,
      List.any_cons, List.all_cons, Bool.not_and]
    rw [lit_eval_neg a l]
    exact congrArg (fun b => !evalLit a l || b) ih

/--
**Theorem 1 (Blocking-Clause Duality):**
Under any assignment `a`, `blockingClause cube` evaluates to `true` if and only if
`cube` evaluates to `false`.
-/
theorem blockingClause_iff_not_cube (a : Assign) (cube : List Lit) :
    evalClause a (blockingClause cube) = true ↔ evalCube a cube = false := by
  rw [blockingClause_eval_eq_not_cube]
  cases evalCube a cube <;> simp

/-! ## 2. `DiskPlanarityOracle` CEGAR Cut Soundness & Cut Minimization -/

/--
**Theorem 2 (CEGAR Oracle Cut Soundness):**
If `cube` is certified non-planar across all planar realizations `s` (`IsPlanar s`),
then `blockingClause cube` holds for the SAT encoding of every planar realization.
-/
theorem cegar_oracle_cut_sound {S : Type}
    (IsPlanar : S → Prop) (encode : S → Assign) (cube : List Lit)
    (h_nonplanar : ∀ s : S, IsPlanar s → evalCube (encode s) cube = false) :
    ∀ s : S, IsPlanar s → evalClause (encode s) (blockingClause cube) = true := by
  intro s hs
  exact (blockingClause_iff_not_cube (encode s) cube).mpr (h_nonplanar s hs)

/-- Subsumption: if every literal of `subcube` belongs to `cube`, then
    `blockingClause subcube` logically implies `blockingClause cube`. -/
theorem blockingClause_subsumes (subcube cube : List Lit)
    (h_sub : ∀ l ∈ subcube, l ∈ cube) :
    ∀ a : Assign, evalClause a (blockingClause subcube) = true →
      evalClause a (blockingClause cube) = true := by
  intro a hcl
  simp only [evalClause, Clause.eval, blockingClause, List.any_eq_true] at hcl ⊢
  obtain ⟨l', hl'_mem, hl'_true⟩ := hcl
  obtain ⟨l, hl_sub, rfl⟩ := List.mem_map.mp hl'_mem
  exact ⟨negateLit l, List.mem_map.mpr ⟨l, h_sub l hl_sub, rfl⟩, hl'_true⟩

/--
**Theorem 3 (CEGAR Cut Minimization Soundness & Subsumption):**
If `subcube ⊆ cube` and `subcube` is already certified non-planar, then
`blockingClause subcube` is both sound for all planar realizations AND
strictly stronger (subsumes `blockingClause cube` under every assignment).
-/
theorem cegar_cut_minimization_sound {S : Type}
    (IsPlanar : S → Prop) (encode : S → Assign)
    (subcube cube : List Lit)
    (h_sub : ∀ l ∈ subcube, l ∈ cube)
    (h_nonplanar : ∀ s : S, IsPlanar s → evalCube (encode s) subcube = false) :
    (∀ s : S, IsPlanar s → evalClause (encode s) (blockingClause subcube) = true) ∧
    (∀ a : Assign, evalClause a (blockingClause subcube) = true →
      evalClause a (blockingClause cube) = true) :=
  ⟨cegar_oracle_cut_sound IsPlanar encode subcube h_nonplanar,
   blockingClause_subsumes subcube cube h_sub⟩

/-! ## 3. `GlobalCutCache` Orbit-Wide Invariance -/

/--
Orbit-invariant geometric key indexing `GlobalCutCache`, capturing the
combinatorial map signature and anchor parameters `(combMap, va_v, d_corner, target_z)`
while remaining independent of branch-specific `p3/p4/p5/p6` walk indices.
-/
structure OrbitKey where
  combMapSig : Array Nat
  va_v       : Nat
  d_corner   : Nat
  target_z   : Nat
  deriving DecidableEq, Repr

/-- A symbolic CEGAR cut stored in `GlobalCutCache`, tagged with its `OrbitKey`. -/
structure SymCut (SymLit : Type) where
  key  : OrbitKey
  lits : List SymLit
  deriving DecidableEq, Repr

/-- Evaluate a symbolic cut directly against an orbit-level semantic interpreter. -/
def evalSymCut {S SymLit : Type} (evalSymLit : S → SymLit → Bool)
    (s : S) (cut : SymCut SymLit) : Bool :=
  cut.lits.all (evalSymLit s)

/-- Instantiate a symbolic cut into a concrete SAT cube for branch `b`. -/
def interpretSymCut {Branch SymLit : Type}
    (instLit : Branch → SymLit → Lit) (b : Branch) (cut : SymCut SymLit) : List Lit :=
  cut.lits.map (instLit b)

/-- A `GlobalCutCache` is a list of ID-tagged symbolic cuts. -/
abbrev GlobalCutCache (SymLit : Type) := List (Nat × SymCut SymLit)

/-- Instantiate an entire `GlobalCutCache` into a 1-based `ClauseDB` for branch `b`. -/
def instantiateCacheDB {Branch SymLit : Type}
    (instLit : Branch → SymLit → Lit) (b : Branch)
    (cache : GlobalCutCache SymLit) : ClauseDB :=
  cache.map fun p => (p.1, blockingClause (interpretSymCut instLit b p.2))

/-- Helper: when branch literal instantiation agrees with orbit-level semantics,
    evaluating the instantiated cube equals evaluating the symbolic cut. -/
theorem evalCube_interpretSymCut {S Branch SymLit : Type}
    (evalSymLit : S → SymLit → Bool)
    (instLit : Branch → SymLit → Lit)
    (a : Assign) (b : Branch) (s : S) (cut : SymCut SymLit)
    (h_agree : ∀ sl ∈ cut.lits, evalLit a (instLit b sl) = evalSymLit s sl) :
    evalCube a (interpretSymCut instLit b cut) = evalSymCut evalSymLit s cut := by
  unfold evalCube interpretSymCut evalSymCut
  cases cut with
  | mk key lits =>
    dsimp only at h_agree ⊢
    induction lits with
    | nil => rfl
    | cons sl rest ih =>
      simp only [List.map_cons, List.all_cons]
      have hsl : evalLit a (instLit b sl) = evalSymLit s sl :=
        h_agree sl (List.Mem.head rest)
      have hrest : ∀ x ∈ rest, evalLit a (instLit b x) = evalSymLit s x :=
        fun x hx => h_agree x (List.Mem.tail sl hx)
      rw [hsl, ih hrest]

/--
**Theorem 4 (`GlobalCutCache` Orbit Invariance):**
If a symbolic cut `cut : SymCut SymLit` depends only on its orbit-invariant key
`cut.key : OrbitKey` and is certified non-planar for every planar realization in
that orbit, then its instantiation `blockingClause (interpretSymCut instLit b cut)`
is sound in ANY branch `b : Branch` of that orbit (regardless of `p3/p4/p5/p6` indices).
-/
theorem global_cut_cache_orbit_invariant {S Branch SymLit : Type}
    (IsPlanar : S → Prop)
    (orbitOf : S → OrbitKey)
    (branchOf : S → Branch)
    (encode : Branch → S → Assign)
    (evalSymLit : S → SymLit → Bool)
    (instLit : Branch → SymLit → Lit)
    (cut : SymCut SymLit)
    (h_cert : ∀ s : S, IsPlanar s → orbitOf s = cut.key →
      evalSymCut evalSymLit s cut = false)
    (h_agree : ∀ (b : Branch) (s : S),
      IsPlanar s → orbitOf s = cut.key → branchOf s = b →
      ∀ sl ∈ cut.lits, evalLit (encode b s) (instLit b sl) = evalSymLit s sl) :
    ∀ (b : Branch) (s : S),
      IsPlanar s → orbitOf s = cut.key → branchOf s = b →
      evalClause (encode b s) (blockingClause (interpretSymCut instLit b cut)) = true := by
  intro b s hplanar horbit hbranch
  have hcube : evalCube (encode b s) (interpretSymCut instLit b cut) = false := by
    rw [evalCube_interpretSymCut evalSymLit instLit (encode b s) b s cut
      (h_agree b s hplanar horbit hbranch)]
    exact h_cert s hplanar horbit
  exact (blockingClause_iff_not_cube (encode b s) (interpretSymCut instLit b cut)).mpr hcube

/--
**Theorem 5 (`dbEval` Preservation under `baseDB ++ cacheDB`):**
Appending a sound `GlobalCutCache` clause database `cacheDB` to `baseDB`
preserves `dbEval a (baseDB ++ cacheDB) = true`.
-/
theorem dbEval_base_append_cache (a : Assign) (baseDB cacheDB : ClauseDB)
    (h_base : dbEval a baseDB = true)
    (h_cache : ∀ p ∈ cacheDB, evalClause a p.2 = true) :
    dbEval a (baseDB ++ cacheDB) = true := by
  rw [dbEval_append, h_base]
  simp only [Bool.true_and, dbEval, List.all_eq_true]
  exact h_cache

/--
Instantiating an entire orbit-certified `GlobalCutCache` onto any branch `b`
and appending it to `baseDB` preserves `dbEval` for every planar realization
in that orbit and branch.
-/
theorem dbEval_base_append_orbit_cache {S Branch SymLit : Type}
    (IsPlanar : S → Prop)
    (orbitOf : S → OrbitKey)
    (branchOf : S → Branch)
    (encode : Branch → S → Assign)
    (evalSymLit : S → SymLit → Bool)
    (instLit : Branch → SymLit → Lit)
    (key : OrbitKey) (b : Branch)
    (baseDB : ClauseDB) (cache : GlobalCutCache SymLit)
    (h_cache_key : ∀ p ∈ cache, p.2.key = key)
    (h_cache_cert : ∀ p ∈ cache, ∀ s : S, IsPlanar s → orbitOf s = p.2.key →
      evalSymCut evalSymLit s p.2 = false)
    (h_agree : ∀ p ∈ cache, ∀ s : S,
      IsPlanar s → orbitOf s = p.2.key → branchOf s = b →
      ∀ sl ∈ p.2.lits, evalLit (encode b s) (instLit b sl) = evalSymLit s sl)
    (s : S) (hplanar : IsPlanar s) (horbit : orbitOf s = key) (hbranch : branchOf s = b)
    (h_base : dbEval (encode b s) baseDB = true) :
    dbEval (encode b s) (baseDB ++ instantiateCacheDB instLit b cache) = true := by
  apply dbEval_base_append_cache (encode b s) baseDB (instantiateCacheDB instLit b cache) h_base
  intro entry hentry
  obtain ⟨p, hp_mem, rfl⟩ := List.mem_map.mp hentry
  dsimp only
  have hp_orbit : orbitOf s = p.2.key := horbit.trans (h_cache_key p hp_mem).symm
  have hcube : evalCube (encode b s) (interpretSymCut instLit b p.2) = false := by
    rw [evalCube_interpretSymCut evalSymLit instLit (encode b s) b s p.2
      (h_agree p hp_mem s hplanar hp_orbit hbranch)]
    exact h_cache_cert p hp_mem s hplanar hp_orbit
  exact (blockingClause_iff_not_cube (encode b s) (interpretSymCut instLit b p.2)).mpr hcube

/-! ## 4. End-to-End CEGAR + `GlobalCutCache` + LRAT Refutation -/

/--
**Theorem 6 (CEGAR + `GlobalCutCache` + LRAT Refutation Soundness):**
Combines `dbEval_base_append_cache` with `db666_leaf_lrat_refutation`:
if `baseDB` is sound for `BranchP`, every cut in `cacheDB` is sound for `BranchP`,
and `checkLratProof (baseDB ++ cacheDB) steps = true`, then `∀ s, ¬ BranchP s`.
-/
theorem cegar_cache_lrat_refutation {S : Type}
    (BranchP : S → Prop) (encode : S → Assign)
    (baseDB cacheDB : ClauseDB) (steps : List LratStep)
    (h_base : ∀ s : S, BranchP s → dbEval (encode s) baseDB = true)
    (h_cache : ∀ p ∈ cacheDB, ∀ s : S, BranchP s → evalClause (encode s) p.2 = true)
    (h_lrat : checkLratProof (baseDB ++ cacheDB) steps = true) :
    ∀ s : S, ¬ BranchP s := by
  apply db666_leaf_lrat_refutation BranchP encode (baseDB ++ cacheDB) steps _ h_lrat
  intro s hs
  exact dbEval_base_append_cache (encode s) baseDB cacheDB
    (h_base s hs) (fun p hp => h_cache p hp s hs)

/--
**Theorem 7 (Orbit-Invariant `GlobalCutCache` + LRAT Refutation Soundness):**
Full end-to-end instantiation of `cegar_cache_lrat_refutation` for any branch `b`
of orbit `key`: if `baseDB` encodes `BranchP` (whose realizations are planar and
lie in orbit `key` and branch `b`), every symbolic cut in `cache` is certified
non-planar for orbit `key`, and `checkLratProof (baseDB ++ instantiateCacheDB instLit b cache) steps = true`,
then NO realization satisfies `BranchP`.
-/
theorem cegar_orbit_cache_lrat_refutation {S Branch SymLit : Type}
    (IsPlanar : S → Prop)
    (BranchP : S → Prop)
    (orbitOf : S → OrbitKey)
    (branchOf : S → Branch)
    (encode : Branch → S → Assign)
    (evalSymLit : S → SymLit → Bool)
    (instLit : Branch → SymLit → Lit)
    (key : OrbitKey) (b : Branch)
    (baseDB : ClauseDB) (cache : GlobalCutCache SymLit) (steps : List LratStep)
    (h_branch : ∀ s : S, BranchP s → IsPlanar s ∧ orbitOf s = key ∧ branchOf s = b)
    (h_base : ∀ s : S, BranchP s → dbEval (encode b s) baseDB = true)
    (h_cache_key : ∀ p ∈ cache, p.2.key = key)
    (h_cache_cert : ∀ p ∈ cache, ∀ s : S, IsPlanar s → orbitOf s = p.2.key →
      evalSymCut evalSymLit s p.2 = false)
    (h_agree : ∀ p ∈ cache, ∀ s : S,
      IsPlanar s → orbitOf s = p.2.key → branchOf s = b →
      ∀ sl ∈ p.2.lits, evalLit (encode b s) (instLit b sl) = evalSymLit s sl)
    (h_lrat : checkLratProof (baseDB ++ instantiateCacheDB instLit b cache) steps = true) :
    ∀ s : S, ¬ BranchP s := by
  apply db666_leaf_lrat_refutation BranchP (encode b)
    (baseDB ++ instantiateCacheDB instLit b cache) steps _ h_lrat
  intro s hs
  obtain ⟨hplanar, horbit, hbr⟩ := h_branch s hs
  exact dbEval_base_append_orbit_cache IsPlanar orbitOf branchOf encode evalSymLit instLit
    key b baseDB cache h_cache_key h_cache_cert h_agree s hplanar horbit hbr (h_base s hs)

/-- Lift a verified CEGAR + `GlobalCutCache` + LRAT refutation directly into `ProofTree`. -/
theorem ProofTree.ofCegarCacheLrat {S : Type}
    (BranchP : S → Prop) (encode : S → Assign)
    (baseDB cacheDB : ClauseDB) (steps : List LratStep)
    (h_base : ∀ s : S, BranchP s → dbEval (encode s) baseDB = true)
    (h_cache : ∀ p ∈ cacheDB, ∀ s : S, BranchP s → evalClause (encode s) p.2 = true)
    (h_lrat : checkLratProof (baseDB ++ cacheDB) steps = true) :
    ProofTree BranchP :=
  ProofTree.leaf (cegar_cache_lrat_refutation BranchP encode baseDB cacheDB steps h_base h_cache h_lrat)

end Db666

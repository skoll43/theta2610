import Db666Verify.CombMapInvariants
import Db666Verify.DiskTopology
import Db666Verify.CegarCutSoundness

/-!
# DiskOracleSoundness: Formal Soundness of `DiskPlanarityOracle`,
  Euler Genus-0 Criterion, CEGAR Cut Bridge, and Concrete $K_{3,3}$ Torus Obstruction

Formally verifies the mathematical bridge connecting combinatorial map planarity
(`CombMapInvariants.lean`, `DiskTopology.lean`) to the CEGAR blocking-clause and
cut-minimization layer (`CegarCutSoundness.lean`) in pure Lean 4 core
(`0 sorry`, `0` custom axioms, `0 native_decide`, `0` warnings):

1. **Euler Characteristic & Genus-0 Planarity Criterion (`isGenus0Chi`,
   `euler_genus_zero_iff`, `euler_pos_genus_nonplanar`)**:
   Proves that for any connected orientable surface map obeying `V - E + F = 2 - 2g`,
   genus `g = 0` holds if and only if `V - E + F = 2`, and any map with `V - E + F ≠ 2`
   (in particular `V - E + F ≤ 0`) has positive genus `g ≥ 1` and is non-planar.
2. **`DiskPlanarityOracle` Soundness Bridge (`CombMap`, `DiskOracleState`, `oracleRejects`,
   `disk_oracle_rejection_implies_nonplanar`, `disk_oracle_blocking_clause_sound`,
   `disk_oracle_minimization_sound`)**:
   Formalizes the two rejection modes of C++ `DiskPlanarityOracle`:
   - (a) topological surgery failure (`inducedMap cube = none`), and
   - (b) positive-genus obstruction (`inducedMap cube = some m` with `eulerChar m.sigma ≠ 2`),
   and composes rejection with `cegar_oracle_cut_sound` and `cegar_cut_minimization_sound`
   to prove soundness of generated blocking clauses and minimized subcube cuts.
3. **Concrete Kernel-Verified Non-Planar Torus Obstruction (`k33TorusMap`,
   `k33TorusMap_valid_and_torus`, `k33TorusMap_facePerm_bijective`,
   `k33TorusMap_oracle_rejected`)**:
   Constructs the explicit 18-dart combinatorial map of $K_{3,3}$ embedded on the torus
   (`V = 6, E = 9, F = 3, χ = 0, g = 1`) and proves inside the Lean 4 kernel (`decide`,
   zero `native_decide`) that `α` is a fixed-point-free involution, `σ` and `φ = σ ∘ α`
   are bijective, `eulerChar = 0 ≠ 2`, and `DiskPlanarityOracle` rejects it.
-/

namespace Db666

/-! ## 1. Combinatorial Map Wrapper & Euler Genus-0 Planarity Criterion -/

/--
Combinatorial map representation reusing `CombMapInvariants.lean`'s exact
vertex-rotation array `sigma : Array Nat` (with twin involution `α(d) = d ^^^ 1`
and face permutation `φ(d) = σ(α(d))`).
-/
structure CombMap where
  sigma : Array Nat
  deriving DecidableEq, Repr

/-- Lift a `CombDisk5` state to a `CombMap`. -/
def CombMap.ofDisk5 (d : CombDisk5) : CombMap :=
  ⟨d.sigma⟩

/-- Lift a `CombDisk6` state to a `CombMap`. -/
def CombMap.ofDisk6 (d : CombDisk6) : CombMap :=
  ⟨d.sigma⟩

/-- Check combinatorial map validity (`sigma` is a bijection on an even number of darts). -/
def CombMap.isValid (m : CombMap) : Bool :=
  isPermArr m.sigma

/-- Induced face permutation array `φ[d] = σ[d ^^^ 1]`. -/
def CombMap.facePerm (m : CombMap) : Array Nat :=
  facePermOf m.sigma

/-- Vertex, edge, and face counts `(V, E, F)` of a combinatorial map. -/
def CombMap.vef (m : CombMap) : Nat × Nat × Nat :=
  mapVEF m.sigma

/-- Euler characteristic `χ(m) = V - E + F` reusing `CombMapInvariants.eulerChar`. -/
def CombMap.chi (m : CombMap) : Int :=
  eulerChar m.sigma

/-- Genus-0 Euler characteristic predicate `V - E + F = 2`. -/
def isGenus0Chi (V E F : Nat) : Prop :=
  (V : Int) - (E : Int) + (F : Int) = 2

/-- A combinatorial map's `eulerChar` equals `2` iff its `(V, E, F)` satisfies `isGenus0Chi`. -/
theorem combMap_chi_eq_two_iff (m : CombMap) :
    eulerChar m.sigma = 2 ↔ isGenus0Chi m.vef.1 m.vef.2.1 m.vef.2.2 := by
  unfold eulerChar CombMap.vef isGenus0Chi
  rfl

/--
**Theorem 1 (Euler Genus-0 Planarity Criterion):**
For any connected orientable surface map satisfying Euler's formula
`V - E + F = 2 - 2g`, genus `g = 0` holds if and only if `V - E + F = 2`.
-/
theorem euler_genus_zero_iff (V E F g : Nat)
    (hEuler : (V : Int) - (E : Int) + (F : Int) = 2 - 2 * (g : Int)) :
    g = 0 ↔ isGenus0Chi V E F := by
  unfold isGenus0Chi
  omega

/--
**Theorem 2 (Positive-Genus Non-Planarity Criterion):**
If a connected orientable surface map satisfies `V - E + F = 2 - 2g` and
`V - E + F ≠ 2`, then its orientable genus is strictly positive (`g ≥ 1`).
-/
theorem euler_pos_genus_nonplanar (V E F g : Nat)
    (hEuler : (V : Int) - (E : Int) + (F : Int) = 2 - 2 * (g : Int))
    (hNe : ¬ isGenus0Chi V E F) :
    1 ≤ g := by
  unfold isGenus0Chi at hNe
  omega

/-- Any map with non-positive Euler characteristic `V - E + F ≤ 0` fails the genus-0 criterion. -/
theorem euler_nonpos_not_genus0 (V E F : Nat)
    (hLe : (V : Int) - (E : Int) + (F : Int) ≤ 0) :
    ¬ isGenus0Chi V E F := by
  unfold isGenus0Chi
  omega

/-- Combined corollary: `V - E + F ≤ 0` implies strictly positive orientable genus `g ≥ 1`. -/
theorem euler_nonpos_pos_genus (V E F g : Nat)
    (hEuler : (V : Int) - (E : Int) + (F : Int) = 2 - 2 * (g : Int))
    (hLe : (V : Int) - (E : Int) + (F : Int) ≤ 0) :
    1 ≤ g :=
  euler_pos_genus_nonplanar V E F g hEuler (euler_nonpos_not_genus0 V E F hLe)

/-! ## 2. `DiskPlanarityOracle` Soundness Bridge to CEGAR Cuts -/

/--
Classification of `DiskPlanarityOracle` outcomes on a partial assignment cube:
- `surgeryFailure`: topological disk surgery failed (`inducedMap cube = none`),
- `posGenusObstruction`: surgery yielded a map `m` with `eulerChar m.sigma ≠ 2`,
- `planarGenus0`: surgery yielded a valid genus-0 combinatorial map (`χ = 2`).
-/
inductive DiskOracleState where
  | surgeryFailure : DiskOracleState
  | posGenusObstruction (m : CombMap) (hChi : eulerChar m.sigma ≠ 2) : DiskOracleState
  | planarGenus0 (m : CombMap) (hChi : eulerChar m.sigma = 2) : DiskOracleState

/-- Classify the outcome of `inducedMap cube` into `DiskOracleState`. -/
def classifyOracleState (inducedMap : List Lit → Option CombMap) (cube : List Lit) :
    DiskOracleState :=
  match inducedMap cube with
  | none => DiskOracleState.surgeryFailure
  | some m =>
    if h : eulerChar m.sigma = 2 then
      DiskOracleState.planarGenus0 m h
    else
      DiskOracleState.posGenusObstruction m h

/--
`DiskPlanarityOracle` rejection predicate capturing both C++ rejection modes:
1. Topological surgery failure (`inducedMap cube = none`), or
2. Positive-genus obstruction (`inducedMap cube = some m` with `eulerChar m.sigma ≠ 2`).
-/
def oracleRejects (inducedMap : List Lit → Option CombMap) (cube : List Lit) : Prop :=
  match inducedMap cube with
  | none => True
  | some m => eulerChar m.sigma ≠ 2

/-- Explicit disjunction characterization of `oracleRejects`. -/
theorem oracleRejects_iff (inducedMap : List Lit → Option CombMap) (cube : List Lit) :
    oracleRejects inducedMap cube ↔
      inducedMap cube = none ∨
      ∃ m : CombMap, inducedMap cube = some m ∧ eulerChar m.sigma ≠ 2 := by
  unfold oracleRejects
  cases inducedMap cube with
  | none => simp
  | some m => simp

/-- Executable Boolean version of `oracleRejects` for kernel decision procedures. -/
def oracleRejectsBool (inducedMap : List Lit → Option CombMap) (cube : List Lit) : Bool :=
  match inducedMap cube with
  | none => true
  | some m => eulerChar m.sigma != 2

theorem oracleRejectsBool_eq_true_iff (inducedMap : List Lit → Option CombMap) (cube : List Lit) :
    oracleRejectsBool inducedMap cube = true ↔ oracleRejects inducedMap cube := by
  unfold oracleRejectsBool oracleRejects
  cases inducedMap cube with
  | none => simp
  | some m => simp

/--
**Theorem 3 (`DiskPlanarityOracle` Rejection Implies Non-Planarity):**
If every planar realization `s` satisfying `evalCube (encode s) cube = true`
induces a genus-0 combinatorial map (`inducedMap cube = some m` with `eulerChar m.sigma = 2`),
then whenever `DiskPlanarityOracle` rejects `cube`, no planar realization can satisfy `cube`.
-/
theorem disk_oracle_rejection_implies_nonplanar {S : Type}
    (IsPlanar : S → Prop) (encode : S → Assign)
    (inducedMap : List Lit → Option CombMap) (cube : List Lit)
    (h_complete : ∀ s : S, IsPlanar s → evalCube (encode s) cube = true →
      ∃ m : CombMap, inducedMap cube = some m ∧ eulerChar m.sigma = 2)
    (h_reject : oracleRejects inducedMap cube) :
    ∀ s : S, IsPlanar s → evalCube (encode s) cube = false := by
  intro s hs
  cases hcube : evalCube (encode s) cube with
  | false => rfl
  | true =>
    obtain ⟨m, hm, hchi⟩ := h_complete s hs hcube
    unfold oracleRejects at h_reject
    rw [hm] at h_reject
    exact False.elim (h_reject hchi)

/--
**Theorem 4 (`DiskPlanarityOracle` Blocking-Clause Soundness):**
Composes `disk_oracle_rejection_implies_nonplanar` with `cegar_oracle_cut_sound`:
every cube rejected by `DiskPlanarityOracle` yields a sound blocking clause
satisfied by the SAT encoding of every planar realization.
-/
theorem disk_oracle_blocking_clause_sound {S : Type}
    (IsPlanar : S → Prop) (encode : S → Assign)
    (inducedMap : List Lit → Option CombMap) (cube : List Lit)
    (h_complete : ∀ s : S, IsPlanar s → evalCube (encode s) cube = true →
      ∃ m : CombMap, inducedMap cube = some m ∧ eulerChar m.sigma = 2)
    (h_reject : oracleRejects inducedMap cube) :
    ∀ s : S, IsPlanar s → evalClause (encode s) (blockingClause cube) = true :=
  cegar_oracle_cut_sound IsPlanar encode cube
    (disk_oracle_rejection_implies_nonplanar IsPlanar encode inducedMap cube h_complete h_reject)

/--
**Theorem 5 (`DiskPlanarityOracle` Cut-Minimization Soundness & Subsumption):**
Composes `disk_oracle_rejection_implies_nonplanar` with `cegar_cut_minimization_sound`:
any minimized subcube `subcube ⊆ cube` still rejected by `DiskPlanarityOracle` yields
a blocking clause that is both sound for all planar realizations and logically stronger
(subsumes `blockingClause cube` under every assignment).
-/
theorem disk_oracle_minimization_sound {S : Type}
    (IsPlanar : S → Prop) (encode : S → Assign)
    (inducedMap : List Lit → Option CombMap)
    (subcube cube : List Lit)
    (h_sub : ∀ l ∈ subcube, l ∈ cube)
    (h_complete : ∀ s : S, IsPlanar s → evalCube (encode s) subcube = true →
      ∃ m : CombMap, inducedMap subcube = some m ∧ eulerChar m.sigma = 2)
    (h_reject : oracleRejects inducedMap subcube) :
    (∀ s : S, IsPlanar s → evalClause (encode s) (blockingClause subcube) = true) ∧
    (∀ a : Assign, evalClause a (blockingClause subcube) = true →
      evalClause a (blockingClause cube) = true) :=
  cegar_cut_minimization_sound IsPlanar encode subcube cube h_sub
    (disk_oracle_rejection_implies_nonplanar IsPlanar encode inducedMap subcube h_complete h_reject)

/--
**Corollary (End-to-End `DiskPlanarityOracle` + CEGAR Cache + LRAT Refutation):**
If every cut in `cuts` is rejected by `DiskPlanarityOracle` (with planar completeness)
and `checkLratProof (baseDB ++ cutDB) steps = true`, then no planar realization
in `BranchP` exists.
-/
theorem disk_oracle_cegar_lrat_refutation {S : Type}
    (IsPlanar : S → Prop) (BranchP : S → Prop) (encode : S → Assign)
    (inducedMap : List Lit → Option CombMap)
    (baseDB : ClauseDB) (cuts : List (Nat × List Lit)) (steps : List LratStep)
    (h_branch_planar : ∀ s : S, BranchP s → IsPlanar s)
    (h_base : ∀ s : S, BranchP s → dbEval (encode s) baseDB = true)
    (h_complete : ∀ p ∈ cuts, ∀ s : S, IsPlanar s → evalCube (encode s) p.2 = true →
      ∃ m : CombMap, inducedMap p.2 = some m ∧ eulerChar m.sigma = 2)
    (h_reject : ∀ p ∈ cuts, oracleRejects inducedMap p.2)
    (h_lrat : checkLratProof (baseDB ++ cuts.map (fun p => (p.1, blockingClause p.2))) steps = true) :
    ∀ s : S, ¬ BranchP s := by
  apply cegar_cache_lrat_refutation BranchP encode baseDB
    (cuts.map (fun p => (p.1, blockingClause p.2))) steps h_base _ h_lrat
  intro entry hentry s hs
  obtain ⟨p, hp_mem, rfl⟩ := List.mem_map.mp hentry
  exact disk_oracle_blocking_clause_sound IsPlanar encode inducedMap p.2
    (h_complete p hp_mem) (h_reject p hp_mem) s (h_branch_planar s hs)

/-! ## 3. Concrete Kernel-Verified Non-Planar Torus Obstruction ($K_{3,3}$, $\chi = 0, g = 1$) -/

/--
Explicit 18-dart combinatorial map of the complete bipartite graph $K_{3,3}$ embedded
on the torus $T^2$:
- Part A vertices `{0, 1, 2}` with 3-cycles `(0 2 4)`, `(6 8 10)`, `(12 14 16)`.
- Part B vertices `{3, 4, 5}` with 3-cycles `(1 7 13)`, `(3 9 15)`, `(5 11 17)`.
- `9` undirected edges `{2e, 2e+1}` (`e = 3*i + j` for `i, j ∈ {0, 1, 2}`).
- `3` hexagonal faces of length `6`: `(0 7 8 15 16 5)`, `(2 9 10 17 12 1)`, `(4 11 6 13 14 3)`.
- `(V, E, F) = (6, 9, 3)`, Euler characteristic `χ = 6 - 9 + 3 = 0 = 2 - 2·1` (genus `1`).
-/
def k33TorusSigma : Array Nat :=
  #[2, 7, 4, 9, 0, 11, 8, 13, 10, 15, 6, 17, 14, 1, 16, 3, 12, 5]

def k33TorusMap : CombMap :=
  ⟨k33TorusSigma⟩

/-- Vertex rotation `σ` of `k33TorusMap` as an exact total function on `Fin (2 * 9)`. -/
def k33SigmaFin (d : Fin (2 * 9)) : Fin (2 * 9) :=
  match d.val with
  | 0  => ⟨2,  by decide⟩
  | 1  => ⟨7,  by decide⟩
  | 2  => ⟨4,  by decide⟩
  | 3  => ⟨9,  by decide⟩
  | 4  => ⟨0,  by decide⟩
  | 5  => ⟨11, by decide⟩
  | 6  => ⟨8,  by decide⟩
  | 7  => ⟨13, by decide⟩
  | 8  => ⟨10, by decide⟩
  | 9  => ⟨15, by decide⟩
  | 10 => ⟨6,  by decide⟩
  | 11 => ⟨17, by decide⟩
  | 12 => ⟨14, by decide⟩
  | 13 => ⟨1,  by decide⟩
  | 14 => ⟨16, by decide⟩
  | 15 => ⟨3,  by decide⟩
  | 16 => ⟨12, by decide⟩
  | _  => ⟨5,  by decide⟩

/-- Explicit inverse `σ⁻¹` of `k33SigmaFin` on `Fin (2 * 9)`. -/
def k33SigmaInvFin (d : Fin (2 * 9)) : Fin (2 * 9) :=
  match d.val with
  | 0  => ⟨4,  by decide⟩
  | 1  => ⟨13, by decide⟩
  | 2  => ⟨0,  by decide⟩
  | 3  => ⟨15, by decide⟩
  | 4  => ⟨2,  by decide⟩
  | 5  => ⟨17, by decide⟩
  | 6  => ⟨10, by decide⟩
  | 7  => ⟨1,  by decide⟩
  | 8  => ⟨6,  by decide⟩
  | 9  => ⟨3,  by decide⟩
  | 10 => ⟨8,  by decide⟩
  | 11 => ⟨5,  by decide⟩
  | 12 => ⟨16, by decide⟩
  | 13 => ⟨7,  by decide⟩
  | 14 => ⟨12, by decide⟩
  | 15 => ⟨9,  by decide⟩
  | 16 => ⟨14, by decide⟩
  | _  => ⟨11, by decide⟩

theorem k33SigmaFin_matches_array :
    ∀ d : Fin (2 * 9), (k33SigmaFin d).val = k33TorusMap.sigma[d.val]! := by
  decide

theorem k33SigmaFin_left_inv :
    ∀ d : Fin (2 * 9), k33SigmaInvFin (k33SigmaFin d) = d := by
  decide

theorem k33SigmaFin_right_inv :
    ∀ d : Fin (2 * 9), k33SigmaFin (k33SigmaInvFin d) = d := by
  decide

/-- `k33SigmaFin` is a bijection on `Fin (2 * 9)`. -/
theorem k33SigmaFin_bijective : IsBijective k33SigmaFin := by
  constructor
  · intro x y hxy
    have h := congrArg k33SigmaInvFin hxy
    rw [k33SigmaFin_left_inv, k33SigmaFin_left_inv] at h
    exact h
  · intro y
    exact ⟨k33SigmaInvFin y, k33SigmaFin_right_inv y⟩

/--
**Theorem 6 ($K_{3,3}$ Torus Map Combinatorial Axioms):**
On the 18 darts `Fin (2 * 9)` of `k33TorusMap`:
1. `alphaFin` is an involution (`α(α(d)) = d`),
2. `alphaFin` is fixed-point-free (`α(d) ≠ d`),
3. `facePerm = σ ∘ α` is bijective (by `CombMapInvariants.facePerm_bijective`).
-/
theorem k33TorusMap_comb_axioms :
    (∀ d : Fin (2 * 9), alphaFin (alphaFin d) = d) ∧
    (∀ d : Fin (2 * 9), alphaFin d ≠ d) ∧
    IsBijective (k33SigmaFin ∘ @alphaFin 9) :=
  ⟨fun d => alphaFin_involutive d,
   fun d => alphaFin_no_fixed d,
   facePerm_bijective k33SigmaFin k33SigmaFin_bijective⟩

/--
**Theorem 7 (Kernel-Verified $K_{3,3}$ Torus Obstruction: `V=6, E=9, F=3, χ=0 ≠ 2`):**
Proves purely inside the Lean 4 kernel (`decide`, zero `native_decide`) that
`k33TorusMap` is a valid combinatorial map (`isPermArr = true`) with
`(V, E, F) = (6, 9, 3)` and `eulerChar = 0 ≠ 2`.
-/
theorem k33TorusMap_valid_and_torus :
    k33TorusMap.isValid = true ∧
    k33TorusMap.vef = (6, 9, 3) ∧
    eulerChar k33TorusMap.sigma = 0 ∧
    eulerChar k33TorusMap.sigma ≠ 2 := by
  decide

/-- `k33TorusMap` has orientable genus `g = 1` (not genus 0). -/
theorem k33TorusMap_genus_one :
    ¬ isGenus0Chi 6 9 3 ∧
    (∀ g : Nat, (6 : Int) - (9 : Int) + (3 : Int) = 2 - 2 * (g : Int) → g = 1) := by
  constructor
  · exact euler_nonpos_not_genus0 6 9 3 (by omega)
  · intro g hg
    omega

/--
**Theorem 8 (`DiskPlanarityOracle` Rejects the $K_{3,3}$ Torus Obstruction):**
Any cube whose induced combinatorial map is `k33TorusMap` is rejected by
`DiskPlanarityOracle` (`oracleRejects`), and consequently its blocking clause
is sound for all planar realizations.
-/
theorem k33TorusMap_oracle_rejected (inducedMap : List Lit → Option CombMap)
    (cube : List Lit) (hMap : inducedMap cube = some k33TorusMap) :
    oracleRejects inducedMap cube := by
  unfold oracleRejects
  rw [hMap]
  exact k33TorusMap_valid_and_torus.2.2.2

end Db666

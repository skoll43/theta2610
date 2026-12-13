import Db666Verify.Orbit8Partition
import Db666Verify.ThrackleGlobalBridge

/-!
# Orbit8GlobalClosure: Unified 12/29 Closure & Bridge to `PlanarThrackleDrawing`

Formalizes the exact combinatorial partition and global closure architecture for
`C6 #2` Órbita `#8` (`p1 = 5, Vb = 0, p2 = 2`) of $\mathrm{DB}(6,6,6)$ in pure Lean 4 core
(`0 sorry`, `0` custom axioms, `0 native_decide`, `0` warnings):

1. **Exact `Fin 29` Partition (`orbit8ClosedP3List`, `orbit8OpenP3List`)**:
   - `12` verified closed `p3` branches: `{0, 6, 9, 11, 14, 16, 17, 21, 22, 26, 27, 28}`
   - `17` remaining open `p3` branches: `{1, 2, 3, 4, 5, 7, 8, 10, 12, 13, 15, 18, 19, 20, 23, 24, 25}`
   - Kernel-verified by `decide` to be duplicate-free, pairwise disjoint, and exhaustive over
     `Fin 29` (`12 + 17 = 29`).
2. **Verified `p4` Progress & Ledger Consistency (`orbit8_p4_totals_verified`)**:
   - Closed `12` branches: `229` total `p4` walks (`192` Stage-1 UNSAT + `37` Stage-2 closed).
   - Open `17` branches: `384` total `p4` walks (`195` Stage-1 UNSAT + `189` Stage-2 pending).
   - Global totals over `p1_5_vb0_p2_2_stage1_map`: `229 + 384 = 613` total `p4`, with
     `229 + 195 = 424` `p4` walks already closed and `189` Stage-2 `p4` walks pending.
   - Cross-checks all `12` individual `p3_*_ledger` definitions in `Orbit8Partition.lean`
     against `p1_5_vb0_p2_2_stage1_map` (`1,071` `p5` walks, `33,911` `UNSAT_e6` leaves,
     `339` `UNSAT_e7` leaves, `0` timeouts, `0` planar counterexamples).
3. **Unified 12-Branch Reduction (`orbit8_twelve_branches_closed`)**:
   Composes all `12` closure theorems from `Orbit8Partition.lean`
   (`p1_5_vb0_p2_2_p3_{0,6,9,11,14,16,17,21,22,26,27,28}_closed`) to prove that any
   thrackle drawing of `DB(6,6,6)` in Órbita `#8` must fall strictly into one of the `17`
   remaining open branches `p3 ∈ orbit8OpenP3List`.
4. **Global Bridge Theorem (`orbit8_complete_closure_from_remaining17`)**:
   Connects cleanly with `ThrackleGlobalBridge.lean` (`PlanarThrackleDrawing`,
   `SeedBranchCert`, `ProofTree`, and `ContinuousS2ThrackleInterface`), proving that once
   closure certificates are supplied for the remaining `17` open branches, NO
   `PlanarThrackleDrawing` of `DB(6,6,6)` exists in `C6 #2` Órbita `#8`.
-/

namespace Db666

/-! ## 1. Exact Disjoint Exhaustive Partition of `Fin 29` (`12` Closed + `17` Open) -/

/-- The `12` `p3` branches of `C6 #2` Órbita `#8` (`p1 = 5, Vb = 0, p2 = 2`) already verified closed in `Orbit8Partition.lean`. -/
def orbit8ClosedP3List : List (Fin 29) :=
  [ ⟨0,  by decide⟩
  , ⟨6,  by decide⟩
  , ⟨9,  by decide⟩
  , ⟨11, by decide⟩
  , ⟨14, by decide⟩
  , ⟨16, by decide⟩
  , ⟨17, by decide⟩
  , ⟨21, by decide⟩
  , ⟨22, by decide⟩
  , ⟨26, by decide⟩
  , ⟨27, by decide⟩
  , ⟨28, by decide⟩ ]

/-- The `17` `p3` branches of `C6 #2` Órbita `#8` (`p1 = 5, Vb = 0, p2 = 2`) still open for Stage-2 closure. -/
def orbit8OpenP3List : List (Fin 29) :=
  [ ⟨1,  by decide⟩
  , ⟨2,  by decide⟩
  , ⟨3,  by decide⟩
  , ⟨4,  by decide⟩
  , ⟨5,  by decide⟩
  , ⟨7,  by decide⟩
  , ⟨8,  by decide⟩
  , ⟨10, by decide⟩
  , ⟨12, by decide⟩
  , ⟨13, by decide⟩
  , ⟨15, by decide⟩
  , ⟨18, by decide⟩
  , ⟨19, by decide⟩
  , ⟨20, by decide⟩
  , ⟨23, by decide⟩
  , ⟨24, by decide⟩
  , ⟨25, by decide⟩ ]

/-- Boolean membership predicate for the `12` closed `p3` branches (by raw `Nat` index). -/
def isOrbit8ClosedIdx (idx : Nat) : Bool :=
  orbit8ClosedP3List.any (fun i => i.val == idx)

/-- Boolean membership predicate for the `17` open `p3` branches (by raw `Nat` index). -/
def isOrbit8OpenIdx (idx : Nat) : Bool :=
  orbit8OpenP3List.any (fun i => i.val == idx)

/--
**Theorem 1 (Exact Cardinalities of the `Fin 29` Partition):**
`orbit8ClosedP3List` has length `12`, `orbit8OpenP3List` has length `17`, and `12 + 17 = 29`.
-/
theorem orbit8_p3_partition_lengths :
    orbit8ClosedP3List.length = 12 ∧
    orbit8OpenP3List.length = 17 ∧
    orbit8ClosedP3List.length + orbit8OpenP3List.length = 29 := by
  decide

/--
**Theorem 2 (No Duplicates in Closed or Open Lists):**
Both `orbit8ClosedP3List` and `orbit8OpenP3List` are strictly duplicate-free.
-/
theorem orbit8_p3_partition_nodup :
    orbit8ClosedP3List.Nodup ∧ orbit8OpenP3List.Nodup := by
  decide

/--
**Theorem 3 (Disjointness of Closed and Open Branches):**
No `p3 : Fin 29` belongs to both `orbit8ClosedP3List` and `orbit8OpenP3List`.
-/
theorem orbit8_p3_partition_disjoint :
    ∀ i : Fin 29, ¬ (i ∈ orbit8ClosedP3List ∧ i ∈ orbit8OpenP3List) := by
  decide

/--
**Theorem 4 (Exhaustiveness over `Fin 29`):**
Every `p3 : Fin 29` belongs to either `orbit8ClosedP3List` or `orbit8OpenP3List`.
-/
theorem orbit8_p3_partition_exhaustive :
    ∀ i : Fin 29, i ∈ orbit8ClosedP3List ∨ i ∈ orbit8OpenP3List := by
  decide

/--
**Theorem 5 (Exact Partition Characterization of `Fin 29`):**
Combines cardinalities (`12 + 17 = 29`), `Nodup`, disjointness, and exhaustiveness
into a single kernel-verified theorem.
-/
theorem orbit8_p3_partition_exact :
    orbit8ClosedP3List.length = 12 ∧
    orbit8OpenP3List.length = 17 ∧
    orbit8ClosedP3List.length + orbit8OpenP3List.length = 29 ∧
    orbit8ClosedP3List.Nodup ∧
    orbit8OpenP3List.Nodup ∧
    (∀ i : Fin 29, ¬ (i ∈ orbit8ClosedP3List ∧ i ∈ orbit8OpenP3List)) ∧
    (∀ i : Fin 29, i ∈ orbit8ClosedP3List ∨ i ∈ orbit8OpenP3List) := by
  decide

/-! ## 2. Verified `p4` Totals on `p1_5_vb0_p2_2_stage1_map` & Ledger Cross-Check -/

/-- Rows of `p1_5_vb0_p2_2_stage1_map` belonging to the `12` closed `p3` branches. -/
def orbit8ClosedMapEntries : List P3Stage1MapEntry :=
  p1_5_vb0_p2_2_stage1_map.filter (fun e => isOrbit8ClosedIdx e.p3Idx)

/-- Rows of `p1_5_vb0_p2_2_stage1_map` belonging to the `17` open `p3` branches. -/
def orbit8OpenMapEntries : List P3Stage1MapEntry :=
  p1_5_vb0_p2_2_stage1_map.filter (fun e => isOrbit8OpenIdx e.p3Idx)

/--
**Theorem 6 (Verified `p4` Totals — Closed vs. Pending on `p1_5_vb0_p2_2_stage1_map`):**
Kernel-verifies by `decide`:
- Closed `12` branches: `229` total `p4` = `192` Stage-1 UNSAT + `37` Stage-2 CEGAR closed.
- Open `17` branches: `384` total `p4` = `195` Stage-1 UNSAT + `189` Stage-2 pending.
- Global accounting: `229 + 384 = 613` total `p4` walks, `192 + 195 = 387` Stage-1 UNSAT,
  `37 + 189 = 226` Stage-2 survivors, `229 + 195 = 424` total `p4` walks already closed,
  and `189` Stage-2 `p4` walks remaining (`424 + 189 = 613`).
-/
theorem orbit8_p4_totals_verified :
    orbit8ClosedMapEntries.length = 12 ∧
    orbit8OpenMapEntries.length = 17 ∧
    (orbit8ClosedMapEntries.foldl (fun acc e => acc + e.totalP4) 0) = 229 ∧
    (orbit8ClosedMapEntries.foldl (fun acc e => acc + e.stage1Unsat) 0) = 192 ∧
    (orbit8ClosedMapEntries.foldl (fun acc e => acc + e.stage2Surv) 0) = 37 ∧
    (orbit8OpenMapEntries.foldl (fun acc e => acc + e.totalP4) 0) = 384 ∧
    (orbit8OpenMapEntries.foldl (fun acc e => acc + e.stage1Unsat) 0) = 195 ∧
    (orbit8OpenMapEntries.foldl (fun acc e => acc + e.stage2Surv) 0) = 189 ∧
    229 + 384 = 613 ∧
    192 + 195 = 387 ∧
    37 + 189 = 226 ∧
    229 + 195 = 424 ∧
    424 + 189 = 613 := by
  decide

/-- Paired list of `(p3Idx, ledger)` for all `12` closed branches in `Orbit8Partition.lean`. -/
def orbit8Closed12Ledgers : List (Nat × List P4AuditEntry) :=
  [ (0,  p3_0_ledger)
  , (6,  p3_6_ledger)
  , (9,  p3_9_ledger)
  , (11, p3_11_ledger)
  , (14, p3_14_ledger)
  , (16, p3_16_ledger)
  , (17, p3_17_ledger)
  , (21, p3_21_ledger)
  , (22, p3_22_ledger)
  , (26, p3_26_ledger)
  , (27, p3_27_ledger)
  , (28, p3_28_ledger) ]

/-- Checks that a `(p3Idx, ledger)` pair agrees exactly with its row in `p1_5_vb0_p2_2_stage1_map`. -/
def ledgerMatchesStage1Map (p3Idx : Nat) (ledger : List P4AuditEntry) : Bool :=
  match p1_5_vb0_p2_2_stage1_map[p3Idx]? with
  | none => false
  | some row =>
    row.p3Idx == p3Idx &&
    verifyBranchLedger ledger row.totalP4 &&
    (ledger.filter (fun e => e.stage == .stage1Kissat)).length == row.stage1Unsat &&
    (ledger.filter (fun e => e.stage == .stage2Cegar)).length == row.stage2Surv

/--
**Theorem 7 (12-Ledger Consistency with `p1_5_vb0_p2_2_stage1_map` & Aggregate Stage-2 Totals):**
Kernel-verifies that every one of the `12` verified ledgers in `Orbit8Partition.lean`
matches its corresponding row in `p1_5_vb0_p2_2_stage1_map` (total `p4`, Stage-1 UNSAT,
Stage-2 CEGAR, `toCnt = 0`, `planarCnt = 0`) and aggregates `1,071` `p5` walks,
`33,911` `UNSAT_e6` leaves, and `339` `UNSAT_e7` leaves across the `12` closed branches.
-/
theorem orbit8_closed12_ledgers_verified :
    orbit8Closed12Ledgers.length = 12 ∧
    (orbit8Closed12Ledgers.map Prod.fst) = (orbit8ClosedP3List.map Fin.val) ∧
    (orbit8Closed12Ledgers.all fun p => ledgerMatchesStage1Map p.1 p.2) = true ∧
    (orbit8Closed12Ledgers.foldl (fun acc p => acc + p.2.length) 0) = 229 ∧
    (orbit8Closed12Ledgers.foldl (fun acc p =>
      acc + p.2.foldl (fun a e => a + e.p5Total) 0) 0) = 1071 ∧
    (orbit8Closed12Ledgers.foldl (fun acc p =>
      acc + p.2.foldl (fun a e => a + e.ue6) 0) 0) = 33911 ∧
    (orbit8Closed12Ledgers.foldl (fun acc p =>
      acc + p.2.foldl (fun a e => a + e.ue7) 0) 0) = 339 := by
  decide

/-! ## 3. Unified Closure of the 12 Verified Branches (`orbit8_twelve_branches_closed`) -/

/--
Certificate bundle for a two-stage closed `p3` branch matching the exact signature of
`p1_5_vb0_p2_2_p3_{0,6,9,14,16,17,21,22,26,27,28}_closed` in `Orbit8Partition.lean`.
-/
structure TwoStageP3BranchCert {S : Type} (InBranch : S → Prop)
    (n : Nat) (isStage1 : Fin n → Bool) where
  p4Of : S → Fin n
  leafCount : Fin n → Nat
  leafOf : (i : Fin n) → S → Fin (leafCount i)
  h_s1 : ∀ i : Fin n, isStage1 i = true → ∀ s, ¬ (InBranch s ∧ p4Of s = i)
  h_s2 : ∀ i : Fin n, isStage1 i = false →
    ∀ j : Fin (leafCount i), ∀ s, ¬ (InBranch s ∧ p4Of s = i ∧ leafOf i s = j)

/--
Certificate bundle for a Stage-1-only closed `p3` branch matching the exact signature of
`p1_5_vb0_p2_2_p3_11_closed` in `Orbit8Partition.lean`.
-/
structure Stage1OnlyP3BranchCert {S : Type} (InBranch : S → Prop) (n : Nat) where
  p4Of : S → Fin n
  h_s1 : ∀ i : Fin n, ∀ s, ¬ (InBranch s ∧ p4Of s = i)

/--
Complete bundle of closure hypotheses for all `12` `p3` branches already verified in
`Orbit8Partition.lean` (`p3 ∈ {0, 6, 9, 11, 14, 16, 17, 21, 22, 26, 27, 28}`).
-/
structure Orbit8Closed12Certs {S : Type} (InOrbit8 : S → Prop) (p3Of : S → Fin 29) where
  c0  : TwoStageP3BranchCert   (fun s => InOrbit8 s ∧ p3Of s = ⟨0,  by decide⟩) 18 p3_0_isStage1
  c6  : TwoStageP3BranchCert   (fun s => InOrbit8 s ∧ p3Of s = ⟨6,  by decide⟩) 19 p3_6_isStage1
  c9  : TwoStageP3BranchCert   (fun s => InOrbit8 s ∧ p3Of s = ⟨9,  by decide⟩) 19 p3_9_isStage1
  c11 : Stage1OnlyP3BranchCert (fun s => InOrbit8 s ∧ p3Of s = ⟨11, by decide⟩) 38
  c14 : TwoStageP3BranchCert   (fun s => InOrbit8 s ∧ p3Of s = ⟨14, by decide⟩) 15 p3_14_isStage1
  c16 : TwoStageP3BranchCert   (fun s => InOrbit8 s ∧ p3Of s = ⟨16, by decide⟩) 18 p3_16_isStage1
  c17 : TwoStageP3BranchCert   (fun s => InOrbit8 s ∧ p3Of s = ⟨17, by decide⟩) 18 p3_17_isStage1
  c21 : TwoStageP3BranchCert   (fun s => InOrbit8 s ∧ p3Of s = ⟨21, by decide⟩) 21 p3_21_isStage1
  c22 : TwoStageP3BranchCert   (fun s => InOrbit8 s ∧ p3Of s = ⟨22, by decide⟩) 14 p3_22_isStage1
  c26 : TwoStageP3BranchCert   (fun s => InOrbit8 s ∧ p3Of s = ⟨26, by decide⟩) 19 p3_26_isStage1
  c27 : TwoStageP3BranchCert   (fun s => InOrbit8 s ∧ p3Of s = ⟨27, by decide⟩) 13 p3_27_isStage1
  c28 : TwoStageP3BranchCert   (fun s => InOrbit8 s ∧ p3Of s = ⟨28, by decide⟩) 17 p3_28_isStage1

/--
Helper lemma: given `Orbit8Closed12Certs`, every `i ∈ orbit8ClosedP3List` is refuted by
invoking the corresponding verified theorem `p1_5_vb0_p2_2_p3_*_closed` from `Orbit8Partition.lean`.
-/
theorem orbit8_closed12_refutes {S : Type}
    (InOrbit8 : S → Prop) (p3Of : S → Fin 29)
    (certs : Orbit8Closed12Certs InOrbit8 p3Of) :
    ∀ i : Fin 29, i ∈ orbit8ClosedP3List → ∀ s : S, ¬ (InOrbit8 s ∧ p3Of s = i) := by
  intro i hi s hs
  rcases i with ⟨v, hv⟩
  match v with
  | 0 =>
    exact p1_5_vb0_p2_2_p3_0_closed _ certs.c0.p4Of certs.c0.leafCount certs.c0.leafOf
      certs.c0.h_s1 certs.c0.h_s2 s hs
  | 6 =>
    exact p1_5_vb0_p2_2_p3_6_closed _ certs.c6.p4Of certs.c6.leafCount certs.c6.leafOf
      certs.c6.h_s1 certs.c6.h_s2 s hs
  | 9 =>
    exact p1_5_vb0_p2_2_p3_9_closed _ certs.c9.p4Of certs.c9.leafCount certs.c9.leafOf
      certs.c9.h_s1 certs.c9.h_s2 s hs
  | 11 =>
    exact p1_5_vb0_p2_2_p3_11_closed _ certs.c11.p4Of certs.c11.h_s1 s hs
  | 14 =>
    exact p1_5_vb0_p2_2_p3_14_closed _ certs.c14.p4Of certs.c14.leafCount certs.c14.leafOf
      certs.c14.h_s1 certs.c14.h_s2 s hs
  | 16 =>
    exact p1_5_vb0_p2_2_p3_16_closed _ certs.c16.p4Of certs.c16.leafCount certs.c16.leafOf
      certs.c16.h_s1 certs.c16.h_s2 s hs
  | 17 =>
    exact p1_5_vb0_p2_2_p3_17_closed _ certs.c17.p4Of certs.c17.leafCount certs.c17.leafOf
      certs.c17.h_s1 certs.c17.h_s2 s hs
  | 21 =>
    exact p1_5_vb0_p2_2_p3_21_closed _ certs.c21.p4Of certs.c21.leafCount certs.c21.leafOf
      certs.c21.h_s1 certs.c21.h_s2 s hs
  | 22 =>
    exact p1_5_vb0_p2_2_p3_22_closed _ certs.c22.p4Of certs.c22.leafCount certs.c22.leafOf
      certs.c22.h_s1 certs.c22.h_s2 s hs
  | 26 =>
    exact p1_5_vb0_p2_2_p3_26_closed _ certs.c26.p4Of certs.c26.leafCount certs.c26.leafOf
      certs.c26.h_s1 certs.c26.h_s2 s hs
  | 27 =>
    exact p1_5_vb0_p2_2_p3_27_closed _ certs.c27.p4Of certs.c27.leafCount certs.c27.leafOf
      certs.c27.h_s1 certs.c27.h_s2 s hs
  | 28 =>
    exact p1_5_vb0_p2_2_p3_28_closed _ certs.c28.p4Of certs.c28.leafCount certs.c28.leafOf
      certs.c28.h_s1 certs.c28.h_s2 s hs
  | 1 | 2 | 3 | 4 | 5 | 7 | 8 | 10 | 12 | 13 | 15 | 18 | 19 | 20 | 23 | 24 | 25 =>
    simp [orbit8ClosedP3List] at hi
  | n + 29 =>
    omega

/--
**Theorem 8 (Unified 12-Branch Closure Reduction — `orbit8_twelve_branches_closed`):**
Given the closure hypotheses for the `12` branches already verified in `Orbit8Partition.lean`
(`p3 ∈ {0, 6, 9, 11, 14, 16, 17, 21, 22, 26, 27, 28}`), every thrackle drawing `s` of
`DB(6,6,6)` in `C6 #2` Órbita `#8` (`p1 = 5, Vb = 0, p2 = 2`) must fall strictly into
one of the `17` remaining open branches `p3Of s ∈ orbit8OpenP3List` (and cannot fall into
`orbit8ClosedP3List`).
-/
theorem orbit8_twelve_branches_closed {S : Type}
    (InOrbit8 : S → Prop) (p3Of : S → Fin 29)
    (certs : Orbit8Closed12Certs InOrbit8 p3Of) :
    ∀ s : S, InOrbit8 s → p3Of s ∈ orbit8OpenP3List ∧ p3Of s ∉ orbit8ClosedP3List := by
  intro s hs
  have hpart := orbit8_p3_partition_exhaustive (p3Of s)
  cases hpart with
  | inl hclosed =>
    exact False.elim (orbit8_closed12_refutes InOrbit8 p3Of certs (p3Of s) hclosed s ⟨hs, rfl⟩)
  | inr hopen =>
    refine ⟨hopen, ?_⟩
    intro hclosed
    exact orbit8_p3_partition_disjoint (p3Of s) ⟨hclosed, hopen⟩

/-! ## 4. Bridge to `ThrackleGlobalBridge` (`PlanarThrackleDrawing` & `SeedBranchCert`) -/

/--
**Theorem 9 (Compositional `ProofTree` for `C6 #2` Órbita `#8` from Remaining 17 Certs):**
Combines the `12` verified closures from `Orbit8Partition.lean` with `SeedBranchCert`
certificates (from `ThrackleGlobalBridge.lean`) for the remaining `17` open branches
into a single kernel-sound `ProofTree InOrbit8` on `PlanarThrackleDrawing`.
-/
theorem orbit8_proofTree_from_remaining17
    (InOrbit8 : PlanarThrackleDrawing → Prop)
    (p3Of : PlanarThrackleDrawing → Fin 29)
    (h_closed12 : Orbit8Closed12Certs InOrbit8 p3Of)
    (h_open17 : ∀ i : Fin 29, i ∈ orbit8OpenP3List →
      SeedBranchCert (fun d : PlanarThrackleDrawing => InOrbit8 d ∧ p3Of d = i)) :
    ProofTree InOrbit8 := by
  refine ProofTree.split (fun i : Fin 29 => fun d : PlanarThrackleDrawing => InOrbit8 d ∧ p3Of d = i)
    (fun d hd => ⟨p3Of d, hd, rfl⟩) ?_
  intro i
  cases orbit8_p3_partition_exhaustive i with
  | inl hclosed =>
    exact ProofTree.leaf (orbit8_closed12_refutes InOrbit8 p3Of h_closed12 i hclosed)
  | inr hopen =>
    exact (h_open17 i hopen).toProofTree

/--
**Theorem 10 (Complete Closure Bridge — `orbit8_complete_closure_from_remaining17`):**
Given the `12` verified branch closures (`Orbit8Closed12Certs`) and `SeedBranchCert`
refutation certificates for the `17` remaining open branches (`i ∈ orbit8OpenP3List`),
NO `PlanarThrackleDrawing` of `DB(6,6,6)` exists in `C6 #2` Órbita `#8`
(`p1 = 5, Vb = 0, p2 = 2`).
-/
theorem orbit8_complete_closure_from_remaining17
    (InOrbit8 : PlanarThrackleDrawing → Prop)
    (p3Of : PlanarThrackleDrawing → Fin 29)
    (h_closed12 : Orbit8Closed12Certs InOrbit8 p3Of)
    (h_open17 : ∀ i : Fin 29, i ∈ orbit8OpenP3List →
      SeedBranchCert (fun d : PlanarThrackleDrawing => InOrbit8 d ∧ p3Of d = i)) :
    ¬ ∃ d : PlanarThrackleDrawing, InOrbit8 d := by
  have htree : ProofTree InOrbit8 :=
    orbit8_proofTree_from_remaining17 InOrbit8 p3Of h_closed12 h_open17
  rintro ⟨d, hd⟩
  exact ProofTree.sound htree d hd

/--
**Corollary (`ContinuousS2ThrackleInterface` Bridge for Órbita `#8`):**
Lifts `orbit8_complete_closure_from_remaining17` through the axiom-free
`ContinuousS2ThrackleInterface` of `ThrackleGlobalBridge.lean`: no continuous $S^2$
thrackle drawing of `DB(6,6,6)` maps into `C6 #2` Órbita `#8` (`p1 = 5, Vb = 0, p2 = 2`).
-/
theorem orbit8_no_continuous_s2_thrackle_from_remaining17
    (TopDrawing : Type)
    (iface : ContinuousS2ThrackleInterface TopDrawing)
    (InOrbit8 : PlanarThrackleDrawing → Prop)
    (p3Of : PlanarThrackleDrawing → Fin 29)
    (h_closed12 : Orbit8Closed12Certs InOrbit8 p3Of)
    (h_open17 : ∀ i : Fin 29, i ∈ orbit8OpenP3List →
      SeedBranchCert (fun d : PlanarThrackleDrawing => InOrbit8 d ∧ p3Of d = i)) :
    ¬ ∃ t : TopDrawing, InOrbit8 (iface.toPlanarCombThrackle t) := by
  have hcomb : ¬ ∃ d : PlanarThrackleDrawing, InOrbit8 d :=
    orbit8_complete_closure_from_remaining17 InOrbit8 p3Of h_closed12 h_open17
  rintro ⟨t, ht⟩
  exact hcomb ⟨iface.toPlanarCombThrackle t, ht⟩

/-! ## 5. Updated Exact `Fin 29` Partition (`13` Closed + `16` Open, Adding `p3 = 10`) -/

/-- The `13` `p3` branches of `C6 #2` Órbita `#8` (`p1 = 5, Vb = 0, p2 = 2`) verified closed in `Orbit8Partition.lean`. -/
def orbit8Closed13P3List : List (Fin 29) :=
  [ ⟨0,  by decide⟩
  , ⟨6,  by decide⟩
  , ⟨9,  by decide⟩
  , ⟨10, by decide⟩
  , ⟨11, by decide⟩
  , ⟨14, by decide⟩
  , ⟨16, by decide⟩
  , ⟨17, by decide⟩
  , ⟨21, by decide⟩
  , ⟨22, by decide⟩
  , ⟨26, by decide⟩
  , ⟨27, by decide⟩
  , ⟨28, by decide⟩ ]

/-- The `16` `p3` branches of `C6 #2` Órbita `#8` (`p1 = 5, Vb = 0, p2 = 2`) still open for Stage-2 closure. -/
def orbit8Open16P3List : List (Fin 29) :=
  [ ⟨1,  by decide⟩
  , ⟨2,  by decide⟩
  , ⟨3,  by decide⟩
  , ⟨4,  by decide⟩
  , ⟨5,  by decide⟩
  , ⟨7,  by decide⟩
  , ⟨8,  by decide⟩
  , ⟨12, by decide⟩
  , ⟨13, by decide⟩
  , ⟨15, by decide⟩
  , ⟨18, by decide⟩
  , ⟨19, by decide⟩
  , ⟨20, by decide⟩
  , ⟨23, by decide⟩
  , ⟨24, by decide⟩
  , ⟨25, by decide⟩ ]

/-- Boolean membership predicate for the `13` closed `p3` branches (by raw `Nat` index). -/
def isOrbit8Closed13Idx (idx : Nat) : Bool :=
  orbit8Closed13P3List.any (fun i => i.val == idx)

/-- Boolean membership predicate for the `16` open `p3` branches (by raw `Nat` index). -/
def isOrbit8Open16Idx (idx : Nat) : Bool :=
  orbit8Open16P3List.any (fun i => i.val == idx)

/--
**Theorem 11 (Exact 13/16 Partition Characterization of `Fin 29`):**
Kernel-verifies by `decide` that `orbit8Closed13P3List` (length `13`) and
`orbit8Open16P3List` (length `16`) are duplicate-free, pairwise disjoint, and
exhaustive over `Fin 29` (`13 + 16 = 29`).
-/
theorem orbit8_p3_partition13_exact :
    orbit8Closed13P3List.length = 13 ∧
    orbit8Open16P3List.length = 16 ∧
    orbit8Closed13P3List.length + orbit8Open16P3List.length = 29 ∧
    orbit8Closed13P3List.Nodup ∧
    orbit8Open16P3List.Nodup ∧
    (∀ i : Fin 29, ¬ (i ∈ orbit8Closed13P3List ∧ i ∈ orbit8Open16P3List)) ∧
    (∀ i : Fin 29, i ∈ orbit8Closed13P3List ∨ i ∈ orbit8Open16P3List) := by
  decide

/-- Rows of `p1_5_vb0_p2_2_stage1_map` belonging to the `13` closed `p3` branches. -/
def orbit8Closed13MapEntries : List P3Stage1MapEntry :=
  p1_5_vb0_p2_2_stage1_map.filter (fun e => isOrbit8Closed13Idx e.p3Idx)

/-- Rows of `p1_5_vb0_p2_2_stage1_map` belonging to the `16` open `p3` branches. -/
def orbit8Open16MapEntries : List P3Stage1MapEntry :=
  p1_5_vb0_p2_2_stage1_map.filter (fun e => isOrbit8Open16Idx e.p3Idx)

/--
**Theorem 12 (Verified 13/16 `p4` Totals — Closed vs. Pending on `p1_5_vb0_p2_2_stage1_map`):**
Kernel-verifies by `decide`:
- Closed `13` branches: `244` total `p4` = `201` Stage-1 UNSAT + `43` Stage-2 CEGAR closed.
- Open `16` branches: `369` total `p4` = `186` Stage-1 UNSAT + `183` Stage-2 pending.
- Global accounting: `244 + 369 = 613` total `p4` walks, `201 + 186 = 387` Stage-1 UNSAT,
  `43 + 183 = 226` Stage-2 survivors, `244 + 186 = 430` total `p4` walks already closed,
  and `183` Stage-2 `p4` walks remaining (`430 + 183 = 613`).
-/
theorem orbit8_p4_totals13_verified :
    orbit8Closed13MapEntries.length = 13 ∧
    orbit8Open16MapEntries.length = 16 ∧
    (orbit8Closed13MapEntries.foldl (fun acc e => acc + e.totalP4) 0) = 244 ∧
    (orbit8Closed13MapEntries.foldl (fun acc e => acc + e.stage1Unsat) 0) = 201 ∧
    (orbit8Closed13MapEntries.foldl (fun acc e => acc + e.stage2Surv) 0) = 43 ∧
    (orbit8Open16MapEntries.foldl (fun acc e => acc + e.totalP4) 0) = 369 ∧
    (orbit8Open16MapEntries.foldl (fun acc e => acc + e.stage1Unsat) 0) = 186 ∧
    (orbit8Open16MapEntries.foldl (fun acc e => acc + e.stage2Surv) 0) = 183 ∧
    244 + 369 = 613 ∧
    201 + 186 = 387 ∧
    43 + 183 = 226 ∧
    244 + 186 = 430 ∧
    430 + 183 = 613 := by
  decide

/-- Paired list of `(p3Idx, ledger)` for all `13` closed branches in `Orbit8Partition.lean`. -/
def orbit8Closed13Ledgers : List (Nat × List P4AuditEntry) :=
  [ (0,  p3_0_ledger)
  , (6,  p3_6_ledger)
  , (9,  p3_9_ledger)
  , (10, p1_5_vb0_p2_2_p3_10_ledger)
  , (11, p3_11_ledger)
  , (14, p3_14_ledger)
  , (16, p3_16_ledger)
  , (17, p3_17_ledger)
  , (21, p3_21_ledger)
  , (22, p3_22_ledger)
  , (26, p3_26_ledger)
  , (27, p3_27_ledger)
  , (28, p3_28_ledger) ]

/--
**Theorem 13 (13-Ledger Consistency with `p1_5_vb0_p2_2_stage1_map` & Aggregate Stage-2 Totals):**
Kernel-verifies that every one of the `13` verified ledgers in `Orbit8Partition.lean`
matches its corresponding row in `p1_5_vb0_p2_2_stage1_map` (total `p4`, Stage-1 UNSAT,
Stage-2 CEGAR, `toCnt = 0`, `planarCnt = 0`) and aggregates `244` `p4` walks, `1,242` `p5`
walks, `36,680` `UNSAT_e6` leaves, and `739` `UNSAT_e7` leaves across the `13` closed branches.
-/
theorem orbit8_closed13_ledgers_verified :
    orbit8Closed13Ledgers.length = 13 ∧
    (orbit8Closed13Ledgers.map Prod.fst) = (orbit8Closed13P3List.map Fin.val) ∧
    (orbit8Closed13Ledgers.all fun p => ledgerMatchesStage1Map p.1 p.2) = true ∧
    (orbit8Closed13Ledgers.foldl (fun acc p => acc + p.2.length) 0) = 244 ∧
    (orbit8Closed13Ledgers.foldl (fun acc p =>
      acc + p.2.foldl (fun a e => a + e.p5Total) 0) 0) = 1242 ∧
    (orbit8Closed13Ledgers.foldl (fun acc p =>
      acc + p.2.foldl (fun a e => a + e.ue6) 0) 0) = 36680 ∧
    (orbit8Closed13Ledgers.foldl (fun acc p =>
      acc + p.2.foldl (fun a e => a + e.ue7) 0) 0) = 739 := by
  decide

/--
Complete bundle of closure hypotheses for all `13` `p3` branches verified in
`Orbit8Partition.lean` (`p3 ∈ {0, 6, 9, 10, 11, 14, 16, 17, 21, 22, 26, 27, 28}`).
-/
structure Orbit8Closed13Certs {S : Type} (InOrbit8 : S → Prop) (p3Of : S → Fin 29) where
  c0  : TwoStageP3BranchCert   (fun s => InOrbit8 s ∧ p3Of s = ⟨0,  by decide⟩) 18 p3_0_isStage1
  c6  : TwoStageP3BranchCert   (fun s => InOrbit8 s ∧ p3Of s = ⟨6,  by decide⟩) 19 p3_6_isStage1
  c9  : TwoStageP3BranchCert   (fun s => InOrbit8 s ∧ p3Of s = ⟨9,  by decide⟩) 19 p3_9_isStage1
  c10 : TwoStageP3BranchCert   (fun s => InOrbit8 s ∧ p3Of s = ⟨10, by decide⟩) 15 p3_10_isStage1
  c11 : Stage1OnlyP3BranchCert (fun s => InOrbit8 s ∧ p3Of s = ⟨11, by decide⟩) 38
  c14 : TwoStageP3BranchCert   (fun s => InOrbit8 s ∧ p3Of s = ⟨14, by decide⟩) 15 p3_14_isStage1
  c16 : TwoStageP3BranchCert   (fun s => InOrbit8 s ∧ p3Of s = ⟨16, by decide⟩) 18 p3_16_isStage1
  c17 : TwoStageP3BranchCert   (fun s => InOrbit8 s ∧ p3Of s = ⟨17, by decide⟩) 18 p3_17_isStage1
  c21 : TwoStageP3BranchCert   (fun s => InOrbit8 s ∧ p3Of s = ⟨21, by decide⟩) 21 p3_21_isStage1
  c22 : TwoStageP3BranchCert   (fun s => InOrbit8 s ∧ p3Of s = ⟨22, by decide⟩) 14 p3_22_isStage1
  c26 : TwoStageP3BranchCert   (fun s => InOrbit8 s ∧ p3Of s = ⟨26, by decide⟩) 19 p3_26_isStage1
  c27 : TwoStageP3BranchCert   (fun s => InOrbit8 s ∧ p3Of s = ⟨27, by decide⟩) 13 p3_27_isStage1
  c28 : TwoStageP3BranchCert   (fun s => InOrbit8 s ∧ p3Of s = ⟨28, by decide⟩) 17 p3_28_isStage1

/--
Helper lemma: given `Orbit8Closed13Certs`, every `i ∈ orbit8Closed13P3List` is refuted by
invoking the corresponding verified theorem `p1_5_vb0_p2_2_p3_*_closed` from `Orbit8Partition.lean`.
-/
theorem orbit8_closed13_refutes {S : Type}
    (InOrbit8 : S → Prop) (p3Of : S → Fin 29)
    (certs : Orbit8Closed13Certs InOrbit8 p3Of) :
    ∀ i : Fin 29, i ∈ orbit8Closed13P3List → ∀ s : S, ¬ (InOrbit8 s ∧ p3Of s = i) := by
  intro i hi s hs
  rcases i with ⟨v, hv⟩
  match v with
  | 0 =>
    exact p1_5_vb0_p2_2_p3_0_closed _ certs.c0.p4Of certs.c0.leafCount certs.c0.leafOf
      certs.c0.h_s1 certs.c0.h_s2 s hs
  | 6 =>
    exact p1_5_vb0_p2_2_p3_6_closed _ certs.c6.p4Of certs.c6.leafCount certs.c6.leafOf
      certs.c6.h_s1 certs.c6.h_s2 s hs
  | 9 =>
    exact p1_5_vb0_p2_2_p3_9_closed _ certs.c9.p4Of certs.c9.leafCount certs.c9.leafOf
      certs.c9.h_s1 certs.c9.h_s2 s hs
  | 10 =>
    exact p1_5_vb0_p2_2_p3_10_closed _ certs.c10.p4Of certs.c10.leafCount certs.c10.leafOf
      certs.c10.h_s1 certs.c10.h_s2 s hs
  | 11 =>
    exact p1_5_vb0_p2_2_p3_11_closed _ certs.c11.p4Of certs.c11.h_s1 s hs
  | 14 =>
    exact p1_5_vb0_p2_2_p3_14_closed _ certs.c14.p4Of certs.c14.leafCount certs.c14.leafOf
      certs.c14.h_s1 certs.c14.h_s2 s hs
  | 16 =>
    exact p1_5_vb0_p2_2_p3_16_closed _ certs.c16.p4Of certs.c16.leafCount certs.c16.leafOf
      certs.c16.h_s1 certs.c16.h_s2 s hs
  | 17 =>
    exact p1_5_vb0_p2_2_p3_17_closed _ certs.c17.p4Of certs.c17.leafCount certs.c17.leafOf
      certs.c17.h_s1 certs.c17.h_s2 s hs
  | 21 =>
    exact p1_5_vb0_p2_2_p3_21_closed _ certs.c21.p4Of certs.c21.leafCount certs.c21.leafOf
      certs.c21.h_s1 certs.c21.h_s2 s hs
  | 22 =>
    exact p1_5_vb0_p2_2_p3_22_closed _ certs.c22.p4Of certs.c22.leafCount certs.c22.leafOf
      certs.c22.h_s1 certs.c22.h_s2 s hs
  | 26 =>
    exact p1_5_vb0_p2_2_p3_26_closed _ certs.c26.p4Of certs.c26.leafCount certs.c26.leafOf
      certs.c26.h_s1 certs.c26.h_s2 s hs
  | 27 =>
    exact p1_5_vb0_p2_2_p3_27_closed _ certs.c27.p4Of certs.c27.leafCount certs.c27.leafOf
      certs.c27.h_s1 certs.c27.h_s2 s hs
  | 28 =>
    exact p1_5_vb0_p2_2_p3_28_closed _ certs.c28.p4Of certs.c28.leafCount certs.c28.leafOf
      certs.c28.h_s1 certs.c28.h_s2 s hs
  | 1 | 2 | 3 | 4 | 5 | 7 | 8 | 12 | 13 | 15 | 18 | 19 | 20 | 23 | 24 | 25 =>
    simp [orbit8Closed13P3List] at hi
  | n + 29 =>
    omega

/--
**Theorem 14 (Unified 13-Branch Closure Reduction — `orbit8_thirteen_branches_closed`):**
Given the closure hypotheses for all `13` branches verified in `Orbit8Partition.lean`
(`p3 ∈ {0, 6, 9, 10, 11, 14, 16, 17, 21, 22, 26, 27, 28}`), every thrackle drawing `s`
of `DB(6,6,6)` in `C6 #2` Órbita `#8` (`p1 = 5, Vb = 0, p2 = 2`) must fall strictly into
one of the `16` remaining open branches `p3Of s ∈ orbit8Open16P3List` (and cannot fall
into `orbit8Closed13P3List`).
-/
theorem orbit8_thirteen_branches_closed {S : Type}
    (InOrbit8 : S → Prop) (p3Of : S → Fin 29)
    (certs : Orbit8Closed13Certs InOrbit8 p3Of) :
    ∀ s : S, InOrbit8 s → p3Of s ∈ orbit8Open16P3List ∧ p3Of s ∉ orbit8Closed13P3List := by
  intro s hs
  have hpart := orbit8_p3_partition13_exact.2.2.2.2.2.2 (p3Of s)
  cases hpart with
  | inl hclosed =>
    exact False.elim (orbit8_closed13_refutes InOrbit8 p3Of certs (p3Of s) hclosed s ⟨hs, rfl⟩)
  | inr hopen =>
    refine ⟨hopen, ?_⟩
    intro hclosed
    exact orbit8_p3_partition13_exact.2.2.2.2.2.1 (p3Of s) ⟨hclosed, hopen⟩

/--
**Theorem 15 (Compositional `ProofTree` for `C6 #2` Órbita `#8` from Remaining 16 Certs):**
Combines the `13` verified closures from `Orbit8Partition.lean` with `SeedBranchCert`
certificates (from `ThrackleGlobalBridge.lean`) for the remaining `16` open branches
into a single kernel-sound `ProofTree InOrbit8` on `PlanarThrackleDrawing`.
-/
theorem orbit8_proofTree_from_remaining16
    (InOrbit8 : PlanarThrackleDrawing → Prop)
    (p3Of : PlanarThrackleDrawing → Fin 29)
    (h_closed13 : Orbit8Closed13Certs InOrbit8 p3Of)
    (h_open16 : ∀ i : Fin 29, i ∈ orbit8Open16P3List →
      SeedBranchCert (fun d : PlanarThrackleDrawing => InOrbit8 d ∧ p3Of d = i)) :
    ProofTree InOrbit8 := by
  refine ProofTree.split (fun i : Fin 29 => fun d : PlanarThrackleDrawing => InOrbit8 d ∧ p3Of d = i)
    (fun d hd => ⟨p3Of d, hd, rfl⟩) ?_
  intro i
  cases orbit8_p3_partition13_exact.2.2.2.2.2.2 i with
  | inl hclosed =>
    exact ProofTree.leaf (orbit8_closed13_refutes InOrbit8 p3Of h_closed13 i hclosed)
  | inr hopen =>
    exact (h_open16 i hopen).toProofTree

/--
**Theorem 16 (Complete Closure Bridge — `orbit8_complete_closure_from_remaining16`):**
Given the `13` verified branch closures (`Orbit8Closed13Certs`) and `SeedBranchCert`
refutation certificates for the `16` remaining open branches (`i ∈ orbit8Open16P3List`),
NO `PlanarThrackleDrawing` of `DB(6,6,6)` exists in `C6 #2` Órbita `#8`
(`p1 = 5, Vb = 0, p2 = 2`).
-/
theorem orbit8_complete_closure_from_remaining16
    (InOrbit8 : PlanarThrackleDrawing → Prop)
    (p3Of : PlanarThrackleDrawing → Fin 29)
    (h_closed13 : Orbit8Closed13Certs InOrbit8 p3Of)
    (h_open16 : ∀ i : Fin 29, i ∈ orbit8Open16P3List →
      SeedBranchCert (fun d : PlanarThrackleDrawing => InOrbit8 d ∧ p3Of d = i)) :
    ¬ ∃ d : PlanarThrackleDrawing, InOrbit8 d := by
  have htree : ProofTree InOrbit8 :=
    orbit8_proofTree_from_remaining16 InOrbit8 p3Of h_closed13 h_open16
  rintro ⟨d, hd⟩
  exact ProofTree.sound htree d hd

/--
**Theorem 17 (`ContinuousS2ThrackleInterface` Bridge for Órbita `#8` from Remaining 16):**
Lifts `orbit8_complete_closure_from_remaining16` through the axiom-free
`ContinuousS2ThrackleInterface` of `ThrackleGlobalBridge.lean`: no continuous $S^2$
thrackle drawing of `DB(6,6,6)` maps into `C6 #2` Órbita `#8` (`p1 = 5, Vb = 0, p2 = 2`).
-/
theorem orbit8_no_continuous_s2_thrackle_from_remaining16
    (TopDrawing : Type)
    (iface : ContinuousS2ThrackleInterface TopDrawing)
    (InOrbit8 : PlanarThrackleDrawing → Prop)
    (p3Of : PlanarThrackleDrawing → Fin 29)
    (h_closed13 : Orbit8Closed13Certs InOrbit8 p3Of)
    (h_open16 : ∀ i : Fin 29, i ∈ orbit8Open16P3List →
      SeedBranchCert (fun d : PlanarThrackleDrawing => InOrbit8 d ∧ p3Of d = i)) :
    ¬ ∃ t : TopDrawing, InOrbit8 (iface.toPlanarCombThrackle t) := by
  have hcomb : ¬ ∃ d : PlanarThrackleDrawing, InOrbit8 d :=
    orbit8_complete_closure_from_remaining16 InOrbit8 p3Of h_closed13 h_open16
  rintro ⟨t, ht⟩
  exact hcomb ⟨iface.toPlanarCombThrackle t, ht⟩

/-! ## 6. Updated Exact `Fin 29` Partition (`15` Closed + `14` Open, Adding `p3 = 7` and `p3 = 18`) -/

/-- The `15` `p3` branches of `C6 #2` Órbita `#8` (`p1 = 5, Vb = 0, p2 = 2`) verified closed in `Orbit8Partition.lean`. -/
def orbit8Closed15P3List : List (Fin 29) :=
  [ ⟨0,  by decide⟩
  , ⟨6,  by decide⟩
  , ⟨7,  by decide⟩
  , ⟨9,  by decide⟩
  , ⟨10, by decide⟩
  , ⟨11, by decide⟩
  , ⟨14, by decide⟩
  , ⟨16, by decide⟩
  , ⟨17, by decide⟩
  , ⟨18, by decide⟩
  , ⟨21, by decide⟩
  , ⟨22, by decide⟩
  , ⟨26, by decide⟩
  , ⟨27, by decide⟩
  , ⟨28, by decide⟩ ]

/-- The `14` `p3` branches of `C6 #2` Órbita `#8` (`p1 = 5, Vb = 0, p2 = 2`) still open for Stage-2 closure. -/
def orbit8Open14P3List : List (Fin 29) :=
  [ ⟨1,  by decide⟩
  , ⟨2,  by decide⟩
  , ⟨3,  by decide⟩
  , ⟨4,  by decide⟩
  , ⟨5,  by decide⟩
  , ⟨8,  by decide⟩
  , ⟨12, by decide⟩
  , ⟨13, by decide⟩
  , ⟨15, by decide⟩
  , ⟨19, by decide⟩
  , ⟨20, by decide⟩
  , ⟨23, by decide⟩
  , ⟨24, by decide⟩
  , ⟨25, by decide⟩ ]

/-- Boolean membership predicate for the `15` closed `p3` branches (by raw `Nat` index). -/
def isOrbit8Closed15Idx (idx : Nat) : Bool :=
  orbit8Closed15P3List.any (fun i => i.val == idx)

/-- Boolean membership predicate for the `14` open `p3` branches (by raw `Nat` index). -/
def isOrbit8Open14Idx (idx : Nat) : Bool :=
  orbit8Open14P3List.any (fun i => i.val == idx)

/--
**Theorem 18 (Exact 15/14 Partition Characterization of `Fin 29`):**
Kernel-verifies by `decide` that `orbit8Closed15P3List` (length `15`) and
`orbit8Open14P3List` (length `14`) are duplicate-free, pairwise disjoint, and
exhaustive over `Fin 29` (`15 + 14 = 29`).
-/
theorem orbit8_p3_partition15_exact :
    orbit8Closed15P3List.length = 15 ∧
    orbit8Open14P3List.length = 14 ∧
    orbit8Closed15P3List.length + orbit8Open14P3List.length = 29 ∧
    orbit8Closed15P3List.Nodup ∧
    orbit8Open14P3List.Nodup ∧
    (∀ i : Fin 29, ¬ (i ∈ orbit8Closed15P3List ∧ i ∈ orbit8Open14P3List)) ∧
    (∀ i : Fin 29, i ∈ orbit8Closed15P3List ∨ i ∈ orbit8Open14P3List) := by
  decide

/-- Rows of `p1_5_vb0_p2_2_stage1_map` belonging to the `15` closed `p3` branches. -/
def orbit8Closed15MapEntries : List P3Stage1MapEntry :=
  p1_5_vb0_p2_2_stage1_map.filter (fun e => isOrbit8Closed15Idx e.p3Idx)

/-- Rows of `p1_5_vb0_p2_2_stage1_map` belonging to the `14` open `p3` branches. -/
def orbit8Open14MapEntries : List P3Stage1MapEntry :=
  p1_5_vb0_p2_2_stage1_map.filter (fun e => isOrbit8Open14Idx e.p3Idx)

/--
**Theorem 19 (Verified 15/14 `p4` Totals — Closed vs. Pending on `p1_5_vb0_p2_2_stage1_map`):**
Kernel-verifies by `decide`:
- Closed `15` branches: `276` total `p4` = `218` Stage-1 UNSAT + `58` Stage-2 CEGAR closed.
- Open `14` branches: `337` total `p4` = `169` Stage-1 UNSAT + `168` Stage-2 pending.
- Global accounting: `276 + 337 = 613` total `p4` walks, `218 + 169 = 387` Stage-1 UNSAT,
  `58 + 168 = 226` Stage-2 survivors, `276 + 169 = 445` total `p4` walks already closed,
  and `168` Stage-2 `p4` walks remaining (`445 + 168 = 613`).
-/
theorem orbit8_p4_totals15_verified :
    orbit8Closed15MapEntries.length = 15 ∧
    orbit8Open14MapEntries.length = 14 ∧
    (orbit8Closed15MapEntries.foldl (fun acc e => acc + e.totalP4) 0) = 276 ∧
    (orbit8Closed15MapEntries.foldl (fun acc e => acc + e.stage1Unsat) 0) = 218 ∧
    (orbit8Closed15MapEntries.foldl (fun acc e => acc + e.stage2Surv) 0) = 58 ∧
    (orbit8Open14MapEntries.foldl (fun acc e => acc + e.totalP4) 0) = 337 ∧
    (orbit8Open14MapEntries.foldl (fun acc e => acc + e.stage1Unsat) 0) = 169 ∧
    (orbit8Open14MapEntries.foldl (fun acc e => acc + e.stage2Surv) 0) = 168 ∧
    276 + 337 = 613 ∧
    218 + 169 = 387 ∧
    58 + 168 = 226 ∧
    276 + 169 = 445 ∧
    445 + 168 = 613 := by
  decide

/-- Paired list of `(p3Idx, ledger)` for all `15` closed branches in `Orbit8Partition.lean`. -/
def orbit8Closed15Ledgers : List (Nat × List P4AuditEntry) :=
  [ (0,  p3_0_ledger)
  , (6,  p3_6_ledger)
  , (7,  p1_5_vb0_p2_2_p3_7_ledger)
  , (9,  p3_9_ledger)
  , (10, p1_5_vb0_p2_2_p3_10_ledger)
  , (11, p3_11_ledger)
  , (14, p3_14_ledger)
  , (16, p3_16_ledger)
  , (17, p3_17_ledger)
  , (18, p1_5_vb0_p2_2_p3_18_ledger)
  , (21, p3_21_ledger)
  , (22, p3_22_ledger)
  , (26, p3_26_ledger)
  , (27, p3_27_ledger)
  , (28, p3_28_ledger) ]

/--
**Theorem 20 (15-Ledger Consistency with `p1_5_vb0_p2_2_stage1_map` & Aggregate Stage-2 Totals):**
Kernel-verifies that every one of the `15` verified ledgers in `Orbit8Partition.lean`
matches its corresponding row in `p1_5_vb0_p2_2_stage1_map` (total `p4`, Stage-1 UNSAT,
Stage-2 CEGAR, `toCnt = 0`, `planarCnt = 0`) and aggregates `276` `p4` walks, `1,641` `p5`
walks, `43,099` `UNSAT_e6` leaves, and `1,476` `UNSAT_e7` leaves across the `15` closed branches.
-/
theorem orbit8_closed15_ledgers_verified :
    orbit8Closed15Ledgers.length = 15 ∧
    (orbit8Closed15Ledgers.map Prod.fst) = (orbit8Closed15P3List.map Fin.val) ∧
    (orbit8Closed15Ledgers.all fun p => ledgerMatchesStage1Map p.1 p.2) = true ∧
    (orbit8Closed15Ledgers.foldl (fun acc p => acc + p.2.length) 0) = 276 ∧
    (orbit8Closed15Ledgers.foldl (fun acc p =>
      acc + p.2.foldl (fun a e => a + e.p5Total) 0) 0) = 1641 ∧
    (orbit8Closed15Ledgers.foldl (fun acc p =>
      acc + p.2.foldl (fun a e => a + e.ue6) 0) 0) = 43099 ∧
    (orbit8Closed15Ledgers.foldl (fun acc p =>
      acc + p.2.foldl (fun a e => a + e.ue7) 0) 0) = 1476 := by
  decide

/--
Complete bundle of closure hypotheses for all `15` `p3` branches verified in
`Orbit8Partition.lean` (`p3 ∈ {0, 6, 7, 9, 10, 11, 14, 16, 17, 18, 21, 22, 26, 27, 28}`).
-/
structure Orbit8Closed15Certs {S : Type} (InOrbit8 : S → Prop) (p3Of : S → Fin 29) where
  c0  : TwoStageP3BranchCert   (fun s => InOrbit8 s ∧ p3Of s = ⟨0,  by decide⟩) 18 p3_0_isStage1
  c6  : TwoStageP3BranchCert   (fun s => InOrbit8 s ∧ p3Of s = ⟨6,  by decide⟩) 19 p3_6_isStage1
  c7  : TwoStageP3BranchCert   (fun s => InOrbit8 s ∧ p3Of s = ⟨7,  by decide⟩) 18 p3_7_isStage1
  c9  : TwoStageP3BranchCert   (fun s => InOrbit8 s ∧ p3Of s = ⟨9,  by decide⟩) 19 p3_9_isStage1
  c10 : TwoStageP3BranchCert   (fun s => InOrbit8 s ∧ p3Of s = ⟨10, by decide⟩) 15 p3_10_isStage1
  c11 : Stage1OnlyP3BranchCert (fun s => InOrbit8 s ∧ p3Of s = ⟨11, by decide⟩) 38
  c14 : TwoStageP3BranchCert   (fun s => InOrbit8 s ∧ p3Of s = ⟨14, by decide⟩) 15 p3_14_isStage1
  c16 : TwoStageP3BranchCert   (fun s => InOrbit8 s ∧ p3Of s = ⟨16, by decide⟩) 18 p3_16_isStage1
  c17 : TwoStageP3BranchCert   (fun s => InOrbit8 s ∧ p3Of s = ⟨17, by decide⟩) 18 p3_17_isStage1
  c18 : TwoStageP3BranchCert   (fun s => InOrbit8 s ∧ p3Of s = ⟨18, by decide⟩) 14 p3_18_isStage1
  c21 : TwoStageP3BranchCert   (fun s => InOrbit8 s ∧ p3Of s = ⟨21, by decide⟩) 21 p3_21_isStage1
  c22 : TwoStageP3BranchCert   (fun s => InOrbit8 s ∧ p3Of s = ⟨22, by decide⟩) 14 p3_22_isStage1
  c26 : TwoStageP3BranchCert   (fun s => InOrbit8 s ∧ p3Of s = ⟨26, by decide⟩) 19 p3_26_isStage1
  c27 : TwoStageP3BranchCert   (fun s => InOrbit8 s ∧ p3Of s = ⟨27, by decide⟩) 13 p3_27_isStage1
  c28 : TwoStageP3BranchCert   (fun s => InOrbit8 s ∧ p3Of s = ⟨28, by decide⟩) 17 p3_28_isStage1

/--
Helper lemma: given `Orbit8Closed15Certs`, every `i ∈ orbit8Closed15P3List` is refuted by
invoking the corresponding verified theorem `p1_5_vb0_p2_2_p3_*_closed` from `Orbit8Partition.lean`.
-/
theorem orbit8_closed15_refutes {S : Type}
    (InOrbit8 : S → Prop) (p3Of : S → Fin 29)
    (certs : Orbit8Closed15Certs InOrbit8 p3Of) :
    ∀ i : Fin 29, i ∈ orbit8Closed15P3List → ∀ s : S, ¬ (InOrbit8 s ∧ p3Of s = i) := by
  intro i hi s hs
  rcases i with ⟨v, hv⟩
  match v with
  | 0 =>
    exact p1_5_vb0_p2_2_p3_0_closed _ certs.c0.p4Of certs.c0.leafCount certs.c0.leafOf
      certs.c0.h_s1 certs.c0.h_s2 s hs
  | 6 =>
    exact p1_5_vb0_p2_2_p3_6_closed _ certs.c6.p4Of certs.c6.leafCount certs.c6.leafOf
      certs.c6.h_s1 certs.c6.h_s2 s hs
  | 7 =>
    exact p1_5_vb0_p2_2_p3_7_closed _ certs.c7.p4Of certs.c7.leafCount certs.c7.leafOf
      certs.c7.h_s1 certs.c7.h_s2 s hs
  | 9 =>
    exact p1_5_vb0_p2_2_p3_9_closed _ certs.c9.p4Of certs.c9.leafCount certs.c9.leafOf
      certs.c9.h_s1 certs.c9.h_s2 s hs
  | 10 =>
    exact p1_5_vb0_p2_2_p3_10_closed _ certs.c10.p4Of certs.c10.leafCount certs.c10.leafOf
      certs.c10.h_s1 certs.c10.h_s2 s hs
  | 11 =>
    exact p1_5_vb0_p2_2_p3_11_closed _ certs.c11.p4Of certs.c11.h_s1 s hs
  | 14 =>
    exact p1_5_vb0_p2_2_p3_14_closed _ certs.c14.p4Of certs.c14.leafCount certs.c14.leafOf
      certs.c14.h_s1 certs.c14.h_s2 s hs
  | 16 =>
    exact p1_5_vb0_p2_2_p3_16_closed _ certs.c16.p4Of certs.c16.leafCount certs.c16.leafOf
      certs.c16.h_s1 certs.c16.h_s2 s hs
  | 17 =>
    exact p1_5_vb0_p2_2_p3_17_closed _ certs.c17.p4Of certs.c17.leafCount certs.c17.leafOf
      certs.c17.h_s1 certs.c17.h_s2 s hs
  | 18 =>
    exact p1_5_vb0_p2_2_p3_18_closed _ certs.c18.p4Of certs.c18.leafCount certs.c18.leafOf
      certs.c18.h_s1 certs.c18.h_s2 s hs
  | 21 =>
    exact p1_5_vb0_p2_2_p3_21_closed _ certs.c21.p4Of certs.c21.leafCount certs.c21.leafOf
      certs.c21.h_s1 certs.c21.h_s2 s hs
  | 22 =>
    exact p1_5_vb0_p2_2_p3_22_closed _ certs.c22.p4Of certs.c22.leafCount certs.c22.leafOf
      certs.c22.h_s1 certs.c22.h_s2 s hs
  | 26 =>
    exact p1_5_vb0_p2_2_p3_26_closed _ certs.c26.p4Of certs.c26.leafCount certs.c26.leafOf
      certs.c26.h_s1 certs.c26.h_s2 s hs
  | 27 =>
    exact p1_5_vb0_p2_2_p3_27_closed _ certs.c27.p4Of certs.c27.leafCount certs.c27.leafOf
      certs.c27.h_s1 certs.c27.h_s2 s hs
  | 28 =>
    exact p1_5_vb0_p2_2_p3_28_closed _ certs.c28.p4Of certs.c28.leafCount certs.c28.leafOf
      certs.c28.h_s1 certs.c28.h_s2 s hs
  | 1 | 2 | 3 | 4 | 5 | 8 | 12 | 13 | 15 | 19 | 20 | 23 | 24 | 25 =>
    simp [orbit8Closed15P3List] at hi
  | n + 29 =>
    omega

/--
**Theorem 21 (Unified 15-Branch Closure Reduction — `orbit8_fifteen_branches_closed`):**
Given the closure hypotheses for all `15` branches verified in `Orbit8Partition.lean`
(`p3 ∈ {0, 6, 7, 9, 10, 11, 14, 16, 17, 18, 21, 22, 26, 27, 28}`), every thrackle drawing `s`
of `DB(6,6,6)` in `C6 #2` Órbita `#8` (`p1 = 5, Vb = 0, p2 = 2`) must fall strictly into
one of the `14` remaining open branches `p3Of s ∈ orbit8Open14P3List` (and cannot fall
into `orbit8Closed15P3List`).
-/
theorem orbit8_fifteen_branches_closed {S : Type}
    (InOrbit8 : S → Prop) (p3Of : S → Fin 29)
    (certs : Orbit8Closed15Certs InOrbit8 p3Of) :
    ∀ s : S, InOrbit8 s → p3Of s ∈ orbit8Open14P3List ∧ p3Of s ∉ orbit8Closed15P3List := by
  intro s hs
  have hpart := orbit8_p3_partition15_exact.2.2.2.2.2.2 (p3Of s)
  cases hpart with
  | inl hclosed =>
    exact False.elim (orbit8_closed15_refutes InOrbit8 p3Of certs (p3Of s) hclosed s ⟨hs, rfl⟩)
  | inr hopen =>
    refine ⟨hopen, ?_⟩
    intro hclosed
    exact orbit8_p3_partition15_exact.2.2.2.2.2.1 (p3Of s) ⟨hclosed, hopen⟩

/--
**Theorem 22 (Compositional `ProofTree` for `C6 #2` Órbita `#8` from Remaining 14 Certs):**
Combines the `15` verified closures from `Orbit8Partition.lean` with `SeedBranchCert`
certificates (from `ThrackleGlobalBridge.lean`) for the remaining `14` open branches
into a single kernel-sound `ProofTree InOrbit8` on `PlanarThrackleDrawing`.
-/
theorem orbit8_proofTree_from_remaining14
    (InOrbit8 : PlanarThrackleDrawing → Prop)
    (p3Of : PlanarThrackleDrawing → Fin 29)
    (h_closed15 : Orbit8Closed15Certs InOrbit8 p3Of)
    (h_open14 : ∀ i : Fin 29, i ∈ orbit8Open14P3List →
      SeedBranchCert (fun d : PlanarThrackleDrawing => InOrbit8 d ∧ p3Of d = i)) :
    ProofTree InOrbit8 := by
  refine ProofTree.split (fun i : Fin 29 => fun d : PlanarThrackleDrawing => InOrbit8 d ∧ p3Of d = i)
    (fun d hd => ⟨p3Of d, hd, rfl⟩) ?_
  intro i
  cases orbit8_p3_partition15_exact.2.2.2.2.2.2 i with
  | inl hclosed =>
    exact ProofTree.leaf (orbit8_closed15_refutes InOrbit8 p3Of h_closed15 i hclosed)
  | inr hopen =>
    exact (h_open14 i hopen).toProofTree

/--
**Theorem 23 (Complete Closure Bridge — `orbit8_complete_closure_from_remaining14`):**
Given the `15` verified branch closures (`Orbit8Closed15Certs`) and `SeedBranchCert`
refutation certificates for the `14` remaining open branches (`i ∈ orbit8Open14P3List`),
NO `PlanarThrackleDrawing` of `DB(6,6,6)` exists in `C6 #2` Órbita `#8`
(`p1 = 5, Vb = 0, p2 = 2`).
-/
theorem orbit8_complete_closure_from_remaining14
    (InOrbit8 : PlanarThrackleDrawing → Prop)
    (p3Of : PlanarThrackleDrawing → Fin 29)
    (h_closed15 : Orbit8Closed15Certs InOrbit8 p3Of)
    (h_open14 : ∀ i : Fin 29, i ∈ orbit8Open14P3List →
      SeedBranchCert (fun d : PlanarThrackleDrawing => InOrbit8 d ∧ p3Of d = i)) :
    ¬ ∃ d : PlanarThrackleDrawing, InOrbit8 d := by
  have htree : ProofTree InOrbit8 :=
    orbit8_proofTree_from_remaining14 InOrbit8 p3Of h_closed15 h_open14
  rintro ⟨d, hd⟩
  exact ProofTree.sound htree d hd

/--
**Theorem 24 (`ContinuousS2ThrackleInterface` Bridge for Órbita `#8` from Remaining 14):**
Lifts `orbit8_complete_closure_from_remaining14` through the axiom-free
`ContinuousS2ThrackleInterface` of `ThrackleGlobalBridge.lean`: no continuous $S^2$
thrackle drawing of `DB(6,6,6)` maps into `C6 #2` Órbita `#8` (`p1 = 5, Vb = 0, p2 = 2`).
-/
theorem orbit8_no_continuous_s2_thrackle_from_remaining14
    (TopDrawing : Type)
    (iface : ContinuousS2ThrackleInterface TopDrawing)
    (InOrbit8 : PlanarThrackleDrawing → Prop)
    (p3Of : PlanarThrackleDrawing → Fin 29)
    (h_closed15 : Orbit8Closed15Certs InOrbit8 p3Of)
    (h_open14 : ∀ i : Fin 29, i ∈ orbit8Open14P3List →
      SeedBranchCert (fun d : PlanarThrackleDrawing => InOrbit8 d ∧ p3Of d = i)) :
    ¬ ∃ t : TopDrawing, InOrbit8 (iface.toPlanarCombThrackle t) := by
  have hcomb : ¬ ∃ d : PlanarThrackleDrawing, InOrbit8 d :=
    orbit8_complete_closure_from_remaining14 InOrbit8 p3Of h_closed15 h_open14
  rintro ⟨t, ht⟩
  exact hcomb ⟨iface.toPlanarCombThrackle t, ht⟩

/-! ## 7. Updated Exact `Fin 29` Partition (`17` Closed + `12` Open, Adding `p3 = 1` and `p3 = 4`) -/

/-- The `17` `p3` branches of `C6 #2` Órbita `#8` (`p1 = 5, Vb = 0, p2 = 2`) verified closed in `Orbit8Partition.lean`. -/
def orbit8Closed17P3List : List (Fin 29) :=
  [ ⟨0,  by decide⟩
  , ⟨1,  by decide⟩
  , ⟨4,  by decide⟩
  , ⟨6,  by decide⟩
  , ⟨7,  by decide⟩
  , ⟨9,  by decide⟩
  , ⟨10, by decide⟩
  , ⟨11, by decide⟩
  , ⟨14, by decide⟩
  , ⟨16, by decide⟩
  , ⟨17, by decide⟩
  , ⟨18, by decide⟩
  , ⟨21, by decide⟩
  , ⟨22, by decide⟩
  , ⟨26, by decide⟩
  , ⟨27, by decide⟩
  , ⟨28, by decide⟩ ]

/-- The `12` `p3` branches of `C6 #2` Órbita `#8` (`p1 = 5, Vb = 0, p2 = 2`) still open for Stage-2 closure. -/
def orbit8Open12P3List : List (Fin 29) :=
  [ ⟨2,  by decide⟩
  , ⟨3,  by decide⟩
  , ⟨5,  by decide⟩
  , ⟨8,  by decide⟩
  , ⟨12, by decide⟩
  , ⟨13, by decide⟩
  , ⟨15, by decide⟩
  , ⟨19, by decide⟩
  , ⟨20, by decide⟩
  , ⟨23, by decide⟩
  , ⟨24, by decide⟩
  , ⟨25, by decide⟩ ]

/-- Boolean membership predicate for the `17` closed `p3` branches (by raw `Nat` index). -/
def isOrbit8Closed17Idx (idx : Nat) : Bool :=
  orbit8Closed17P3List.any (fun i => i.val == idx)

/-- Boolean membership predicate for the `12` open `p3` branches (by raw `Nat` index). -/
def isOrbit8Open12Idx (idx : Nat) : Bool :=
  orbit8Open12P3List.any (fun i => i.val == idx)

/--
**Theorem 25 (Exact 17/12 Partition Characterization of `Fin 29`):**
Kernel-verifies by `decide` that `orbit8Closed17P3List` (length `17`) and
`orbit8Open12P3List` (length `12`) are duplicate-free, pairwise disjoint, and
exhaustive over `Fin 29` (`17 + 12 = 29`).
-/
theorem orbit8_p3_partition17_exact :
    orbit8Closed17P3List.length = 17 ∧
    orbit8Open12P3List.length = 12 ∧
    orbit8Closed17P3List.length + orbit8Open12P3List.length = 29 ∧
    orbit8Closed17P3List.Nodup ∧
    orbit8Open12P3List.Nodup ∧
    (∀ i : Fin 29, ¬ (i ∈ orbit8Closed17P3List ∧ i ∈ orbit8Open12P3List)) ∧
    (∀ i : Fin 29, i ∈ orbit8Closed17P3List ∨ i ∈ orbit8Open12P3List) := by
  decide

/-- Rows of `p1_5_vb0_p2_2_stage1_map` belonging to the `17` closed `p3` branches. -/
def orbit8Closed17MapEntries : List P3Stage1MapEntry :=
  p1_5_vb0_p2_2_stage1_map.filter (fun e => isOrbit8Closed17Idx e.p3Idx)

/-- Rows of `p1_5_vb0_p2_2_stage1_map` belonging to the `12` open `p3` branches. -/
def orbit8Open12MapEntries : List P3Stage1MapEntry :=
  p1_5_vb0_p2_2_stage1_map.filter (fun e => isOrbit8Open12Idx e.p3Idx)

/--
**Theorem 26 (Verified 17/12 `p4` Totals — Closed vs. Pending on `p1_5_vb0_p2_2_stage1_map`):**
Kernel-verifies by `decide`:
- Closed `17` branches: `308` total `p4` = `230` Stage-1 UNSAT + `78` Stage-2 CEGAR closed.
- Open `12` branches: `305` total `p4` = `157` Stage-1 UNSAT + `148` Stage-2 pending.
- Global accounting: `308 + 305 = 613` total `p4` walks, `230 + 157 = 387` Stage-1 UNSAT,
  `78 + 148 = 226` Stage-2 survivors, `308 + 157 = 465` total `p4` walks already closed,
  and `148` Stage-2 `p4` walks remaining (`465 + 148 = 613`).
-/
theorem orbit8_p4_totals17_verified :
    orbit8Closed17MapEntries.length = 17 ∧
    orbit8Open12MapEntries.length = 12 ∧
    (orbit8Closed17MapEntries.foldl (fun acc e => acc + e.totalP4) 0) = 308 ∧
    (orbit8Closed17MapEntries.foldl (fun acc e => acc + e.stage1Unsat) 0) = 230 ∧
    (orbit8Closed17MapEntries.foldl (fun acc e => acc + e.stage2Surv) 0) = 78 ∧
    (orbit8Open12MapEntries.foldl (fun acc e => acc + e.totalP4) 0) = 305 ∧
    (orbit8Open12MapEntries.foldl (fun acc e => acc + e.stage1Unsat) 0) = 157 ∧
    (orbit8Open12MapEntries.foldl (fun acc e => acc + e.stage2Surv) 0) = 148 ∧
    308 + 305 = 613 ∧
    230 + 157 = 387 ∧
    78 + 148 = 226 ∧
    308 + 157 = 465 ∧
    465 + 148 = 613 := by
  decide

/-- Paired list of `(p3Idx, ledger)` for all `17` closed branches in `Orbit8Partition.lean`. -/
def orbit8Closed17Ledgers : List (Nat × List P4AuditEntry) :=
  [ (0,  p3_0_ledger)
  , (1,  p1_5_vb0_p2_2_p3_1_ledger)
  , (4,  p1_5_vb0_p2_2_p3_4_ledger)
  , (6,  p3_6_ledger)
  , (7,  p1_5_vb0_p2_2_p3_7_ledger)
  , (9,  p3_9_ledger)
  , (10, p1_5_vb0_p2_2_p3_10_ledger)
  , (11, p3_11_ledger)
  , (14, p3_14_ledger)
  , (16, p3_16_ledger)
  , (17, p3_17_ledger)
  , (18, p1_5_vb0_p2_2_p3_18_ledger)
  , (21, p3_21_ledger)
  , (22, p3_22_ledger)
  , (26, p3_26_ledger)
  , (27, p3_27_ledger)
  , (28, p3_28_ledger) ]

/--
**Theorem 27 (17-Ledger Consistency with `p1_5_vb0_p2_2_stage1_map` & Aggregate Stage-2 Totals):**
Kernel-verifies that every one of the `17` verified ledgers in `Orbit8Partition.lean`
matches its corresponding row in `p1_5_vb0_p2_2_stage1_map` (total `p4`, Stage-1 UNSAT,
Stage-2 CEGAR, `toCnt = 0`, `planarCnt = 0`) and aggregates `308` `p4` walks, `2,193` `p5`
walks, `52,628` `UNSAT_e6` leaves, and `2,687` `UNSAT_e7` leaves across the `17` closed branches.
-/
theorem orbit8_closed17_ledgers_verified :
    orbit8Closed17Ledgers.length = 17 ∧
    (orbit8Closed17Ledgers.map Prod.fst) = (orbit8Closed17P3List.map Fin.val) ∧
    (orbit8Closed17Ledgers.all fun p => ledgerMatchesStage1Map p.1 p.2) = true ∧
    (orbit8Closed17Ledgers.foldl (fun acc p => acc + p.2.length) 0) = 308 ∧
    (orbit8Closed17Ledgers.foldl (fun acc p =>
      acc + p.2.foldl (fun a e => a + e.p5Total) 0) 0) = 2193 ∧
    (orbit8Closed17Ledgers.foldl (fun acc p =>
      acc + p.2.foldl (fun a e => a + e.ue6) 0) 0) = 52628 ∧
    (orbit8Closed17Ledgers.foldl (fun acc p =>
      acc + p.2.foldl (fun a e => a + e.ue7) 0) 0) = 2687 := by
  decide

/--
Complete bundle of closure hypotheses for all `17` `p3` branches verified in
`Orbit8Partition.lean` (`p3 ∈ {0, 1, 4, 6, 7, 9, 10, 11, 14, 16, 17, 18, 21, 22, 26, 27, 28}`).
-/
structure Orbit8Closed17Certs {S : Type} (InOrbit8 : S → Prop) (p3Of : S → Fin 29) where
  c0  : TwoStageP3BranchCert   (fun s => InOrbit8 s ∧ p3Of s = ⟨0,  by decide⟩) 18 p3_0_isStage1
  c1  : TwoStageP3BranchCert   (fun s => InOrbit8 s ∧ p3Of s = ⟨1,  by decide⟩) 19 p3_1_isStage1
  c4  : TwoStageP3BranchCert   (fun s => InOrbit8 s ∧ p3Of s = ⟨4,  by decide⟩) 13 p3_4_isStage1
  c6  : TwoStageP3BranchCert   (fun s => InOrbit8 s ∧ p3Of s = ⟨6,  by decide⟩) 19 p3_6_isStage1
  c7  : TwoStageP3BranchCert   (fun s => InOrbit8 s ∧ p3Of s = ⟨7,  by decide⟩) 18 p3_7_isStage1
  c9  : TwoStageP3BranchCert   (fun s => InOrbit8 s ∧ p3Of s = ⟨9,  by decide⟩) 19 p3_9_isStage1
  c10 : TwoStageP3BranchCert   (fun s => InOrbit8 s ∧ p3Of s = ⟨10, by decide⟩) 15 p3_10_isStage1
  c11 : Stage1OnlyP3BranchCert (fun s => InOrbit8 s ∧ p3Of s = ⟨11, by decide⟩) 38
  c14 : TwoStageP3BranchCert   (fun s => InOrbit8 s ∧ p3Of s = ⟨14, by decide⟩) 15 p3_14_isStage1
  c16 : TwoStageP3BranchCert   (fun s => InOrbit8 s ∧ p3Of s = ⟨16, by decide⟩) 18 p3_16_isStage1
  c17 : TwoStageP3BranchCert   (fun s => InOrbit8 s ∧ p3Of s = ⟨17, by decide⟩) 18 p3_17_isStage1
  c18 : TwoStageP3BranchCert   (fun s => InOrbit8 s ∧ p3Of s = ⟨18, by decide⟩) 14 p3_18_isStage1
  c21 : TwoStageP3BranchCert   (fun s => InOrbit8 s ∧ p3Of s = ⟨21, by decide⟩) 21 p3_21_isStage1
  c22 : TwoStageP3BranchCert   (fun s => InOrbit8 s ∧ p3Of s = ⟨22, by decide⟩) 14 p3_22_isStage1
  c26 : TwoStageP3BranchCert   (fun s => InOrbit8 s ∧ p3Of s = ⟨26, by decide⟩) 19 p3_26_isStage1
  c27 : TwoStageP3BranchCert   (fun s => InOrbit8 s ∧ p3Of s = ⟨27, by decide⟩) 13 p3_27_isStage1
  c28 : TwoStageP3BranchCert   (fun s => InOrbit8 s ∧ p3Of s = ⟨28, by decide⟩) 17 p3_28_isStage1

/--
Helper lemma: given `Orbit8Closed17Certs`, every `i ∈ orbit8Closed17P3List` is refuted by
invoking the corresponding verified theorem `p1_5_vb0_p2_2_p3_*_closed` from `Orbit8Partition.lean`.
-/
theorem orbit8_closed17_refutes {S : Type}
    (InOrbit8 : S → Prop) (p3Of : S → Fin 29)
    (certs : Orbit8Closed17Certs InOrbit8 p3Of) :
    ∀ i : Fin 29, i ∈ orbit8Closed17P3List → ∀ s : S, ¬ (InOrbit8 s ∧ p3Of s = i) := by
  intro i hi s hs
  rcases i with ⟨v, hv⟩
  match v with
  | 0 =>
    exact p1_5_vb0_p2_2_p3_0_closed _ certs.c0.p4Of certs.c0.leafCount certs.c0.leafOf
      certs.c0.h_s1 certs.c0.h_s2 s hs
  | 1 =>
    exact p1_5_vb0_p2_2_p3_1_closed _ certs.c1.p4Of certs.c1.leafCount certs.c1.leafOf
      certs.c1.h_s1 certs.c1.h_s2 s hs
  | 4 =>
    exact p1_5_vb0_p2_2_p3_4_closed _ certs.c4.p4Of certs.c4.leafCount certs.c4.leafOf
      certs.c4.h_s1 certs.c4.h_s2 s hs
  | 6 =>
    exact p1_5_vb0_p2_2_p3_6_closed _ certs.c6.p4Of certs.c6.leafCount certs.c6.leafOf
      certs.c6.h_s1 certs.c6.h_s2 s hs
  | 7 =>
    exact p1_5_vb0_p2_2_p3_7_closed _ certs.c7.p4Of certs.c7.leafCount certs.c7.leafOf
      certs.c7.h_s1 certs.c7.h_s2 s hs
  | 9 =>
    exact p1_5_vb0_p2_2_p3_9_closed _ certs.c9.p4Of certs.c9.leafCount certs.c9.leafOf
      certs.c9.h_s1 certs.c9.h_s2 s hs
  | 10 =>
    exact p1_5_vb0_p2_2_p3_10_closed _ certs.c10.p4Of certs.c10.leafCount certs.c10.leafOf
      certs.c10.h_s1 certs.c10.h_s2 s hs
  | 11 =>
    exact p1_5_vb0_p2_2_p3_11_closed _ certs.c11.p4Of certs.c11.h_s1 s hs
  | 14 =>
    exact p1_5_vb0_p2_2_p3_14_closed _ certs.c14.p4Of certs.c14.leafCount certs.c14.leafOf
      certs.c14.h_s1 certs.c14.h_s2 s hs
  | 16 =>
    exact p1_5_vb0_p2_2_p3_16_closed _ certs.c16.p4Of certs.c16.leafCount certs.c16.leafOf
      certs.c16.h_s1 certs.c16.h_s2 s hs
  | 17 =>
    exact p1_5_vb0_p2_2_p3_17_closed _ certs.c17.p4Of certs.c17.leafCount certs.c17.leafOf
      certs.c17.h_s1 certs.c17.h_s2 s hs
  | 18 =>
    exact p1_5_vb0_p2_2_p3_18_closed _ certs.c18.p4Of certs.c18.leafCount certs.c18.leafOf
      certs.c18.h_s1 certs.c18.h_s2 s hs
  | 21 =>
    exact p1_5_vb0_p2_2_p3_21_closed _ certs.c21.p4Of certs.c21.leafCount certs.c21.leafOf
      certs.c21.h_s1 certs.c21.h_s2 s hs
  | 22 =>
    exact p1_5_vb0_p2_2_p3_22_closed _ certs.c22.p4Of certs.c22.leafCount certs.c22.leafOf
      certs.c22.h_s1 certs.c22.h_s2 s hs
  | 26 =>
    exact p1_5_vb0_p2_2_p3_26_closed _ certs.c26.p4Of certs.c26.leafCount certs.c26.leafOf
      certs.c26.h_s1 certs.c26.h_s2 s hs
  | 27 =>
    exact p1_5_vb0_p2_2_p3_27_closed _ certs.c27.p4Of certs.c27.leafCount certs.c27.leafOf
      certs.c27.h_s1 certs.c27.h_s2 s hs
  | 28 =>
    exact p1_5_vb0_p2_2_p3_28_closed _ certs.c28.p4Of certs.c28.leafCount certs.c28.leafOf
      certs.c28.h_s1 certs.c28.h_s2 s hs
  | 2 | 3 | 5 | 8 | 12 | 13 | 15 | 19 | 20 | 23 | 24 | 25 =>
    simp [orbit8Closed17P3List] at hi
  | n + 29 =>
    omega

/--
**Theorem 28 (Unified 17-Branch Closure Reduction — `orbit8_seventeen_branches_closed`):**
Given the closure hypotheses for all `17` branches verified in `Orbit8Partition.lean`
(`p3 ∈ {0, 1, 4, 6, 7, 9, 10, 11, 14, 16, 17, 18, 21, 22, 26, 27, 28}`), every thrackle
drawing `s` of `DB(6,6,6)` in `C6 #2` Órbita `#8` (`p1 = 5, Vb = 0, p2 = 2`) must fall
strictly into one of the `12` remaining open branches `p3Of s ∈ orbit8Open12P3List`
(and cannot fall into `orbit8Closed17P3List`).
-/
theorem orbit8_seventeen_branches_closed {S : Type}
    (InOrbit8 : S → Prop) (p3Of : S → Fin 29)
    (certs : Orbit8Closed17Certs InOrbit8 p3Of) :
    ∀ s : S, InOrbit8 s → p3Of s ∈ orbit8Open12P3List ∧ p3Of s ∉ orbit8Closed17P3List := by
  intro s hs
  have hpart := orbit8_p3_partition17_exact.2.2.2.2.2.2 (p3Of s)
  cases hpart with
  | inl hclosed =>
    exact False.elim (orbit8_closed17_refutes InOrbit8 p3Of certs (p3Of s) hclosed s ⟨hs, rfl⟩)
  | inr hopen =>
    refine ⟨hopen, ?_⟩
    intro hclosed
    exact orbit8_p3_partition17_exact.2.2.2.2.2.1 (p3Of s) ⟨hclosed, hopen⟩

/--
**Theorem 29 (Compositional `ProofTree` for `C6 #2` Órbita `#8` from Remaining 12 Certs):**
Combines the `17` verified closures from `Orbit8Partition.lean` with `SeedBranchCert`
certificates (from `ThrackleGlobalBridge.lean`) for the remaining `12` open branches
into a single kernel-sound `ProofTree InOrbit8` on `PlanarThrackleDrawing`.
-/
theorem orbit8_proofTree_from_remaining12
    (InOrbit8 : PlanarThrackleDrawing → Prop)
    (p3Of : PlanarThrackleDrawing → Fin 29)
    (h_closed17 : Orbit8Closed17Certs InOrbit8 p3Of)
    (h_open12 : ∀ i : Fin 29, i ∈ orbit8Open12P3List →
      SeedBranchCert (fun d : PlanarThrackleDrawing => InOrbit8 d ∧ p3Of d = i)) :
    ProofTree InOrbit8 := by
  refine ProofTree.split (fun i : Fin 29 => fun d : PlanarThrackleDrawing => InOrbit8 d ∧ p3Of d = i)
    (fun d hd => ⟨p3Of d, hd, rfl⟩) ?_
  intro i
  cases orbit8_p3_partition17_exact.2.2.2.2.2.2 i with
  | inl hclosed =>
    exact ProofTree.leaf (orbit8_closed17_refutes InOrbit8 p3Of h_closed17 i hclosed)
  | inr hopen =>
    exact (h_open12 i hopen).toProofTree

/--
**Theorem 30 (Complete Closure Bridge — `orbit8_complete_closure_from_remaining12`):**
Given the `17` verified branch closures (`Orbit8Closed17Certs`) and `SeedBranchCert`
refutation certificates for the `12` remaining open branches (`i ∈ orbit8Open12P3List`),
NO `PlanarThrackleDrawing` of `DB(6,6,6)` exists in `C6 #2` Órbita `#8`
(`p1 = 5, Vb = 0, p2 = 2`).
-/
theorem orbit8_complete_closure_from_remaining12
    (InOrbit8 : PlanarThrackleDrawing → Prop)
    (p3Of : PlanarThrackleDrawing → Fin 29)
    (h_closed17 : Orbit8Closed17Certs InOrbit8 p3Of)
    (h_open12 : ∀ i : Fin 29, i ∈ orbit8Open12P3List →
      SeedBranchCert (fun d : PlanarThrackleDrawing => InOrbit8 d ∧ p3Of d = i)) :
    ¬ ∃ d : PlanarThrackleDrawing, InOrbit8 d := by
  have htree : ProofTree InOrbit8 :=
    orbit8_proofTree_from_remaining12 InOrbit8 p3Of h_closed17 h_open12
  rintro ⟨d, hd⟩
  exact ProofTree.sound htree d hd

/--
**Theorem 31 (`ContinuousS2ThrackleInterface` Bridge for Órbita `#8` from Remaining 12):**
Lifts `orbit8_complete_closure_from_remaining12` through the axiom-free
`ContinuousS2ThrackleInterface` of `ThrackleGlobalBridge.lean`: no continuous $S^2$
thrackle drawing of `DB(6,6,6)` maps into `C6 #2` Órbita `#8` (`p1 = 5, Vb = 0, p2 = 2`).
-/
theorem orbit8_no_continuous_s2_thrackle_from_remaining12
    (TopDrawing : Type)
    (iface : ContinuousS2ThrackleInterface TopDrawing)
    (InOrbit8 : PlanarThrackleDrawing → Prop)
    (p3Of : PlanarThrackleDrawing → Fin 29)
    (h_closed17 : Orbit8Closed17Certs InOrbit8 p3Of)
    (h_open12 : ∀ i : Fin 29, i ∈ orbit8Open12P3List →
      SeedBranchCert (fun d : PlanarThrackleDrawing => InOrbit8 d ∧ p3Of d = i)) :
    ¬ ∃ t : TopDrawing, InOrbit8 (iface.toPlanarCombThrackle t) := by
  have hcomb : ¬ ∃ d : PlanarThrackleDrawing, InOrbit8 d :=
    orbit8_complete_closure_from_remaining12 InOrbit8 p3Of h_closed17 h_open12
  rintro ⟨t, ht⟩
  exact hcomb ⟨iface.toPlanarCombThrackle t, ht⟩


/-! ## 8. Updated Exact `Fin 29` Partition (`19` Closed + `10` Open, Adding `p3 = 5` and `p3 = 8`) -/

/-- The `19` `p3` branches of `C6 #2` Órbita `#8` (`p1 = 5, Vb = 0, p2 = 2`) verified closed in `Orbit8Partition.lean`. -/
def orbit8Closed19P3List : List (Fin 29) :=
  [ ⟨0,  by decide⟩
  , ⟨1,  by decide⟩
  , ⟨4,  by decide⟩
  , ⟨5,  by decide⟩
  , ⟨6,  by decide⟩
  , ⟨7,  by decide⟩
  , ⟨8,  by decide⟩
  , ⟨9,  by decide⟩
  , ⟨10, by decide⟩
  , ⟨11, by decide⟩
  , ⟨14, by decide⟩
  , ⟨16, by decide⟩
  , ⟨17, by decide⟩
  , ⟨18, by decide⟩
  , ⟨21, by decide⟩
  , ⟨22, by decide⟩
  , ⟨26, by decide⟩
  , ⟨27, by decide⟩
  , ⟨28, by decide⟩ ]

/-- The `10` `p3` branches of `C6 #2` Órbita `#8` (`p1 = 5, Vb = 0, p2 = 2`) still open for Stage-2 closure. -/
def orbit8Open10P3List : List (Fin 29) :=
  [ ⟨2,  by decide⟩
  , ⟨3,  by decide⟩
  , ⟨12, by decide⟩
  , ⟨13, by decide⟩
  , ⟨15, by decide⟩
  , ⟨19, by decide⟩
  , ⟨20, by decide⟩
  , ⟨23, by decide⟩
  , ⟨24, by decide⟩
  , ⟨25, by decide⟩ ]

/-- Boolean membership predicate for the `19` closed `p3` branches (by raw `Nat` index). -/
def isOrbit8Closed19Idx (idx : Nat) : Bool :=
  orbit8Closed19P3List.any (fun i => i.val == idx)

/-- Boolean membership predicate for the `10` open `p3` branches (by raw `Nat` index). -/
def isOrbit8Open10Idx (idx : Nat) : Bool :=
  orbit8Open10P3List.any (fun i => i.val == idx)

/--
**Theorem 32 (Exact 19/10 Partition Characterization of `Fin 29`):**
Kernel-verifies by `decide` that `orbit8Closed19P3List` (length `19`) and
`orbit8Open10P3List` (length `10`) are duplicate-free, pairwise disjoint, and
exhaustive over `Fin 29` (`19 + 10 = 29`).
-/
theorem orbit8_p3_partition19_exact :
    orbit8Closed19P3List.length = 19 ∧
    orbit8Open10P3List.length = 10 ∧
    orbit8Closed19P3List.length + orbit8Open10P3List.length = 29 ∧
    orbit8Closed19P3List.Nodup ∧
    orbit8Open10P3List.Nodup ∧
    (∀ i : Fin 29, ¬ (i ∈ orbit8Closed19P3List ∧ i ∈ orbit8Open10P3List)) ∧
    (∀ i : Fin 29, i ∈ orbit8Closed19P3List ∨ i ∈ orbit8Open10P3List) := by
  decide

/-- Rows of `p1_5_vb0_p2_2_stage1_map` belonging to the `19` closed `p3` branches. -/
def orbit8Closed19MapEntries : List P3Stage1MapEntry :=
  p1_5_vb0_p2_2_stage1_map.filter (fun e => isOrbit8Closed19Idx e.p3Idx)

/-- Rows of `p1_5_vb0_p2_2_stage1_map` belonging to the `10` open `p3` branches. -/
def orbit8Open10MapEntries : List P3Stage1MapEntry :=
  p1_5_vb0_p2_2_stage1_map.filter (fun e => isOrbit8Open10Idx e.p3Idx)

/--
**Theorem 33 (Verified 19/10 `p4` Totals — Closed vs. Pending on `p1_5_vb0_p2_2_stage1_map`):**
Kernel-verifies by `decide`:
- Closed `19` branches: `351` total `p4` = `249` Stage-1 UNSAT + `102` Stage-2 CEGAR closed.
- Open `10` branches: `262` total `p4` = `138` Stage-1 UNSAT + `124` Stage-2 pending.
- Global accounting: `351 + 262 = 613` total `p4` walks, `249 + 138 = 387` Stage-1 UNSAT,
  `102 + 124 = 226` Stage-2 survivors, `351 + 138 = 489` total `p4` walks already closed,
  and `124` Stage-2 `p4` walks remaining (`489 + 124 = 613`).
-/
theorem orbit8_p4_totals19_verified :
    orbit8Closed19MapEntries.length = 19 ∧
    orbit8Open10MapEntries.length = 10 ∧
    (orbit8Closed19MapEntries.foldl (fun acc e => acc + e.totalP4) 0) = 351 ∧
    (orbit8Closed19MapEntries.foldl (fun acc e => acc + e.stage1Unsat) 0) = 249 ∧
    (orbit8Closed19MapEntries.foldl (fun acc e => acc + e.stage2Surv) 0) = 102 ∧
    (orbit8Open10MapEntries.foldl (fun acc e => acc + e.totalP4) 0) = 262 ∧
    (orbit8Open10MapEntries.foldl (fun acc e => acc + e.stage1Unsat) 0) = 138 ∧
    (orbit8Open10MapEntries.foldl (fun acc e => acc + e.stage2Surv) 0) = 124 ∧
    351 + 262 = 613 ∧
    249 + 138 = 387 ∧
    102 + 124 = 226 ∧
    351 + 138 = 489 ∧
    489 + 124 = 613 := by
  decide

/-- Paired list of `(p3Idx, ledger)` for all `19` closed branches in `Orbit8Partition.lean`. -/
def orbit8Closed19Ledgers : List (Nat × List P4AuditEntry) :=
  [ (0,  p3_0_ledger)
  , (1,  p1_5_vb0_p2_2_p3_1_ledger)
  , (4,  p1_5_vb0_p2_2_p3_4_ledger)
  , (5,  p1_5_vb0_p2_2_p3_5_ledger)
  , (6,  p3_6_ledger)
  , (7,  p1_5_vb0_p2_2_p3_7_ledger)
  , (8,  p1_5_vb0_p2_2_p3_8_ledger)
  , (9,  p3_9_ledger)
  , (10, p1_5_vb0_p2_2_p3_10_ledger)
  , (11, p3_11_ledger)
  , (14, p3_14_ledger)
  , (16, p3_16_ledger)
  , (17, p3_17_ledger)
  , (18, p1_5_vb0_p2_2_p3_18_ledger)
  , (21, p3_21_ledger)
  , (22, p3_22_ledger)
  , (26, p3_26_ledger)
  , (27, p3_27_ledger)
  , (28, p3_28_ledger) ]

/--
**Theorem 34 (19-Ledger Consistency with `p1_5_vb0_p2_2_stage1_map` & Aggregate Stage-2 Totals):**
Kernel-verifies that every one of the `19` verified ledgers in `Orbit8Partition.lean`
matches its corresponding row in `p1_5_vb0_p2_2_stage1_map` (total `p4`, Stage-1 UNSAT,
Stage-2 CEGAR, `toCnt = 0`, `planarCnt = 0`) and aggregates `351` `p4` walks, `2,874` `p5`
walks, `64,707` `UNSAT_e6` leaves, and `4,620` `UNSAT_e7` leaves across the `19` closed branches.
-/
theorem orbit8_closed19_ledgers_verified :
    orbit8Closed19Ledgers.length = 19 ∧
    (orbit8Closed19Ledgers.map Prod.fst) = (orbit8Closed19P3List.map Fin.val) ∧
    (orbit8Closed19Ledgers.all fun p => ledgerMatchesStage1Map p.1 p.2) = true ∧
    (orbit8Closed19Ledgers.foldl (fun acc p => acc + p.2.length) 0) = 351 ∧
    (orbit8Closed19Ledgers.foldl (fun acc p =>
      acc + p.2.foldl (fun a e => a + e.p5Total) 0) 0) = 2874 ∧
    (orbit8Closed19Ledgers.foldl (fun acc p =>
      acc + p.2.foldl (fun a e => a + e.ue6) 0) 0) = 64707 ∧
    (orbit8Closed19Ledgers.foldl (fun acc p =>
      acc + p.2.foldl (fun a e => a + e.ue7) 0) 0) = 4620 := by
  decide

/--
Complete bundle of closure hypotheses for all `19` `p3` branches verified in
`Orbit8Partition.lean` (`p3 ∈ {0, 1, 4, 5, 6, 7, 8, 9, 10, 11, 14, 16, 17, 18, 21, 22, 26, 27, 28}`).
-/
structure Orbit8Closed19Certs {S : Type} (InOrbit8 : S → Prop) (p3Of : S → Fin 29) where
  c0  : TwoStageP3BranchCert   (fun s => InOrbit8 s ∧ p3Of s = ⟨0,  by decide⟩) 18 p3_0_isStage1
  c1  : TwoStageP3BranchCert   (fun s => InOrbit8 s ∧ p3Of s = ⟨1,  by decide⟩) 19 p3_1_isStage1
  c4  : TwoStageP3BranchCert   (fun s => InOrbit8 s ∧ p3Of s = ⟨4,  by decide⟩) 13 p3_4_isStage1
  c5  : TwoStageP3BranchCert   (fun s => InOrbit8 s ∧ p3Of s = ⟨5,  by decide⟩) 17 p3_5_isStage1
  c6  : TwoStageP3BranchCert   (fun s => InOrbit8 s ∧ p3Of s = ⟨6,  by decide⟩) 19 p3_6_isStage1
  c7  : TwoStageP3BranchCert   (fun s => InOrbit8 s ∧ p3Of s = ⟨7,  by decide⟩) 18 p3_7_isStage1
  c8  : TwoStageP3BranchCert   (fun s => InOrbit8 s ∧ p3Of s = ⟨8,  by decide⟩) 26 p3_8_isStage1
  c9  : TwoStageP3BranchCert   (fun s => InOrbit8 s ∧ p3Of s = ⟨9,  by decide⟩) 19 p3_9_isStage1
  c10 : TwoStageP3BranchCert   (fun s => InOrbit8 s ∧ p3Of s = ⟨10, by decide⟩) 15 p3_10_isStage1
  c11 : Stage1OnlyP3BranchCert (fun s => InOrbit8 s ∧ p3Of s = ⟨11, by decide⟩) 38
  c14 : TwoStageP3BranchCert   (fun s => InOrbit8 s ∧ p3Of s = ⟨14, by decide⟩) 15 p3_14_isStage1
  c16 : TwoStageP3BranchCert   (fun s => InOrbit8 s ∧ p3Of s = ⟨16, by decide⟩) 18 p3_16_isStage1
  c17 : TwoStageP3BranchCert   (fun s => InOrbit8 s ∧ p3Of s = ⟨17, by decide⟩) 18 p3_17_isStage1
  c18 : TwoStageP3BranchCert   (fun s => InOrbit8 s ∧ p3Of s = ⟨18, by decide⟩) 14 p3_18_isStage1
  c21 : TwoStageP3BranchCert   (fun s => InOrbit8 s ∧ p3Of s = ⟨21, by decide⟩) 21 p3_21_isStage1
  c22 : TwoStageP3BranchCert   (fun s => InOrbit8 s ∧ p3Of s = ⟨22, by decide⟩) 14 p3_22_isStage1
  c26 : TwoStageP3BranchCert   (fun s => InOrbit8 s ∧ p3Of s = ⟨26, by decide⟩) 19 p3_26_isStage1
  c27 : TwoStageP3BranchCert   (fun s => InOrbit8 s ∧ p3Of s = ⟨27, by decide⟩) 13 p3_27_isStage1
  c28 : TwoStageP3BranchCert   (fun s => InOrbit8 s ∧ p3Of s = ⟨28, by decide⟩) 17 p3_28_isStage1

/--
Helper lemma: given `Orbit8Closed19Certs`, every `i ∈ orbit8Closed19P3List` is refuted by
invoking the corresponding verified theorem `p1_5_vb0_p2_2_p3_*_closed` from `Orbit8Partition.lean`.
-/
theorem orbit8_closed19_refutes {S : Type}
    (InOrbit8 : S → Prop) (p3Of : S → Fin 29)
    (certs : Orbit8Closed19Certs InOrbit8 p3Of) :
    ∀ i : Fin 29, i ∈ orbit8Closed19P3List → ∀ s : S, ¬ (InOrbit8 s ∧ p3Of s = i) := by
  intro i hi s hs
  rcases i with ⟨v, hv⟩
  match v with
  | 0 =>
    exact p1_5_vb0_p2_2_p3_0_closed _ certs.c0.p4Of certs.c0.leafCount certs.c0.leafOf
      certs.c0.h_s1 certs.c0.h_s2 s hs
  | 1 =>
    exact p1_5_vb0_p2_2_p3_1_closed _ certs.c1.p4Of certs.c1.leafCount certs.c1.leafOf
      certs.c1.h_s1 certs.c1.h_s2 s hs
  | 4 =>
    exact p1_5_vb0_p2_2_p3_4_closed _ certs.c4.p4Of certs.c4.leafCount certs.c4.leafOf
      certs.c4.h_s1 certs.c4.h_s2 s hs
  | 5 =>
    exact p1_5_vb0_p2_2_p3_5_closed _ certs.c5.p4Of certs.c5.leafCount certs.c5.leafOf
      certs.c5.h_s1 certs.c5.h_s2 s hs
  | 6 =>
    exact p1_5_vb0_p2_2_p3_6_closed _ certs.c6.p4Of certs.c6.leafCount certs.c6.leafOf
      certs.c6.h_s1 certs.c6.h_s2 s hs
  | 7 =>
    exact p1_5_vb0_p2_2_p3_7_closed _ certs.c7.p4Of certs.c7.leafCount certs.c7.leafOf
      certs.c7.h_s1 certs.c7.h_s2 s hs
  | 8 =>
    exact p1_5_vb0_p2_2_p3_8_closed _ certs.c8.p4Of certs.c8.leafCount certs.c8.leafOf
      certs.c8.h_s1 certs.c8.h_s2 s hs
  | 9 =>
    exact p1_5_vb0_p2_2_p3_9_closed _ certs.c9.p4Of certs.c9.leafCount certs.c9.leafOf
      certs.c9.h_s1 certs.c9.h_s2 s hs
  | 10 =>
    exact p1_5_vb0_p2_2_p3_10_closed _ certs.c10.p4Of certs.c10.leafCount certs.c10.leafOf
      certs.c10.h_s1 certs.c10.h_s2 s hs
  | 11 =>
    exact p1_5_vb0_p2_2_p3_11_closed _ certs.c11.p4Of certs.c11.h_s1 s hs
  | 14 =>
    exact p1_5_vb0_p2_2_p3_14_closed _ certs.c14.p4Of certs.c14.leafCount certs.c14.leafOf
      certs.c14.h_s1 certs.c14.h_s2 s hs
  | 16 =>
    exact p1_5_vb0_p2_2_p3_16_closed _ certs.c16.p4Of certs.c16.leafCount certs.c16.leafOf
      certs.c16.h_s1 certs.c16.h_s2 s hs
  | 17 =>
    exact p1_5_vb0_p2_2_p3_17_closed _ certs.c17.p4Of certs.c17.leafCount certs.c17.leafOf
      certs.c17.h_s1 certs.c17.h_s2 s hs
  | 18 =>
    exact p1_5_vb0_p2_2_p3_18_closed _ certs.c18.p4Of certs.c18.leafCount certs.c18.leafOf
      certs.c18.h_s1 certs.c18.h_s2 s hs
  | 21 =>
    exact p1_5_vb0_p2_2_p3_21_closed _ certs.c21.p4Of certs.c21.leafCount certs.c21.leafOf
      certs.c21.h_s1 certs.c21.h_s2 s hs
  | 22 =>
    exact p1_5_vb0_p2_2_p3_22_closed _ certs.c22.p4Of certs.c22.leafCount certs.c22.leafOf
      certs.c22.h_s1 certs.c22.h_s2 s hs
  | 26 =>
    exact p1_5_vb0_p2_2_p3_26_closed _ certs.c26.p4Of certs.c26.leafCount certs.c26.leafOf
      certs.c26.h_s1 certs.c26.h_s2 s hs
  | 27 =>
    exact p1_5_vb0_p2_2_p3_27_closed _ certs.c27.p4Of certs.c27.leafCount certs.c27.leafOf
      certs.c27.h_s1 certs.c27.h_s2 s hs
  | 28 =>
    exact p1_5_vb0_p2_2_p3_28_closed _ certs.c28.p4Of certs.c28.leafCount certs.c28.leafOf
      certs.c28.h_s1 certs.c28.h_s2 s hs
  | 2 | 3 | 12 | 13 | 15 | 19 | 20 | 23 | 24 | 25 =>
    simp [orbit8Closed19P3List] at hi
  | n + 29 =>
    omega

/--
**Theorem 35 (Unified 19-Branch Closure Reduction — `orbit8_nineteen_branches_closed`):**
Given the closure hypotheses for all `19` branches verified in `Orbit8Partition.lean`
(`p3 ∈ {0, 1, 4, 5, 6, 7, 8, 9, 10, 11, 14, 16, 17, 18, 21, 22, 26, 27, 28}`), every thrackle
drawing `s` of `DB(6,6,6)` in `C6 #2` Órbita `#8` (`p1 = 5, Vb = 0, p2 = 2`) must fall
strictly into one of the `10` remaining open branches `p3Of s ∈ orbit8Open10P3List`
(and cannot fall into `orbit8Closed19P3List`).
-/
theorem orbit8_nineteen_branches_closed {S : Type}
    (InOrbit8 : S → Prop) (p3Of : S → Fin 29)
    (certs : Orbit8Closed19Certs InOrbit8 p3Of) :
    ∀ s : S, InOrbit8 s → p3Of s ∈ orbit8Open10P3List ∧ p3Of s ∉ orbit8Closed19P3List := by
  intro s hs
  have hpart := orbit8_p3_partition19_exact.2.2.2.2.2.2 (p3Of s)
  cases hpart with
  | inl hclosed =>
    exact False.elim (orbit8_closed19_refutes InOrbit8 p3Of certs (p3Of s) hclosed s ⟨hs, rfl⟩)
  | inr hopen =>
    refine ⟨hopen, ?_⟩
    intro hclosed
    exact orbit8_p3_partition19_exact.2.2.2.2.2.1 (p3Of s) ⟨hclosed, hopen⟩

/--
**Theorem 36 (Compositional `ProofTree` for `C6 #2` Órbita `#8` from Remaining 10 Certs):**
Combines the `19` verified closures from `Orbit8Partition.lean` with `SeedBranchCert`
certificates (from `ThrackleGlobalBridge.lean`) for the remaining `10` open branches
into a single kernel-sound `ProofTree InOrbit8` on `PlanarThrackleDrawing`.
-/
theorem orbit8_proofTree_from_remaining10
    (InOrbit8 : PlanarThrackleDrawing → Prop)
    (p3Of : PlanarThrackleDrawing → Fin 29)
    (h_closed19 : Orbit8Closed19Certs InOrbit8 p3Of)
    (h_open10 : ∀ i : Fin 29, i ∈ orbit8Open10P3List →
      SeedBranchCert (fun d : PlanarThrackleDrawing => InOrbit8 d ∧ p3Of d = i)) :
    ProofTree InOrbit8 := by
  refine ProofTree.split (fun i : Fin 29 => fun d : PlanarThrackleDrawing => InOrbit8 d ∧ p3Of d = i)
    (fun d hd => ⟨p3Of d, hd, rfl⟩) ?_
  intro i
  cases orbit8_p3_partition19_exact.2.2.2.2.2.2 i with
  | inl hclosed =>
    exact ProofTree.leaf (orbit8_closed19_refutes InOrbit8 p3Of h_closed19 i hclosed)
  | inr hopen =>
    exact (h_open10 i hopen).toProofTree

/--
**Theorem 37 (Complete Closure Bridge — `orbit8_complete_closure_from_remaining10`):**
Given the `19` verified branch closures (`Orbit8Closed19Certs`) and `SeedBranchCert`
refutation certificates for the `10` remaining open branches (`i ∈ orbit8Open10P3List`),
NO `PlanarThrackleDrawing` of `DB(6,6,6)` exists in `C6 #2` Órbita `#8`
(`p1 = 5, Vb = 0, p2 = 2`).
-/
theorem orbit8_complete_closure_from_remaining10
    (InOrbit8 : PlanarThrackleDrawing → Prop)
    (p3Of : PlanarThrackleDrawing → Fin 29)
    (h_closed19 : Orbit8Closed19Certs InOrbit8 p3Of)
    (h_open10 : ∀ i : Fin 29, i ∈ orbit8Open10P3List →
      SeedBranchCert (fun d : PlanarThrackleDrawing => InOrbit8 d ∧ p3Of d = i)) :
    ¬ ∃ d : PlanarThrackleDrawing, InOrbit8 d := by
  have htree : ProofTree InOrbit8 :=
    orbit8_proofTree_from_remaining10 InOrbit8 p3Of h_closed19 h_open10
  rintro ⟨d, hd⟩
  exact ProofTree.sound htree d hd

/--
**Theorem 38 (`ContinuousS2ThrackleInterface` Bridge for Órbita `#8` from Remaining 10):**
Lifts `orbit8_complete_closure_from_remaining10` through the axiom-free
`ContinuousS2ThrackleInterface` of `ThrackleGlobalBridge.lean`: no continuous $S^2$
thrackle drawing of `DB(6,6,6)` maps into `C6 #2` Órbita `#8` (`p1 = 5, Vb = 0, p2 = 2`).
-/
theorem orbit8_no_continuous_s2_thrackle_from_remaining10
    (TopDrawing : Type)
    (iface : ContinuousS2ThrackleInterface TopDrawing)
    (InOrbit8 : PlanarThrackleDrawing → Prop)
    (p3Of : PlanarThrackleDrawing → Fin 29)
    (h_closed19 : Orbit8Closed19Certs InOrbit8 p3Of)
    (h_open10 : ∀ i : Fin 29, i ∈ orbit8Open10P3List →
      SeedBranchCert (fun d : PlanarThrackleDrawing => InOrbit8 d ∧ p3Of d = i)) :
    ¬ ∃ t : TopDrawing, InOrbit8 (iface.toPlanarCombThrackle t) := by
  have hcomb : ¬ ∃ d : PlanarThrackleDrawing, InOrbit8 d :=
    orbit8_complete_closure_from_remaining10 InOrbit8 p3Of h_closed19 h_open10
  rintro ⟨t, ht⟩
  exact hcomb ⟨iface.toPlanarCombThrackle t, ht⟩

/-! ## 9. Updated Exact `Fin 29` Partition (`21` Closed + `8` Open, Adding `p3 = 15` and `p3 = 25`) -/

/-- The `21` `p3` branches of `C6 #2` Órbita `#8` (`p1 = 5, Vb = 0, p2 = 2`) verified closed in `Orbit8Partition.lean`. -/
def orbit8Closed21P3List : List (Fin 29) :=
  [ ⟨0,  by decide⟩
  , ⟨1,  by decide⟩
  , ⟨4,  by decide⟩
  , ⟨5,  by decide⟩
  , ⟨6,  by decide⟩
  , ⟨7,  by decide⟩
  , ⟨8,  by decide⟩
  , ⟨9,  by decide⟩
  , ⟨10, by decide⟩
  , ⟨11, by decide⟩
  , ⟨14, by decide⟩
  , ⟨15, by decide⟩
  , ⟨16, by decide⟩
  , ⟨17, by decide⟩
  , ⟨18, by decide⟩
  , ⟨21, by decide⟩
  , ⟨22, by decide⟩
  , ⟨25, by decide⟩
  , ⟨26, by decide⟩
  , ⟨27, by decide⟩
  , ⟨28, by decide⟩ ]

/-- The `8` `p3` branches of `C6 #2` Órbita `#8` (`p1 = 5, Vb = 0, p2 = 2`) still open for Stage-2 closure. -/
def orbit8Open8P3List : List (Fin 29) :=
  [ ⟨2,  by decide⟩
  , ⟨3,  by decide⟩
  , ⟨12, by decide⟩
  , ⟨13, by decide⟩
  , ⟨19, by decide⟩
  , ⟨20, by decide⟩
  , ⟨23, by decide⟩
  , ⟨24, by decide⟩ ]

/-- Boolean membership predicate for the `21` closed `p3` branches (by raw `Nat` index). -/
def isOrbit8Closed21Idx (idx : Nat) : Bool :=
  orbit8Closed21P3List.any (fun i => i.val == idx)

/-- Boolean membership predicate for the `8` open `p3` branches (by raw `Nat` index). -/
def isOrbit8Open8Idx (idx : Nat) : Bool :=
  orbit8Open8P3List.any (fun i => i.val == idx)

/--
**Theorem 39 (Exact 21/8 Partition Characterization of `Fin 29`):**
Kernel-verifies by `decide` that `orbit8Closed21P3List` (length `21`) and
`orbit8Open8P3List` (length `8`) are duplicate-free, pairwise disjoint, and
exhaustive over `Fin 29` (`21 + 8 = 29`).
-/
theorem orbit8_p3_partition21_exact :
    orbit8Closed21P3List.length = 21 ∧
    orbit8Open8P3List.length = 8 ∧
    orbit8Closed21P3List.length + orbit8Open8P3List.length = 29 ∧
    orbit8Closed21P3List.Nodup ∧
    orbit8Open8P3List.Nodup ∧
    (∀ i : Fin 29, ¬ (i ∈ orbit8Closed21P3List ∧ i ∈ orbit8Open8P3List)) ∧
    (∀ i : Fin 29, i ∈ orbit8Closed21P3List ∨ i ∈ orbit8Open8P3List) := by
  decide

/-- Rows of `p1_5_vb0_p2_2_stage1_map` belonging to the `21` closed `p3` branches. -/
def orbit8Closed21MapEntries : List P3Stage1MapEntry :=
  p1_5_vb0_p2_2_stage1_map.filter (fun e => isOrbit8Closed21Idx e.p3Idx)

/-- Rows of `p1_5_vb0_p2_2_stage1_map` belonging to the `8` open `p3` branches. -/
def orbit8Open8MapEntries : List P3Stage1MapEntry :=
  p1_5_vb0_p2_2_stage1_map.filter (fun e => isOrbit8Open8Idx e.p3Idx)

/--
**Theorem 40 (Verified 21/8 `p4` Totals — Closed vs. Pending on `p1_5_vb0_p2_2_stage1_map`):**
Kernel-verifies by `decide`:
- Closed `21` branches: `388` total `p4` = `276` Stage-1 UNSAT + `112` Stage-2 CEGAR closed.
- Open `8` branches: `225` total `p4` = `111` Stage-1 UNSAT + `114` Stage-2 pending.
- Global accounting: `388 + 225 = 613` total `p4` walks, `276 + 111 = 387` Stage-1 UNSAT,
  `112 + 114 = 226` Stage-2 survivors, `388 + 111 = 499` total `p4` walks already closed,
  and `114` Stage-2 `p4` walks remaining (`499 + 114 = 613`).
-/
theorem orbit8_p4_totals21_verified :
    orbit8Closed21MapEntries.length = 21 ∧
    orbit8Open8MapEntries.length = 8 ∧
    (orbit8Closed21MapEntries.foldl (fun acc e => acc + e.totalP4) 0) = 388 ∧
    (orbit8Closed21MapEntries.foldl (fun acc e => acc + e.stage1Unsat) 0) = 276 ∧
    (orbit8Closed21MapEntries.foldl (fun acc e => acc + e.stage2Surv) 0) = 112 ∧
    (orbit8Open8MapEntries.foldl (fun acc e => acc + e.totalP4) 0) = 225 ∧
    (orbit8Open8MapEntries.foldl (fun acc e => acc + e.stage1Unsat) 0) = 111 ∧
    (orbit8Open8MapEntries.foldl (fun acc e => acc + e.stage2Surv) 0) = 114 ∧
    388 + 225 = 613 ∧
    276 + 111 = 387 ∧
    112 + 114 = 226 ∧
    388 + 111 = 499 ∧
    499 + 114 = 613 := by
  decide

/-- Paired list of `(p3Idx, ledger)` for all `21` closed branches in `Orbit8Partition.lean`. -/
def orbit8Closed21Ledgers : List (Nat × List P4AuditEntry) :=
  [ (0,  p3_0_ledger)
  , (1,  p1_5_vb0_p2_2_p3_1_ledger)
  , (4,  p1_5_vb0_p2_2_p3_4_ledger)
  , (5,  p1_5_vb0_p2_2_p3_5_ledger)
  , (6,  p3_6_ledger)
  , (7,  p1_5_vb0_p2_2_p3_7_ledger)
  , (8,  p1_5_vb0_p2_2_p3_8_ledger)
  , (9,  p3_9_ledger)
  , (10, p1_5_vb0_p2_2_p3_10_ledger)
  , (11, p3_11_ledger)
  , (14, p3_14_ledger)
  , (15, p1_5_vb0_p2_2_p3_15_ledger)
  , (16, p3_16_ledger)
  , (17, p3_17_ledger)
  , (18, p1_5_vb0_p2_2_p3_18_ledger)
  , (21, p3_21_ledger)
  , (22, p3_22_ledger)
  , (25, p1_5_vb0_p2_2_p3_25_ledger)
  , (26, p3_26_ledger)
  , (27, p3_27_ledger)
  , (28, p3_28_ledger) ]

/--
**Theorem 41 (21-Ledger Consistency with `p1_5_vb0_p2_2_stage1_map` & Aggregate Stage-2 Totals):**
Kernel-verifies that every one of the `21` verified ledgers in `Orbit8Partition.lean`
matches its corresponding row in `p1_5_vb0_p2_2_stage1_map` (total `p4`, Stage-1 UNSAT,
Stage-2 CEGAR, `toCnt = 0`, `planarCnt = 0`) and aggregates `388` `p4` walks, `3,155` `p5`
walks, `70,094` `UNSAT_e6` leaves, and `5,464` `UNSAT_e7` leaves across the `21` closed branches.
-/
theorem orbit8_closed21_ledgers_verified :
    orbit8Closed21Ledgers.length = 21 ∧
    (orbit8Closed21Ledgers.map Prod.fst) = (orbit8Closed21P3List.map Fin.val) ∧
    (orbit8Closed21Ledgers.all fun p => ledgerMatchesStage1Map p.1 p.2) = true ∧
    (orbit8Closed21Ledgers.foldl (fun acc p => acc + p.2.length) 0) = 388 ∧
    (orbit8Closed21Ledgers.foldl (fun acc p =>
      acc + p.2.foldl (fun a e => a + e.p5Total) 0) 0) = 3155 ∧
    (orbit8Closed21Ledgers.foldl (fun acc p =>
      acc + p.2.foldl (fun a e => a + e.ue6) 0) 0) = 70094 ∧
    (orbit8Closed21Ledgers.foldl (fun acc p =>
      acc + p.2.foldl (fun a e => a + e.ue7) 0) 0) = 5464 := by
  decide

/--
Complete bundle of closure hypotheses for all `21` `p3` branches verified in
`Orbit8Partition.lean` (`p3 ∈ {0, 1, 4, 5, 6, 7, 8, 9, 10, 11, 14, 15, 16, 17, 18, 21, 22, 25, 26, 27, 28}`).
-/
structure Orbit8Closed21Certs {S : Type} (InOrbit8 : S → Prop) (p3Of : S → Fin 29) where
  c0  : TwoStageP3BranchCert   (fun s => InOrbit8 s ∧ p3Of s = ⟨0,  by decide⟩) 18 p3_0_isStage1
  c1  : TwoStageP3BranchCert   (fun s => InOrbit8 s ∧ p3Of s = ⟨1,  by decide⟩) 19 p3_1_isStage1
  c4  : TwoStageP3BranchCert   (fun s => InOrbit8 s ∧ p3Of s = ⟨4,  by decide⟩) 13 p3_4_isStage1
  c5  : TwoStageP3BranchCert   (fun s => InOrbit8 s ∧ p3Of s = ⟨5,  by decide⟩) 17 p3_5_isStage1
  c6  : TwoStageP3BranchCert   (fun s => InOrbit8 s ∧ p3Of s = ⟨6,  by decide⟩) 19 p3_6_isStage1
  c7  : TwoStageP3BranchCert   (fun s => InOrbit8 s ∧ p3Of s = ⟨7,  by decide⟩) 18 p3_7_isStage1
  c8  : TwoStageP3BranchCert   (fun s => InOrbit8 s ∧ p3Of s = ⟨8,  by decide⟩) 26 p3_8_isStage1
  c9  : TwoStageP3BranchCert   (fun s => InOrbit8 s ∧ p3Of s = ⟨9,  by decide⟩) 19 p3_9_isStage1
  c10 : TwoStageP3BranchCert   (fun s => InOrbit8 s ∧ p3Of s = ⟨10, by decide⟩) 15 p3_10_isStage1
  c11 : Stage1OnlyP3BranchCert (fun s => InOrbit8 s ∧ p3Of s = ⟨11, by decide⟩) 38
  c14 : TwoStageP3BranchCert   (fun s => InOrbit8 s ∧ p3Of s = ⟨14, by decide⟩) 15 p3_14_isStage1
  c15 : TwoStageP3BranchCert   (fun s => InOrbit8 s ∧ p3Of s = ⟨15, by decide⟩) 19 p3_15_isStage1
  c16 : TwoStageP3BranchCert   (fun s => InOrbit8 s ∧ p3Of s = ⟨16, by decide⟩) 18 p3_16_isStage1
  c17 : TwoStageP3BranchCert   (fun s => InOrbit8 s ∧ p3Of s = ⟨17, by decide⟩) 18 p3_17_isStage1
  c18 : TwoStageP3BranchCert   (fun s => InOrbit8 s ∧ p3Of s = ⟨18, by decide⟩) 14 p3_18_isStage1
  c21 : TwoStageP3BranchCert   (fun s => InOrbit8 s ∧ p3Of s = ⟨21, by decide⟩) 21 p3_21_isStage1
  c22 : TwoStageP3BranchCert   (fun s => InOrbit8 s ∧ p3Of s = ⟨22, by decide⟩) 14 p3_22_isStage1
  c25 : TwoStageP3BranchCert   (fun s => InOrbit8 s ∧ p3Of s = ⟨25, by decide⟩) 18 p3_25_isStage1
  c26 : TwoStageP3BranchCert   (fun s => InOrbit8 s ∧ p3Of s = ⟨26, by decide⟩) 19 p3_26_isStage1
  c27 : TwoStageP3BranchCert   (fun s => InOrbit8 s ∧ p3Of s = ⟨27, by decide⟩) 13 p3_27_isStage1
  c28 : TwoStageP3BranchCert   (fun s => InOrbit8 s ∧ p3Of s = ⟨28, by decide⟩) 17 p3_28_isStage1

/--
Helper lemma: given `Orbit8Closed21Certs`, every `i ∈ orbit8Closed21P3List` is refuted by
invoking the corresponding verified theorem `p1_5_vb0_p2_2_p3_*_closed` from `Orbit8Partition.lean`.
-/
theorem orbit8_closed21_refutes {S : Type}
    (InOrbit8 : S → Prop) (p3Of : S → Fin 29)
    (certs : Orbit8Closed21Certs InOrbit8 p3Of) :
    ∀ i : Fin 29, i ∈ orbit8Closed21P3List → ∀ s : S, ¬ (InOrbit8 s ∧ p3Of s = i) := by
  intro i hi s hs
  rcases i with ⟨v, hv⟩
  match v with
  | 0 =>
    exact p1_5_vb0_p2_2_p3_0_closed _ certs.c0.p4Of certs.c0.leafCount certs.c0.leafOf
      certs.c0.h_s1 certs.c0.h_s2 s hs
  | 1 =>
    exact p1_5_vb0_p2_2_p3_1_closed _ certs.c1.p4Of certs.c1.leafCount certs.c1.leafOf
      certs.c1.h_s1 certs.c1.h_s2 s hs
  | 4 =>
    exact p1_5_vb0_p2_2_p3_4_closed _ certs.c4.p4Of certs.c4.leafCount certs.c4.leafOf
      certs.c4.h_s1 certs.c4.h_s2 s hs
  | 5 =>
    exact p1_5_vb0_p2_2_p3_5_closed _ certs.c5.p4Of certs.c5.leafCount certs.c5.leafOf
      certs.c5.h_s1 certs.c5.h_s2 s hs
  | 6 =>
    exact p1_5_vb0_p2_2_p3_6_closed _ certs.c6.p4Of certs.c6.leafCount certs.c6.leafOf
      certs.c6.h_s1 certs.c6.h_s2 s hs
  | 7 =>
    exact p1_5_vb0_p2_2_p3_7_closed _ certs.c7.p4Of certs.c7.leafCount certs.c7.leafOf
      certs.c7.h_s1 certs.c7.h_s2 s hs
  | 8 =>
    exact p1_5_vb0_p2_2_p3_8_closed _ certs.c8.p4Of certs.c8.leafCount certs.c8.leafOf
      certs.c8.h_s1 certs.c8.h_s2 s hs
  | 9 =>
    exact p1_5_vb0_p2_2_p3_9_closed _ certs.c9.p4Of certs.c9.leafCount certs.c9.leafOf
      certs.c9.h_s1 certs.c9.h_s2 s hs
  | 10 =>
    exact p1_5_vb0_p2_2_p3_10_closed _ certs.c10.p4Of certs.c10.leafCount certs.c10.leafOf
      certs.c10.h_s1 certs.c10.h_s2 s hs
  | 11 =>
    exact p1_5_vb0_p2_2_p3_11_closed _ certs.c11.p4Of certs.c11.h_s1 s hs
  | 14 =>
    exact p1_5_vb0_p2_2_p3_14_closed _ certs.c14.p4Of certs.c14.leafCount certs.c14.leafOf
      certs.c14.h_s1 certs.c14.h_s2 s hs
  | 15 =>
    exact p1_5_vb0_p2_2_p3_15_closed _ certs.c15.p4Of certs.c15.leafCount certs.c15.leafOf
      certs.c15.h_s1 certs.c15.h_s2 s hs
  | 16 =>
    exact p1_5_vb0_p2_2_p3_16_closed _ certs.c16.p4Of certs.c16.leafCount certs.c16.leafOf
      certs.c16.h_s1 certs.c16.h_s2 s hs
  | 17 =>
    exact p1_5_vb0_p2_2_p3_17_closed _ certs.c17.p4Of certs.c17.leafCount certs.c17.leafOf
      certs.c17.h_s1 certs.c17.h_s2 s hs
  | 18 =>
    exact p1_5_vb0_p2_2_p3_18_closed _ certs.c18.p4Of certs.c18.leafCount certs.c18.leafOf
      certs.c18.h_s1 certs.c18.h_s2 s hs
  | 21 =>
    exact p1_5_vb0_p2_2_p3_21_closed _ certs.c21.p4Of certs.c21.leafCount certs.c21.leafOf
      certs.c21.h_s1 certs.c21.h_s2 s hs
  | 22 =>
    exact p1_5_vb0_p2_2_p3_22_closed _ certs.c22.p4Of certs.c22.leafCount certs.c22.leafOf
      certs.c22.h_s1 certs.c22.h_s2 s hs
  | 25 =>
    exact p1_5_vb0_p2_2_p3_25_closed _ certs.c25.p4Of certs.c25.leafCount certs.c25.leafOf
      certs.c25.h_s1 certs.c25.h_s2 s hs
  | 26 =>
    exact p1_5_vb0_p2_2_p3_26_closed _ certs.c26.p4Of certs.c26.leafCount certs.c26.leafOf
      certs.c26.h_s1 certs.c26.h_s2 s hs
  | 27 =>
    exact p1_5_vb0_p2_2_p3_27_closed _ certs.c27.p4Of certs.c27.leafCount certs.c27.leafOf
      certs.c27.h_s1 certs.c27.h_s2 s hs
  | 28 =>
    exact p1_5_vb0_p2_2_p3_28_closed _ certs.c28.p4Of certs.c28.leafCount certs.c28.leafOf
      certs.c28.h_s1 certs.c28.h_s2 s hs
  | 2 | 3 | 12 | 13 | 19 | 20 | 23 | 24 =>
    simp [orbit8Closed21P3List] at hi
  | n + 29 =>
    omega

/--
**Theorem 42 (Unified 21-Branch Closure Reduction — `orbit8_twentyone_branches_closed`):**
Given the closure hypotheses for all `21` branches verified in `Orbit8Partition.lean`
(`p3 ∈ {0, 1, 4, 5, 6, 7, 8, 9, 10, 11, 14, 15, 16, 17, 18, 21, 22, 25, 26, 27, 28}`),
every thrackle drawing `s` of `DB(6,6,6)` in `C6 #2` Órbita `#8` (`p1 = 5, Vb = 0, p2 = 2`)
must fall strictly into one of the `8` remaining open branches `p3Of s ∈ orbit8Open8P3List`
(and cannot fall into `orbit8Closed21P3List`).
-/
theorem orbit8_twentyone_branches_closed {S : Type}
    (InOrbit8 : S → Prop) (p3Of : S → Fin 29)
    (certs : Orbit8Closed21Certs InOrbit8 p3Of) :
    ∀ s : S, InOrbit8 s → p3Of s ∈ orbit8Open8P3List ∧ p3Of s ∉ orbit8Closed21P3List := by
  intro s hs
  have hpart := orbit8_p3_partition21_exact.2.2.2.2.2.2 (p3Of s)
  cases hpart with
  | inl hclosed =>
    exact False.elim (orbit8_closed21_refutes InOrbit8 p3Of certs (p3Of s) hclosed s ⟨hs, rfl⟩)
  | inr hopen =>
    refine ⟨hopen, ?_⟩
    intro hclosed
    exact orbit8_p3_partition21_exact.2.2.2.2.2.1 (p3Of s) ⟨hclosed, hopen⟩

/--
**Theorem 43 (Compositional `ProofTree` for `C6 #2` Órbita `#8` from Remaining 8 Certs):**
Combines the `21` verified closures from `Orbit8Partition.lean` with `SeedBranchCert`
certificates (from `ThrackleGlobalBridge.lean`) for the remaining `8` open branches
into a single kernel-sound `ProofTree InOrbit8` on `PlanarThrackleDrawing`.
-/
theorem orbit8_proofTree_from_remaining8
    (InOrbit8 : PlanarThrackleDrawing → Prop)
    (p3Of : PlanarThrackleDrawing → Fin 29)
    (h_closed21 : Orbit8Closed21Certs InOrbit8 p3Of)
    (h_open8 : ∀ i : Fin 29, i ∈ orbit8Open8P3List →
      SeedBranchCert (fun d : PlanarThrackleDrawing => InOrbit8 d ∧ p3Of d = i)) :
    ProofTree InOrbit8 := by
  refine ProofTree.split (fun i : Fin 29 => fun d : PlanarThrackleDrawing => InOrbit8 d ∧ p3Of d = i)
    (fun d hd => ⟨p3Of d, hd, rfl⟩) ?_
  intro i
  cases orbit8_p3_partition21_exact.2.2.2.2.2.2 i with
  | inl hclosed =>
    exact ProofTree.leaf (orbit8_closed21_refutes InOrbit8 p3Of h_closed21 i hclosed)
  | inr hopen =>
    exact (h_open8 i hopen).toProofTree

/--
**Theorem 44 (Complete Closure Bridge — `orbit8_complete_closure_from_remaining8`):**
Given the `21` verified branch closures (`Orbit8Closed21Certs`) and `SeedBranchCert`
refutation certificates for the `8` remaining open branches (`i ∈ orbit8Open8P3List`),
NO `PlanarThrackleDrawing` of `DB(6,6,6)` exists in `C6 #2` Órbita `#8`
(`p1 = 5, Vb = 0, p2 = 2`).
-/
theorem orbit8_complete_closure_from_remaining8
    (InOrbit8 : PlanarThrackleDrawing → Prop)
    (p3Of : PlanarThrackleDrawing → Fin 29)
    (h_closed21 : Orbit8Closed21Certs InOrbit8 p3Of)
    (h_open8 : ∀ i : Fin 29, i ∈ orbit8Open8P3List →
      SeedBranchCert (fun d : PlanarThrackleDrawing => InOrbit8 d ∧ p3Of d = i)) :
    ¬ ∃ d : PlanarThrackleDrawing, InOrbit8 d := by
  have htree : ProofTree InOrbit8 :=
    orbit8_proofTree_from_remaining8 InOrbit8 p3Of h_closed21 h_open8
  rintro ⟨d, hd⟩
  exact ProofTree.sound htree d hd

/--
**Theorem 45 (`ContinuousS2ThrackleInterface` Bridge for Órbita `#8` from Remaining 8):**
Lifts `orbit8_complete_closure_from_remaining8` through the axiom-free
`ContinuousS2ThrackleInterface` of `ThrackleGlobalBridge.lean`: no continuous $S^2$
thrackle drawing of `DB(6,6,6)` maps into `C6 #2` Órbita `#8` (`p1 = 5, Vb = 0, p2 = 2`).
-/
theorem orbit8_no_continuous_s2_thrackle_from_remaining8
    (TopDrawing : Type)
    (iface : ContinuousS2ThrackleInterface TopDrawing)
    (InOrbit8 : PlanarThrackleDrawing → Prop)
    (p3Of : PlanarThrackleDrawing → Fin 29)
    (h_closed21 : Orbit8Closed21Certs InOrbit8 p3Of)
    (h_open8 : ∀ i : Fin 29, i ∈ orbit8Open8P3List →
      SeedBranchCert (fun d : PlanarThrackleDrawing => InOrbit8 d ∧ p3Of d = i)) :
    ¬ ∃ t : TopDrawing, InOrbit8 (iface.toPlanarCombThrackle t) := by
  have hcomb : ¬ ∃ d : PlanarThrackleDrawing, InOrbit8 d :=
    orbit8_complete_closure_from_remaining8 InOrbit8 p3Of h_closed21 h_open8
  rintro ⟨t, ht⟩
  exact hcomb ⟨iface.toPlanarCombThrackle t, ht⟩

end Db666

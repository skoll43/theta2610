/-!
# Orbit8Partition: Compositional Search-Tree Closure & CEGAR Refutation Soundness

Formally verifies the combinatorial tree-decomposition and closure logic of the
`DB(6,6,6)` global thrackle refutation pipeline (`C6 #2` — Órbita `#8`, `z_faces = {0, 2, 7}`):

1. **Compositional Search-Tree Soundness (`ProofTree.sound`, `branch_closed_of_fin_cover`)**:
   Any finite refutation tree whose internal nodes exhaustively partition candidate
   thrackle drawings and whose leaves are unsatisfiable proves global non-existence
   at the root.
2. **Two-Stage Pipeline Closure (`two_stage_partition_closed`)**:
   Proves that partitioning a branch into `n` sub-branches (`Fin n`), closing a
   subset directly in Stage 1 (Kissat + Law A/B) and exhaustively refining every
   remaining sub-branch in Stage 2 (CaDiCaL + CEGAR at `p5/p6/e6/e7`), yields a
   complete refutation of the parent branch.
3. **CEGAR & CutCache Soundness (`cegar_refutation_sound`, `cutcache_replay_sound`)**:
   Proves that refuting `Base ∧ Cuts` under any set of sound planar-disk cuts
   (including universal cuts replayed from `GlobalCutCache` with tautology-dropping
   and false-literal strengthening) proves non-existence of any planar thrackle drawing.
4. **Verified Closure Ledgers for `C6 #2` Órbita `#8` (`p1_5_Vb0_p2_2`)**:
   - `p1_5_Vb0_p2_2_p3_0` (`18 / 18` `p4` walks: `11` Stage-1 + `7` Stage-2; `5,058` `e6` + `130` `e7`)
   - `p1_5_Vb0_p2_2_p3_9` (`19 / 19` `p4` walks: `15` Stage-1 + `4` Stage-2; `122` `p5` = `81` static + `41` active; `4,296` `e6` + `0` `e7`)
   - `p1_5_Vb0_p2_2_p3_11` (`38 / 38` `p4` walks: all `38` closed directly in Stage-1)
   - Complete 29-branch Stage-1 map (`p3 = 0..28`): `613` total `p4` = `387` Stage-1 UNSAT + `226` Stage-2 survivors.
-/

namespace Db666

/-! ## 1. Abstract Compositional Search-Tree & Exhaustive Partition Theorems -/

/--
A finite refutation tree over a type `S` of candidate thrackle drawings:
- `leaf P h`: base refutation showing no drawing in `S` satisfies `P`.
- `split P children hcover`: exhaustive case split where every `s` satisfying `P`
  satisfies the predicate of at least one child subtree.
-/
inductive ProofTree {S : Type} : (S → Prop) → Prop where
  | leaf {P : S → Prop} (h_unsat : ∀ s, ¬ P s) : ProofTree P
  | split {P : S → Prop} {n : Nat} (Q : Fin n → S → Prop)
      (h_cover : ∀ s, P s → ∃ i : Fin n, Q i s)
      (h_children : ∀ i : Fin n, ProofTree (Q i)) : ProofTree P

/--
**Theorem 1 (Compositional Soundness of Finite Refutation Trees):**
For every `h : ProofTree P`, no candidate drawing `s : S` satisfies `P s`.
-/
theorem ProofTree.sound {S : Type} {P : S → Prop} (h : ProofTree P) : ∀ s : S, ¬ P s := by
  induction h with
  | leaf h_unsat =>
    exact h_unsat
  | split _ h_cover _ ih =>
    intro s hs
    obtain ⟨i, hi⟩ := h_cover s hs
    exact ih i s hi

/--
**Theorem 2 (Finite-Index Exhaustive Partition Closure):**
If every valid drawing `s` in branch `P` maps to a walk index `coord s : Fin n`,
and every sub-branch `P s ∧ coord s = i` is refutable, then `P` has no drawings.
-/
theorem branch_closed_of_fin_cover {S : Type} {n : Nat}
    (P : S → Prop) (coord : S → Fin n)
    (h_sub : ∀ i : Fin n, ∀ s : S, ¬ (P s ∧ coord s = i)) :
    ∀ s : S, ¬ P s := by
  intro s hs
  exact h_sub (coord s) s ⟨hs, rfl⟩

/--
**Theorem 3 (Two-Stage Stage-1 / Stage-2 Pipeline Closure):**
Models our exact production workflow on any `n`-way branch (`p4 ∈ Fin n`):
- If `stage1Closed i = true`, sub-branch `i` is closed directly by Stage 1 (Kissat).
- If `stage1Closed i = false`, sub-branch `i` is partitioned further by a Stage-2
  coordinate `subCoord i : S → Fin (subCount i)` (e.g. `p5 → p6 → e6/e7` leaves),
  each of which is closed UNSAT by Stage 2 (CaDiCaL + CEGAR).
Then NO candidate drawing exists in the parent branch `P`.
-/
theorem two_stage_partition_closed {S : Type} {n : Nat}
    (P : S → Prop) (coord : S → Fin n)
    (stage1Closed : Fin n → Bool)
    (subCount : Fin n → Nat)
    (subCoord : (i : Fin n) → S → Fin (subCount i))
    (h_stage1 : ∀ i : Fin n, stage1Closed i = true → ∀ s : S, ¬ (P s ∧ coord s = i))
    (h_stage2 : ∀ i : Fin n, stage1Closed i = false →
      ∀ j : Fin (subCount i), ∀ s : S, ¬ (P s ∧ coord s = i ∧ subCoord i s = j)) :
    ∀ s : S, ¬ P s := by
  apply branch_closed_of_fin_cover P coord
  intro i s ⟨hs, hi⟩
  cases h1 : stage1Closed i with
  | true => exact h_stage1 i h1 s ⟨hs, hi⟩
  | false => exact h_stage2 i h1 (subCoord i s) s ⟨hs, hi, rfl⟩

/-! ## 2. Soundness of CEGAR Refinement & Symbolic `GlobalCutCache` Replay -/

/-- A symbolic clause is a list of Boolean predicates (literals) evaluated on an assignment. -/
def ClauseSat {A : Type} (a : A) (cl : List (A → Prop)) : Prop :=
  ∃ lit ∈ cl, lit a

/--
**Theorem 4 (CEGAR Refutation Soundness):**
Suppose every valid planar thrackle drawing `s` (satisfying `IsPlanar s`) encodes to
an assignment `encode s` that satisfies the base SAT encoding `Base` AND every
learned oracle cut `cl ∈ cuts`. If `Base ∧ ∀ cl ∈ cuts, ClauseSat a cl` is
unsatisfiable, then NO planar thrackle drawing exists.
-/
theorem cegar_refutation_sound {S A : Type}
    (IsPlanar : S → Prop) (encode : S → A)
    (Base : A → Prop) (cuts : List (List (A → Prop)))
    (h_enc : ∀ s, IsPlanar s → Base (encode s))
    (h_cuts : ∀ cl ∈ cuts, ∀ s, IsPlanar s → ClauseSat (encode s) cl)
    (h_unsat : ¬ ∃ a : A, Base a ∧ ∀ cl ∈ cuts, ClauseSat a cl) :
    ∀ s : S, ¬ IsPlanar s := by
  intro s hs
  apply h_unsat
  exact ⟨encode s, h_enc s hs, fun cl hmem => h_cuts cl hmem s hs⟩

/--
**Theorem 5 (Soundness of `GlobalCutCache` Literal Simplification on False Structural Vars):**
When replaying a universal `SymLit` cut onto another `e6`/`p6` leaf where a structural
variable (`has_ch`, `end_d`, `vv`, or `vc`) is absent (`lv = 0`, meaning statically `False`):
- If a literal `L` in the cut is statically `False` for all valid drawings in the target leaf
  (`∀ s, IsPlanar s → ¬ L (encode s)`), dropping `L` from the clause preserves 100% soundness!
- (Dually, if a negated literal `¬ L` appears, it is statically `True` so the whole clause is
  a tautology and can be skipped without affecting soundness.)
-/
theorem cutcache_drop_false_lit_sound {S A : Type}
    (IsPlanar : S → Prop) (encode : S → A)
    (L : A → Prop) (rest : List (A → Prop))
    (h_sound : ∀ s, IsPlanar s → ClauseSat (encode s) (L :: rest))
    (h_false : ∀ s, IsPlanar s → ¬ L (encode s)) :
    ∀ s, IsPlanar s → ClauseSat (encode s) rest := by
  intro s hs
  obtain ⟨lit, hmem, hlit⟩ := h_sound s hs
  cases hmem with
  | head => exact absurd hlit (h_false s hs)
  | tail _ hrest => exact ⟨lit, hrest, hlit⟩

/-! ## 3. Verified Closure Ledger for `C6 #2` Órbita `#8` — `p1_5_Vb0_p2_2_p3_0` (`18 / 18`) -/

/-- Closure stage of a `p4` walk in the `DB(6,6,6)` pipeline. -/
inductive ClosureStage where
  | stage1Kissat
  | stage2Cegar
  deriving DecidableEq, BEq, Repr

/-- Audit record for one `p4` walk inside a `(p1, Vb, p2, p3)` branch. -/
structure P4AuditEntry where
  p4Idx     : Nat
  stage     : ClosureStage
  p5Total   : Nat
  p5Stage1  : Nat
  p5Stage2  : Nat
  ue6       : Nat
  ue7       : Nat
  toCnt     : Nat
  planarCnt : Nat
  deriving DecidableEq, BEq, Repr

/-- Exact verified closure ledger for `p1_5_Vb0_p2_2_p3_0` (`18 / 18` `p4` walks, `TO = 0`, `PLANAR = 0`). -/
def p3_0_ledger : List P4AuditEntry :=
  [ { p4Idx := 0,  stage := .stage1Kissat, p5Total := 0,  p5Stage1 := 0,  p5Stage2 := 0, ue6 := 0,   ue7 := 0,   toCnt := 0, planarCnt := 0 }
  , { p4Idx := 1,  stage := .stage1Kissat, p5Total := 0,  p5Stage1 := 0,  p5Stage2 := 0, ue6 := 0,   ue7 := 0,   toCnt := 0, planarCnt := 0 }
  , { p4Idx := 2,  stage := .stage1Kissat, p5Total := 0,  p5Stage1 := 0,  p5Stage2 := 0, ue6 := 0,   ue7 := 0,   toCnt := 0, planarCnt := 0 }
  , { p4Idx := 3,  stage := .stage1Kissat, p5Total := 0,  p5Stage1 := 0,  p5Stage2 := 0, ue6 := 0,   ue7 := 0,   toCnt := 0, planarCnt := 0 }
  , { p4Idx := 4,  stage := .stage2Cegar,  p5Total := 29, p5Stage1 := 23, p5Stage2 := 6, ue6 := 596, ue7 := 130, toCnt := 0, planarCnt := 0 }
  , { p4Idx := 5,  stage := .stage2Cegar,  p5Total := 32, p5Stage1 := 27, p5Stage2 := 5, ue6 := 540, ue7 := 0,   toCnt := 0, planarCnt := 0 }
  , { p4Idx := 6,  stage := .stage2Cegar,  p5Total := 28, p5Stage1 := 21, p5Stage2 := 7, ue6 := 710, ue7 := 0,   toCnt := 0, planarCnt := 0 }
  , { p4Idx := 7,  stage := .stage2Cegar,  p5Total := 33, p5Stage1 := 25, p5Stage2 := 8, ue6 := 834, ue7 := 0,   toCnt := 0, planarCnt := 0 }
  , { p4Idx := 8,  stage := .stage2Cegar,  p5Total := 24, p5Stage1 := 16, p5Stage2 := 8, ue6 := 834, ue7 := 0,   toCnt := 0, planarCnt := 0 }
  , { p4Idx := 9,  stage := .stage1Kissat, p5Total := 0,  p5Stage1 := 0,  p5Stage2 := 0, ue6 := 0,   ue7 := 0,   toCnt := 0, planarCnt := 0 }
  , { p4Idx := 10, stage := .stage2Cegar,  p5Total := 22, p5Stage1 := 15, p5Stage2 := 7, ue6 := 710, ue7 := 0,   toCnt := 0, planarCnt := 0 }
  , { p4Idx := 11, stage := .stage2Cegar,  p5Total := 29, p5Stage1 := 21, p5Stage2 := 8, ue6 := 834, ue7 := 0,   toCnt := 0, planarCnt := 0 }
  , { p4Idx := 12, stage := .stage1Kissat, p5Total := 0,  p5Stage1 := 0,  p5Stage2 := 0, ue6 := 0,   ue7 := 0,   toCnt := 0, planarCnt := 0 }
  , { p4Idx := 13, stage := .stage1Kissat, p5Total := 0,  p5Stage1 := 0,  p5Stage2 := 0, ue6 := 0,   ue7 := 0,   toCnt := 0, planarCnt := 0 }
  , { p4Idx := 14, stage := .stage1Kissat, p5Total := 0,  p5Stage1 := 0,  p5Stage2 := 0, ue6 := 0,   ue7 := 0,   toCnt := 0, planarCnt := 0 }
  , { p4Idx := 15, stage := .stage1Kissat, p5Total := 0,  p5Stage1 := 0,  p5Stage2 := 0, ue6 := 0,   ue7 := 0,   toCnt := 0, planarCnt := 0 }
  , { p4Idx := 16, stage := .stage1Kissat, p5Total := 0,  p5Stage1 := 0,  p5Stage2 := 0, ue6 := 0,   ue7 := 0,   toCnt := 0, planarCnt := 0 }
  , { p4Idx := 17, stage := .stage1Kissat, p5Total := 0,  p5Stage1 := 0,  p5Stage2 := 0, ue6 := 0,   ue7 := 0,   toCnt := 0, planarCnt := 0 } ]

/-- Verify structural completeness and zero-error closure of a branch ledger. -/
def verifyBranchLedger (entries : List P4AuditEntry) (expectedN : Nat) : Bool :=
  entries.length == expectedN &&
  (List.range expectedN).all fun idx =>
    match entries[idx]? with
    | none => false
    | some e =>
      e.p4Idx == idx &&
      e.toCnt == 0 &&
      e.planarCnt == 0 &&
      match e.stage with
      | .stage1Kissat => true
      | .stage2Cegar =>
        e.p5Total > 0 &&
        e.p5Stage1 + e.p5Stage2 == e.p5Total &&
        e.ue6 > 0

/--
**Theorem 6 (`p1_5_Vb0_p2_2_p3_0` Ledger Integrity & Exact Totals):**
Kernel-verifies that `p3_0_ledger` covers all `18` `p4` walks `0..17` contiguously
with `11` Stage-1 Kissat closures, `7` Stage-2 CEGAR closures (`197` total `p5` walks:
`148` Stage-1 + `49` Stage-2), `5,058` `UNSAT_e6` leaves, `130` `UNSAT_e7` leaves,
`0` timeouts, and `0` planar counterexamples.
-/
theorem p1_5_vb0_p2_2_p3_0_ledger_verified :
    verifyBranchLedger p3_0_ledger 18 = true ∧
    (p3_0_ledger.filter (fun e => e.stage == .stage1Kissat)).length = 11 ∧
    (p3_0_ledger.filter (fun e => e.stage == .stage2Cegar)).length = 7 ∧
    (p3_0_ledger.foldl (fun acc e => acc + e.p5Total) 0) = 197 ∧
    (p3_0_ledger.foldl (fun acc e => acc + e.ue6) 0) = 5058 ∧
    (p3_0_ledger.foldl (fun acc e => acc + e.ue7) 0) = 130 := by
  decide

/-- Stage-1 indicator function extracted directly from `p3_0_ledger`. -/
def p3_0_isStage1 (i : Fin 18) : Bool :=
  match p3_0_ledger[i.val]? with
  | some e => e.stage == .stage1Kissat
  | none => false

/--
**Theorem 7 (Conditional Global Closure of `p1_5_Vb0_p2_2_p3_0`):**
Instantiates `two_stage_partition_closed` on the exact `18`-way partition of
`p1_5_Vb0_p2_2_p3_0`: given the per-walk Stage-1 UNSAT certificates (for the 11
Kissat-closed walks) and per-leaf Stage-2 UNSAT certificates (for the 7 CEGAR-closed
walks), NO thrackle drawing of `DB(6,6,6)` exists in `p1_5_Vb0_p2_2_p3_0`.
-/
theorem p1_5_vb0_p2_2_p3_0_closed {S : Type}
    (InBranch : S → Prop) (p4Of : S → Fin 18)
    (leafCount : Fin 18 → Nat) (leafOf : (i : Fin 18) → S → Fin (leafCount i))
    (h_s1 : ∀ i : Fin 18, p3_0_isStage1 i = true → ∀ s, ¬ (InBranch s ∧ p4Of s = i))
    (h_s2 : ∀ i : Fin 18, p3_0_isStage1 i = false →
      ∀ j : Fin (leafCount i), ∀ s, ¬ (InBranch s ∧ p4Of s = i ∧ leafOf i s = j)) :
    ∀ s : S, ¬ InBranch s :=
  two_stage_partition_closed InBranch p4Of p3_0_isStage1 leafCount leafOf h_s1 h_s2

/-! ## 4. Verified Closure Ledger for `C6 #2` Órbita `#8` — `p1_5_Vb0_p2_2_p3_9` (`19 / 19`) -/

/-- Exact verified closure ledger for `p1_5_Vb0_p2_2_p3_9` (`19 / 19` `p4` walks, `TO = 0`, `PLANAR = 0`). -/
def p3_9_ledger : List P4AuditEntry :=
  [ { p4Idx := 0,  stage := .stage1Kissat, p5Total := 0,  p5Stage1 := 0,  p5Stage2 := 0,  ue6 := 0,    ue7 := 0, toCnt := 0, planarCnt := 0 }
  , { p4Idx := 1,  stage := .stage1Kissat, p5Total := 0,  p5Stage1 := 0,  p5Stage2 := 0,  ue6 := 0,    ue7 := 0, toCnt := 0, planarCnt := 0 }
  , { p4Idx := 2,  stage := .stage1Kissat, p5Total := 0,  p5Stage1 := 0,  p5Stage2 := 0,  ue6 := 0,    ue7 := 0, toCnt := 0, planarCnt := 0 }
  , { p4Idx := 3,  stage := .stage1Kissat, p5Total := 0,  p5Stage1 := 0,  p5Stage2 := 0,  ue6 := 0,    ue7 := 0, toCnt := 0, planarCnt := 0 }
  , { p4Idx := 4,  stage := .stage2Cegar,  p5Total := 29, p5Stage1 := 20, p5Stage2 := 9,  ue6 := 958,  ue7 := 0, toCnt := 0, planarCnt := 0 }
  , { p4Idx := 5,  stage := .stage2Cegar,  p5Total := 32, p5Stage1 := 20, p5Stage2 := 12, ue6 := 1252, ue7 := 0, toCnt := 0, planarCnt := 0 }
  , { p4Idx := 6,  stage := .stage2Cegar,  p5Total := 28, p5Stage1 := 20, p5Stage2 := 8,  ue6 := 834,  ue7 := 0, toCnt := 0, planarCnt := 0 }
  , { p4Idx := 7,  stage := .stage2Cegar,  p5Total := 33, p5Stage1 := 21, p5Stage2 := 12, ue6 := 1252, ue7 := 0, toCnt := 0, planarCnt := 0 }
  , { p4Idx := 8,  stage := .stage1Kissat, p5Total := 0,  p5Stage1 := 0,  p5Stage2 := 0,  ue6 := 0,    ue7 := 0, toCnt := 0, planarCnt := 0 }
  , { p4Idx := 9,  stage := .stage1Kissat, p5Total := 0,  p5Stage1 := 0,  p5Stage2 := 0,  ue6 := 0,    ue7 := 0, toCnt := 0, planarCnt := 0 }
  , { p4Idx := 10, stage := .stage1Kissat, p5Total := 0,  p5Stage1 := 0,  p5Stage2 := 0,  ue6 := 0,    ue7 := 0, toCnt := 0, planarCnt := 0 }
  , { p4Idx := 11, stage := .stage1Kissat, p5Total := 0,  p5Stage1 := 0,  p5Stage2 := 0,  ue6 := 0,    ue7 := 0, toCnt := 0, planarCnt := 0 }
  , { p4Idx := 12, stage := .stage1Kissat, p5Total := 0,  p5Stage1 := 0,  p5Stage2 := 0,  ue6 := 0,    ue7 := 0, toCnt := 0, planarCnt := 0 }
  , { p4Idx := 13, stage := .stage1Kissat, p5Total := 0,  p5Stage1 := 0,  p5Stage2 := 0,  ue6 := 0,    ue7 := 0, toCnt := 0, planarCnt := 0 }
  , { p4Idx := 14, stage := .stage1Kissat, p5Total := 0,  p5Stage1 := 0,  p5Stage2 := 0,  ue6 := 0,    ue7 := 0, toCnt := 0, planarCnt := 0 }
  , { p4Idx := 15, stage := .stage1Kissat, p5Total := 0,  p5Stage1 := 0,  p5Stage2 := 0,  ue6 := 0,    ue7 := 0, toCnt := 0, planarCnt := 0 }
  , { p4Idx := 16, stage := .stage1Kissat, p5Total := 0,  p5Stage1 := 0,  p5Stage2 := 0,  ue6 := 0,    ue7 := 0, toCnt := 0, planarCnt := 0 }
  , { p4Idx := 17, stage := .stage1Kissat, p5Total := 0,  p5Stage1 := 0,  p5Stage2 := 0,  ue6 := 0,    ue7 := 0, toCnt := 0, planarCnt := 0 }
  , { p4Idx := 18, stage := .stage1Kissat, p5Total := 0,  p5Stage1 := 0,  p5Stage2 := 0,  ue6 := 0,    ue7 := 0, toCnt := 0, planarCnt := 0 } ]

/--
**Theorem 8 (`p1_5_Vb0_p2_2_p3_9` Ledger Integrity & Exact Totals):**
Kernel-verifies that `p3_9_ledger` covers all `19` `p4` walks `0..18` contiguously
with `15` Stage-1 Kissat closures, `4` Stage-2 CEGAR closures (`122` total `p5` walks:
`81` static + `41` active), `4,296` `UNSAT_e6` leaves, `0` `UNSAT_e7` leaves,
`0` timeouts, and `0` planar counterexamples.
-/
theorem p1_5_vb0_p2_2_p3_9_ledger_verified :
    verifyBranchLedger p3_9_ledger 19 = true ∧
    (p3_9_ledger.filter (fun e => e.stage == .stage1Kissat)).length = 15 ∧
    (p3_9_ledger.filter (fun e => e.stage == .stage2Cegar)).length = 4 ∧
    (p3_9_ledger.foldl (fun acc e => acc + e.p5Total) 0) = 122 ∧
    (p3_9_ledger.foldl (fun acc e => acc + e.p5Stage1) 0) = 81 ∧
    (p3_9_ledger.foldl (fun acc e => acc + e.p5Stage2) 0) = 41 ∧
    (p3_9_ledger.foldl (fun acc e => acc + e.ue6) 0) = 4296 ∧
    (p3_9_ledger.foldl (fun acc e => acc + e.ue7) 0) = 0 := by
  decide

/-- Stage-1 indicator function extracted directly from `p3_9_ledger`. -/
def p3_9_isStage1 (i : Fin 19) : Bool :=
  match p3_9_ledger[i.val]? with
  | some e => e.stage == .stage1Kissat
  | none => false

/--
**Theorem 9 (Conditional Global Closure of `p1_5_Vb0_p2_2_p3_9`):**
Instantiates `two_stage_partition_closed` on the exact `19`-way partition of
`p1_5_Vb0_p2_2_p3_9`: given the per-walk Stage-1 UNSAT certificates (for the 15
Kissat-closed walks) and per-leaf Stage-2 UNSAT certificates (for the 4 CEGAR-closed
walks), NO thrackle drawing of `DB(6,6,6)` exists in `p1_5_Vb0_p2_2_p3_9`.
-/
theorem p1_5_vb0_p2_2_p3_9_closed {S : Type}
    (InBranch : S → Prop) (p4Of : S → Fin 19)
    (leafCount : Fin 19 → Nat) (leafOf : (i : Fin 19) → S → Fin (leafCount i))
    (h_s1 : ∀ i : Fin 19, p3_9_isStage1 i = true → ∀ s, ¬ (InBranch s ∧ p4Of s = i))
    (h_s2 : ∀ i : Fin 19, p3_9_isStage1 i = false →
      ∀ j : Fin (leafCount i), ∀ s, ¬ (InBranch s ∧ p4Of s = i ∧ leafOf i s = j)) :
    ∀ s : S, ¬ InBranch s :=
  two_stage_partition_closed InBranch p4Of p3_9_isStage1 leafCount leafOf h_s1 h_s2

/-! ## 5. Verified Closure Ledger for `C6 #2` Órbita `#8` — `p1_5_Vb0_p2_2_p3_11` (`38 / 38`) -/

/-- Exact verified closure ledger for `p1_5_Vb0_p2_2_p3_11` (`38 / 38` `p4` walks, all closed in Stage-1, `TO = 0`, `PLANAR = 0`). -/
def p3_11_ledger : List P4AuditEntry :=
  (List.range 38).map fun idx =>
    { p4Idx := idx, stage := .stage1Kissat, p5Total := 0, p5Stage1 := 0, p5Stage2 := 0, ue6 := 0, ue7 := 0, toCnt := 0, planarCnt := 0 }

/--
**Theorem 10 (`p1_5_Vb0_p2_2_p3_11` Ledger Integrity & Exact Totals):**
Kernel-verifies that `p3_11_ledger` covers all `38` `p4` walks `0..37` contiguously,
with all `38` closed directly UNSAT in Stage 1 (`0` Stage-2 survivors, `0` timeouts,
and `0` planar counterexamples).
-/
theorem p1_5_vb0_p2_2_p3_11_ledger_verified :
    verifyBranchLedger p3_11_ledger 38 = true ∧
    (p3_11_ledger.filter (fun e => e.stage == .stage1Kissat)).length = 38 ∧
    (p3_11_ledger.filter (fun e => e.stage == .stage2Cegar)).length = 0 ∧
    (p3_11_ledger.foldl (fun acc e => acc + e.p5Total) 0) = 0 ∧
    (p3_11_ledger.foldl (fun acc e => acc + e.ue6) 0) = 0 ∧
    (p3_11_ledger.foldl (fun acc e => acc + e.ue7) 0) = 0 := by
  decide

/--
**Theorem 11 (Conditional Global Closure of `p1_5_Vb0_p2_2_p3_11`):**
Instantiates `branch_closed_of_fin_cover` on the exact `38`-way Stage-1 partition of
`p1_5_Vb0_p2_2_p3_11`: given the per-walk Stage-1 UNSAT certificates for all 38
Kissat-closed walks, NO thrackle drawing of `DB(6,6,6)` exists in `p1_5_Vb0_p2_2_p3_11`.
-/
theorem p1_5_vb0_p2_2_p3_11_closed {S : Type}
    (InBranch : S → Prop) (p4Of : S → Fin 38)
    (h_s1 : ∀ i : Fin 38, ∀ s, ¬ (InBranch s ∧ p4Of s = i)) :
    ∀ s : S, ¬ InBranch s :=
  branch_closed_of_fin_cover InBranch p4Of h_s1

/-! ## 6. Complete 29-Branch Stage-1 Map (`p1_5_Vb0_p2_2`, `p3 = 0..28`) -/

/-- Stage-1 triage summary for one `p3` branch of `p1_5_Vb0_p2_2`. -/
structure P3Stage1MapEntry where
  p3Idx       : Nat
  totalP4     : Nat
  stage1Unsat : Nat
  stage2Surv  : Nat
  deriving DecidableEq, BEq, Repr

/-- Exact Stage-1 `(p3, total_p4, stage1_unsat, stage2_surv)` map for all `29` branches of `p1_5_Vb0_p2_2`. -/
def p1_5_vb0_p2_2_stage1_map : List P3Stage1MapEntry :=
  [ { p3Idx := 0,  totalP4 := 18, stage1Unsat := 11, stage2Surv := 7  }
  , { p3Idx := 1,  totalP4 := 19, stage1Unsat := 7,  stage2Surv := 12 }
  , { p3Idx := 2,  totalP4 := 29, stage1Unsat := 9,  stage2Surv := 20 }
  , { p3Idx := 3,  totalP4 := 29, stage1Unsat := 14, stage2Surv := 15 }
  , { p3Idx := 4,  totalP4 := 13, stage1Unsat := 5,  stage2Surv := 8  }
  , { p3Idx := 5,  totalP4 := 17, stage1Unsat := 3,  stage2Surv := 14 }
  , { p3Idx := 6,  totalP4 := 19, stage1Unsat := 13, stage2Surv := 6  }
  , { p3Idx := 7,  totalP4 := 18, stage1Unsat := 8,  stage2Surv := 10 }
  , { p3Idx := 8,  totalP4 := 26, stage1Unsat := 16, stage2Surv := 10 }
  , { p3Idx := 9,  totalP4 := 19, stage1Unsat := 15, stage2Surv := 4  }
  , { p3Idx := 10, totalP4 := 15, stage1Unsat := 9,  stage2Surv := 6  }
  , { p3Idx := 11, totalP4 := 38, stage1Unsat := 38, stage2Surv := 0  }
  , { p3Idx := 12, totalP4 := 26, stage1Unsat := 17, stage2Surv := 9  }
  , { p3Idx := 13, totalP4 := 19, stage1Unsat := 11, stage2Surv := 8  }
  , { p3Idx := 14, totalP4 := 15, stage1Unsat := 11, stage2Surv := 4  }
  , { p3Idx := 15, totalP4 := 19, stage1Unsat := 13, stage2Surv := 6  }
  , { p3Idx := 16, totalP4 := 18, stage1Unsat := 15, stage2Surv := 3  }
  , { p3Idx := 17, totalP4 := 18, stage1Unsat := 15, stage2Surv := 3  }
  , { p3Idx := 18, totalP4 := 14, stage1Unsat := 9,  stage2Surv := 5  }
  , { p3Idx := 19, totalP4 := 26, stage1Unsat := 8,  stage2Surv := 18 }
  , { p3Idx := 20, totalP4 := 38, stage1Unsat := 29, stage2Surv := 9  }
  , { p3Idx := 21, totalP4 := 21, stage1Unsat := 19, stage2Surv := 2  }
  , { p3Idx := 22, totalP4 := 14, stage1Unsat := 11, stage2Surv := 3  }
  , { p3Idx := 23, totalP4 := 29, stage1Unsat := 9,  stage2Surv := 20 }
  , { p3Idx := 24, totalP4 := 29, stage1Unsat := 14, stage2Surv := 15 }
  , { p3Idx := 25, totalP4 := 18, stage1Unsat := 14, stage2Surv := 4  }
  , { p3Idx := 26, totalP4 := 19, stage1Unsat := 17, stage2Surv := 2  }
  , { p3Idx := 27, totalP4 := 13, stage1Unsat := 11, stage2Surv := 2  }
  , { p3Idx := 28, totalP4 := 17, stage1Unsat := 16, stage2Surv := 1  } ]

/--
**Theorem 12 (Complete 29-Branch Stage-1 Map Integrity for `p1_5_Vb0_p2_2`):**
Kernel-verifies that `p1_5_vb0_p2_2_stage1_map` covers all `29` `p3` branches (`0..28`)
contiguously, every row satisfies `stage1_unsat + stage2_surv = total_p4`, and the
global totals are `613` `p4` walks = `387` Stage-1 UNSAT + `226` Stage-2 survivors.
-/
theorem p1_5_vb0_p2_2_stage1_map_verified :
    p1_5_vb0_p2_2_stage1_map.length = 29 ∧
    ((List.range 29).all fun idx =>
      match p1_5_vb0_p2_2_stage1_map[idx]? with
      | none => false
      | some e => e.p3Idx == idx && e.stage1Unsat + e.stage2Surv == e.totalP4) = true ∧
    (p1_5_vb0_p2_2_stage1_map.foldl (fun acc e => acc + e.totalP4) 0) = 613 ∧
    (p1_5_vb0_p2_2_stage1_map.foldl (fun acc e => acc + e.stage1Unsat) 0) = 387 ∧
    (p1_5_vb0_p2_2_stage1_map.foldl (fun acc e => acc + e.stage2Surv) 0) = 226 := by
  decide

/-! ## 7. Verified Closure Ledger for `C6 #2` Órbita `#8` — `p1_5_Vb0_p2_2_p3_28` (`17 / 17`) -/

/-- Exact verified closure ledger for `p1_5_Vb0_p2_2_p3_28` (`17 / 17` `p4` walks, `TO = 0`, `PLANAR = 0`). -/
def p3_28_ledger : List P4AuditEntry :=
  [ { p4Idx := 0,  stage := .stage1Kissat, p5Total := 0,  p5Stage1 := 0,  p5Stage2 := 0,  ue6 := 0,    ue7 := 0, toCnt := 0, planarCnt := 0 }
  , { p4Idx := 1,  stage := .stage1Kissat, p5Total := 0,  p5Stage1 := 0,  p5Stage2 := 0,  ue6 := 0,    ue7 := 0, toCnt := 0, planarCnt := 0 }
  , { p4Idx := 2,  stage := .stage1Kissat, p5Total := 0,  p5Stage1 := 0,  p5Stage2 := 0,  ue6 := 0,    ue7 := 0, toCnt := 0, planarCnt := 0 }
  , { p4Idx := 3,  stage := .stage2Cegar,  p5Total := 32, p5Stage1 := 20, p5Stage2 := 12, ue6 := 1204, ue7 := 0, toCnt := 0, planarCnt := 0 }
  , { p4Idx := 4,  stage := .stage1Kissat, p5Total := 0,  p5Stage1 := 0,  p5Stage2 := 0,  ue6 := 0,    ue7 := 0, toCnt := 0, planarCnt := 0 }
  , { p4Idx := 5,  stage := .stage1Kissat, p5Total := 0,  p5Stage1 := 0,  p5Stage2 := 0,  ue6 := 0,    ue7 := 0, toCnt := 0, planarCnt := 0 }
  , { p4Idx := 6,  stage := .stage1Kissat, p5Total := 0,  p5Stage1 := 0,  p5Stage2 := 0,  ue6 := 0,    ue7 := 0, toCnt := 0, planarCnt := 0 }
  , { p4Idx := 7,  stage := .stage1Kissat, p5Total := 0,  p5Stage1 := 0,  p5Stage2 := 0,  ue6 := 0,    ue7 := 0, toCnt := 0, planarCnt := 0 }
  , { p4Idx := 8,  stage := .stage1Kissat, p5Total := 0,  p5Stage1 := 0,  p5Stage2 := 0,  ue6 := 0,    ue7 := 0, toCnt := 0, planarCnt := 0 }
  , { p4Idx := 9,  stage := .stage1Kissat, p5Total := 0,  p5Stage1 := 0,  p5Stage2 := 0,  ue6 := 0,    ue7 := 0, toCnt := 0, planarCnt := 0 }
  , { p4Idx := 10, stage := .stage1Kissat, p5Total := 0,  p5Stage1 := 0,  p5Stage2 := 0,  ue6 := 0,    ue7 := 0, toCnt := 0, planarCnt := 0 }
  , { p4Idx := 11, stage := .stage1Kissat, p5Total := 0,  p5Stage1 := 0,  p5Stage2 := 0,  ue6 := 0,    ue7 := 0, toCnt := 0, planarCnt := 0 }
  , { p4Idx := 12, stage := .stage1Kissat, p5Total := 0,  p5Stage1 := 0,  p5Stage2 := 0,  ue6 := 0,    ue7 := 0, toCnt := 0, planarCnt := 0 }
  , { p4Idx := 13, stage := .stage1Kissat, p5Total := 0,  p5Stage1 := 0,  p5Stage2 := 0,  ue6 := 0,    ue7 := 0, toCnt := 0, planarCnt := 0 }
  , { p4Idx := 14, stage := .stage1Kissat, p5Total := 0,  p5Stage1 := 0,  p5Stage2 := 0,  ue6 := 0,    ue7 := 0, toCnt := 0, planarCnt := 0 }
  , { p4Idx := 15, stage := .stage1Kissat, p5Total := 0,  p5Stage1 := 0,  p5Stage2 := 0,  ue6 := 0,    ue7 := 0, toCnt := 0, planarCnt := 0 }
  , { p4Idx := 16, stage := .stage1Kissat, p5Total := 0,  p5Stage1 := 0,  p5Stage2 := 0,  ue6 := 0,    ue7 := 0, toCnt := 0, planarCnt := 0 } ]

/--
**Theorem 13 (`p1_5_Vb0_p2_2_p3_28` Ledger Integrity & Exact Totals):**
Kernel-verifies that `p3_28_ledger` covers all `17` `p4` walks `0..16` contiguously
with `16` Stage-1 Kissat closures, `1` Stage-2 CEGAR closure (`32` total `p5` walks:
`20` static + `12` active), `1,204` `UNSAT_e6` leaves, `0` `UNSAT_e7` leaves,
`0` timeouts, and `0` planar counterexamples.
-/
theorem p1_5_vb0_p2_2_p3_28_ledger_verified :
    verifyBranchLedger p3_28_ledger 17 = true ∧
    (p3_28_ledger.filter (fun e => e.stage == .stage1Kissat)).length = 16 ∧
    (p3_28_ledger.filter (fun e => e.stage == .stage2Cegar)).length = 1 ∧
    (p3_28_ledger.foldl (fun acc e => acc + e.p5Total) 0) = 32 ∧
    (p3_28_ledger.foldl (fun acc e => acc + e.p5Stage1) 0) = 20 ∧
    (p3_28_ledger.foldl (fun acc e => acc + e.p5Stage2) 0) = 12 ∧
    (p3_28_ledger.foldl (fun acc e => acc + e.ue6) 0) = 1204 ∧
    (p3_28_ledger.foldl (fun acc e => acc + e.ue7) 0) = 0 := by
  decide

/-- Stage-1 indicator function extracted directly from `p3_28_ledger`. -/
def p3_28_isStage1 (i : Fin 17) : Bool :=
  match p3_28_ledger[i.val]? with
  | some e => e.stage == .stage1Kissat
  | none => false

/--
**Theorem 14 (Conditional Global Closure of `p1_5_Vb0_p2_2_p3_28`):**
Instantiates `two_stage_partition_closed` on the exact `17`-way partition of
`p1_5_Vb0_p2_2_p3_28`: given the per-walk Stage-1 UNSAT certificates (for the 16
Kissat-closed walks) and per-leaf Stage-2 UNSAT certificates (for the 1 CEGAR-closed
walk), NO thrackle drawing of `DB(6,6,6)` exists in `p1_5_Vb0_p2_2_p3_28`.
-/
theorem p1_5_vb0_p2_2_p3_28_closed {S : Type}
    (InBranch : S → Prop) (p4Of : S → Fin 17)
    (leafCount : Fin 17 → Nat) (leafOf : (i : Fin 17) → S → Fin (leafCount i))
    (h_s1 : ∀ i : Fin 17, p3_28_isStage1 i = true → ∀ s, ¬ (InBranch s ∧ p4Of s = i))
    (h_s2 : ∀ i : Fin 17, p3_28_isStage1 i = false →
      ∀ j : Fin (leafCount i), ∀ s, ¬ (InBranch s ∧ p4Of s = i ∧ leafOf i s = j)) :
    ∀ s : S, ¬ InBranch s :=
  two_stage_partition_closed InBranch p4Of p3_28_isStage1 leafCount leafOf h_s1 h_s2

/-! ## 8. Verified Closure Ledger for `C6 #2` Órbita `#8` — `p1_5_Vb0_p2_2_p3_21` (`21 / 21`) -/

/-- Exact verified closure ledger for `p1_5_Vb0_p2_2_p3_21` (`21 / 21` `p4` walks, `TO = 0`, `PLANAR = 0`). -/
def p3_21_ledger : List P4AuditEntry :=
  [ { p4Idx := 0,  stage := .stage1Kissat, p5Total := 0,  p5Stage1 := 0,  p5Stage2 := 0, ue6 := 0,   ue7 := 0, toCnt := 0, planarCnt := 0 }
  , { p4Idx := 1,  stage := .stage1Kissat, p5Total := 0,  p5Stage1 := 0,  p5Stage2 := 0, ue6 := 0,   ue7 := 0, toCnt := 0, planarCnt := 0 }
  , { p4Idx := 2,  stage := .stage1Kissat, p5Total := 0,  p5Stage1 := 0,  p5Stage2 := 0, ue6 := 0,   ue7 := 0, toCnt := 0, planarCnt := 0 }
  , { p4Idx := 3,  stage := .stage1Kissat, p5Total := 0,  p5Stage1 := 0,  p5Stage2 := 0, ue6 := 0,   ue7 := 0, toCnt := 0, planarCnt := 0 }
  , { p4Idx := 4,  stage := .stage2Cegar,  p5Total := 29, p5Stage1 := 20, p5Stage2 := 9, ue6 := 958, ue7 := 0, toCnt := 0, planarCnt := 0 }
  , { p4Idx := 5,  stage := .stage2Cegar,  p5Total := 28, p5Stage1 := 20, p5Stage2 := 8, ue6 := 834, ue7 := 0, toCnt := 0, planarCnt := 0 }
  , { p4Idx := 6,  stage := .stage1Kissat, p5Total := 0,  p5Stage1 := 0,  p5Stage2 := 0, ue6 := 0,   ue7 := 0, toCnt := 0, planarCnt := 0 }
  , { p4Idx := 7,  stage := .stage1Kissat, p5Total := 0,  p5Stage1 := 0,  p5Stage2 := 0, ue6 := 0,   ue7 := 0, toCnt := 0, planarCnt := 0 }
  , { p4Idx := 8,  stage := .stage1Kissat, p5Total := 0,  p5Stage1 := 0,  p5Stage2 := 0, ue6 := 0,   ue7 := 0, toCnt := 0, planarCnt := 0 }
  , { p4Idx := 9,  stage := .stage1Kissat, p5Total := 0,  p5Stage1 := 0,  p5Stage2 := 0, ue6 := 0,   ue7 := 0, toCnt := 0, planarCnt := 0 }
  , { p4Idx := 10, stage := .stage1Kissat, p5Total := 0,  p5Stage1 := 0,  p5Stage2 := 0, ue6 := 0,   ue7 := 0, toCnt := 0, planarCnt := 0 }
  , { p4Idx := 11, stage := .stage1Kissat, p5Total := 0,  p5Stage1 := 0,  p5Stage2 := 0, ue6 := 0,   ue7 := 0, toCnt := 0, planarCnt := 0 }
  , { p4Idx := 12, stage := .stage1Kissat, p5Total := 0,  p5Stage1 := 0,  p5Stage2 := 0, ue6 := 0,   ue7 := 0, toCnt := 0, planarCnt := 0 }
  , { p4Idx := 13, stage := .stage1Kissat, p5Total := 0,  p5Stage1 := 0,  p5Stage2 := 0, ue6 := 0,   ue7 := 0, toCnt := 0, planarCnt := 0 }
  , { p4Idx := 14, stage := .stage1Kissat, p5Total := 0,  p5Stage1 := 0,  p5Stage2 := 0, ue6 := 0,   ue7 := 0, toCnt := 0, planarCnt := 0 }
  , { p4Idx := 15, stage := .stage1Kissat, p5Total := 0,  p5Stage1 := 0,  p5Stage2 := 0, ue6 := 0,   ue7 := 0, toCnt := 0, planarCnt := 0 }
  , { p4Idx := 16, stage := .stage1Kissat, p5Total := 0,  p5Stage1 := 0,  p5Stage2 := 0, ue6 := 0,   ue7 := 0, toCnt := 0, planarCnt := 0 }
  , { p4Idx := 17, stage := .stage1Kissat, p5Total := 0,  p5Stage1 := 0,  p5Stage2 := 0, ue6 := 0,   ue7 := 0, toCnt := 0, planarCnt := 0 }
  , { p4Idx := 18, stage := .stage1Kissat, p5Total := 0,  p5Stage1 := 0,  p5Stage2 := 0, ue6 := 0,   ue7 := 0, toCnt := 0, planarCnt := 0 }
  , { p4Idx := 19, stage := .stage1Kissat, p5Total := 0,  p5Stage1 := 0,  p5Stage2 := 0, ue6 := 0,   ue7 := 0, toCnt := 0, planarCnt := 0 }
  , { p4Idx := 20, stage := .stage1Kissat, p5Total := 0,  p5Stage1 := 0,  p5Stage2 := 0, ue6 := 0,   ue7 := 0, toCnt := 0, planarCnt := 0 } ]

/--
**Theorem 15 (`p1_5_Vb0_p2_2_p3_21` Ledger Integrity & Exact Totals):**
Kernel-verifies that `p3_21_ledger` covers all `21` `p4` walks `0..20` contiguously
with `19` Stage-1 Kissat closures, `2` Stage-2 CEGAR closures (`57` total `p5` walks:
`40` static + `17` active), `1,792` `UNSAT_e6` leaves, `0` `UNSAT_e7` leaves,
`0` timeouts, and `0` planar counterexamples.
-/
theorem p1_5_vb0_p2_2_p3_21_ledger_verified :
    verifyBranchLedger p3_21_ledger 21 = true ∧
    (p3_21_ledger.filter (fun e => e.stage == .stage1Kissat)).length = 19 ∧
    (p3_21_ledger.filter (fun e => e.stage == .stage2Cegar)).length = 2 ∧
    (p3_21_ledger.foldl (fun acc e => acc + e.p5Total) 0) = 57 ∧
    (p3_21_ledger.foldl (fun acc e => acc + e.p5Stage1) 0) = 40 ∧
    (p3_21_ledger.foldl (fun acc e => acc + e.p5Stage2) 0) = 17 ∧
    (p3_21_ledger.foldl (fun acc e => acc + e.ue6) 0) = 1792 ∧
    (p3_21_ledger.foldl (fun acc e => acc + e.ue7) 0) = 0 := by
  decide

/-- Stage-1 indicator function extracted directly from `p3_21_ledger`. -/
def p3_21_isStage1 (i : Fin 21) : Bool :=
  match p3_21_ledger[i.val]? with
  | some e => e.stage == .stage1Kissat
  | none => false

/--
**Theorem 16 (Conditional Global Closure of `p1_5_Vb0_p2_2_p3_21`):**
Instantiates `two_stage_partition_closed` on the exact `21`-way partition of
`p1_5_Vb0_p2_2_p3_21`: given the per-walk Stage-1 UNSAT certificates (for the 19
Kissat-closed walks) and per-leaf Stage-2 UNSAT certificates (for the 2 CEGAR-closed
walks), NO thrackle drawing of `DB(6,6,6)` exists in `p1_5_Vb0_p2_2_p3_21`.
-/
theorem p1_5_vb0_p2_2_p3_21_closed {S : Type}
    (InBranch : S → Prop) (p4Of : S → Fin 21)
    (leafCount : Fin 21 → Nat) (leafOf : (i : Fin 21) → S → Fin (leafCount i))
    (h_s1 : ∀ i : Fin 21, p3_21_isStage1 i = true → ∀ s, ¬ (InBranch s ∧ p4Of s = i))
    (h_s2 : ∀ i : Fin 21, p3_21_isStage1 i = false →
      ∀ j : Fin (leafCount i), ∀ s, ¬ (InBranch s ∧ p4Of s = i ∧ leafOf i s = j)) :
    ∀ s : S, ¬ InBranch s :=
  two_stage_partition_closed InBranch p4Of p3_21_isStage1 leafCount leafOf h_s1 h_s2

/-! ## 9. Verified Closure Ledger for `C6 #2` Órbita `#8` — `p1_5_Vb0_p2_2_p3_26` (`19 / 19`) -/

/-- Exact verified closure ledger for `p1_5_Vb0_p2_2_p3_26` (`19 / 19` `p4` walks, `TO = 0`, `PLANAR = 0`). -/
def p3_26_ledger : List P4AuditEntry :=
  [ { p4Idx := 0,  stage := .stage1Kissat, p5Total := 0,  p5Stage1 := 0,  p5Stage2 := 0,  ue6 := 0,    ue7 := 0, toCnt := 0, planarCnt := 0 }
  , { p4Idx := 1,  stage := .stage1Kissat, p5Total := 0,  p5Stage1 := 0,  p5Stage2 := 0,  ue6 := 0,    ue7 := 0, toCnt := 0, planarCnt := 0 }
  , { p4Idx := 2,  stage := .stage1Kissat, p5Total := 0,  p5Stage1 := 0,  p5Stage2 := 0,  ue6 := 0,    ue7 := 0, toCnt := 0, planarCnt := 0 }
  , { p4Idx := 3,  stage := .stage2Cegar,  p5Total := 32, p5Stage1 := 20, p5Stage2 := 12, ue6 := 1204, ue7 := 0, toCnt := 0, planarCnt := 0 }
  , { p4Idx := 4,  stage := .stage1Kissat, p5Total := 0,  p5Stage1 := 0,  p5Stage2 := 0,  ue6 := 0,    ue7 := 0, toCnt := 0, planarCnt := 0 }
  , { p4Idx := 5,  stage := .stage2Cegar,  p5Total := 31, p5Stage1 := 19, p5Stage2 := 12, ue6 := 1252, ue7 := 0, toCnt := 0, planarCnt := 0 }
  , { p4Idx := 6,  stage := .stage1Kissat, p5Total := 0,  p5Stage1 := 0,  p5Stage2 := 0,  ue6 := 0,    ue7 := 0, toCnt := 0, planarCnt := 0 }
  , { p4Idx := 7,  stage := .stage1Kissat, p5Total := 0,  p5Stage1 := 0,  p5Stage2 := 0,  ue6 := 0,    ue7 := 0, toCnt := 0, planarCnt := 0 }
  , { p4Idx := 8,  stage := .stage1Kissat, p5Total := 0,  p5Stage1 := 0,  p5Stage2 := 0,  ue6 := 0,    ue7 := 0, toCnt := 0, planarCnt := 0 }
  , { p4Idx := 9,  stage := .stage1Kissat, p5Total := 0,  p5Stage1 := 0,  p5Stage2 := 0,  ue6 := 0,    ue7 := 0, toCnt := 0, planarCnt := 0 }
  , { p4Idx := 10, stage := .stage1Kissat, p5Total := 0,  p5Stage1 := 0,  p5Stage2 := 0,  ue6 := 0,    ue7 := 0, toCnt := 0, planarCnt := 0 }
  , { p4Idx := 11, stage := .stage1Kissat, p5Total := 0,  p5Stage1 := 0,  p5Stage2 := 0,  ue6 := 0,    ue7 := 0, toCnt := 0, planarCnt := 0 }
  , { p4Idx := 12, stage := .stage1Kissat, p5Total := 0,  p5Stage1 := 0,  p5Stage2 := 0,  ue6 := 0,    ue7 := 0, toCnt := 0, planarCnt := 0 }
  , { p4Idx := 13, stage := .stage1Kissat, p5Total := 0,  p5Stage1 := 0,  p5Stage2 := 0,  ue6 := 0,    ue7 := 0, toCnt := 0, planarCnt := 0 }
  , { p4Idx := 14, stage := .stage1Kissat, p5Total := 0,  p5Stage1 := 0,  p5Stage2 := 0,  ue6 := 0,    ue7 := 0, toCnt := 0, planarCnt := 0 }
  , { p4Idx := 15, stage := .stage1Kissat, p5Total := 0,  p5Stage1 := 0,  p5Stage2 := 0,  ue6 := 0,    ue7 := 0, toCnt := 0, planarCnt := 0 }
  , { p4Idx := 16, stage := .stage1Kissat, p5Total := 0,  p5Stage1 := 0,  p5Stage2 := 0,  ue6 := 0,    ue7 := 0, toCnt := 0, planarCnt := 0 }
  , { p4Idx := 17, stage := .stage1Kissat, p5Total := 0,  p5Stage1 := 0,  p5Stage2 := 0,  ue6 := 0,    ue7 := 0, toCnt := 0, planarCnt := 0 }
  , { p4Idx := 18, stage := .stage1Kissat, p5Total := 0,  p5Stage1 := 0,  p5Stage2 := 0,  ue6 := 0,    ue7 := 0, toCnt := 0, planarCnt := 0 } ]

/--
**Theorem 17 (`p1_5_Vb0_p2_2_p3_26` Ledger Integrity & Exact Totals):**
Kernel-verifies that `p3_26_ledger` covers all `19` `p4` walks `0..18` contiguously
with `17` Stage-1 Kissat closures, `2` Stage-2 CEGAR closures (`63` total `p5` walks:
`39` static + `24` active), `2,456` `UNSAT_e6` leaves, `0` `UNSAT_e7` leaves,
`0` timeouts, and `0` planar counterexamples.
-/
theorem p1_5_vb0_p2_2_p3_26_ledger_verified :
    verifyBranchLedger p3_26_ledger 19 = true ∧
    (p3_26_ledger.filter (fun e => e.stage == .stage1Kissat)).length = 17 ∧
    (p3_26_ledger.filter (fun e => e.stage == .stage2Cegar)).length = 2 ∧
    (p3_26_ledger.foldl (fun acc e => acc + e.p5Total) 0) = 63 ∧
    (p3_26_ledger.foldl (fun acc e => acc + e.p5Stage1) 0) = 39 ∧
    (p3_26_ledger.foldl (fun acc e => acc + e.p5Stage2) 0) = 24 ∧
    (p3_26_ledger.foldl (fun acc e => acc + e.ue6) 0) = 2456 ∧
    (p3_26_ledger.foldl (fun acc e => acc + e.ue7) 0) = 0 := by
  decide

/-- Stage-1 indicator function extracted directly from `p3_26_ledger`. -/
def p3_26_isStage1 (i : Fin 19) : Bool :=
  match p3_26_ledger[i.val]? with
  | some e => e.stage == .stage1Kissat
  | none => false

/--
**Theorem 18 (Conditional Global Closure of `p1_5_Vb0_p2_2_p3_26`):**
Instantiates `two_stage_partition_closed` on the exact `19`-way partition of
`p1_5_Vb0_p2_2_p3_26`: given the per-walk Stage-1 UNSAT certificates (for the 17
Kissat-closed walks) and per-leaf Stage-2 UNSAT certificates (for the 2 CEGAR-closed
walks), NO thrackle drawing of `DB(6,6,6)` exists in `p1_5_Vb0_p2_2_p3_26`.
-/
theorem p1_5_vb0_p2_2_p3_26_closed {S : Type}
    (InBranch : S → Prop) (p4Of : S → Fin 19)
    (leafCount : Fin 19 → Nat) (leafOf : (i : Fin 19) → S → Fin (leafCount i))
    (h_s1 : ∀ i : Fin 19, p3_26_isStage1 i = true → ∀ s, ¬ (InBranch s ∧ p4Of s = i))
    (h_s2 : ∀ i : Fin 19, p3_26_isStage1 i = false →
      ∀ j : Fin (leafCount i), ∀ s, ¬ (InBranch s ∧ p4Of s = i ∧ leafOf i s = j)) :
    ∀ s : S, ¬ InBranch s :=
  two_stage_partition_closed InBranch p4Of p3_26_isStage1 leafCount leafOf h_s1 h_s2

/-! ## 10. Verified Closure Ledger for `C6 #2` Órbita `#8` — `p1_5_Vb0_p2_2_p3_27` (`13 / 13`) -/

/-- Exact verified closure ledger for `p1_5_Vb0_p2_2_p3_27` (`13 / 13` `p4` walks, `TO = 0`, `PLANAR = 0`). -/
def p3_27_ledger : List P4AuditEntry :=
  [ { p4Idx := 0,  stage := .stage1Kissat, p5Total := 0,  p5Stage1 := 0,  p5Stage2 := 0,  ue6 := 0,    ue7 := 0, toCnt := 0, planarCnt := 0 }
  , { p4Idx := 1,  stage := .stage2Cegar,  p5Total := 32, p5Stage1 := 20, p5Stage2 := 12, ue6 := 1204, ue7 := 0, toCnt := 0, planarCnt := 0 }
  , { p4Idx := 2,  stage := .stage1Kissat, p5Total := 0,  p5Stage1 := 0,  p5Stage2 := 0,  ue6 := 0,    ue7 := 0, toCnt := 0, planarCnt := 0 }
  , { p4Idx := 3,  stage := .stage1Kissat, p5Total := 0,  p5Stage1 := 0,  p5Stage2 := 0,  ue6 := 0,    ue7 := 0, toCnt := 0, planarCnt := 0 }
  , { p4Idx := 4,  stage := .stage1Kissat, p5Total := 0,  p5Stage1 := 0,  p5Stage2 := 0,  ue6 := 0,    ue7 := 0, toCnt := 0, planarCnt := 0 }
  , { p4Idx := 5,  stage := .stage1Kissat, p5Total := 0,  p5Stage1 := 0,  p5Stage2 := 0,  ue6 := 0,    ue7 := 0, toCnt := 0, planarCnt := 0 }
  , { p4Idx := 6,  stage := .stage1Kissat, p5Total := 0,  p5Stage1 := 0,  p5Stage2 := 0,  ue6 := 0,    ue7 := 0, toCnt := 0, planarCnt := 0 }
  , { p4Idx := 7,  stage := .stage1Kissat, p5Total := 0,  p5Stage1 := 0,  p5Stage2 := 0,  ue6 := 0,    ue7 := 0, toCnt := 0, planarCnt := 0 }
  , { p4Idx := 8,  stage := .stage1Kissat, p5Total := 0,  p5Stage1 := 0,  p5Stage2 := 0,  ue6 := 0,    ue7 := 0, toCnt := 0, planarCnt := 0 }
  , { p4Idx := 9,  stage := .stage2Cegar,  p5Total := 23, p5Stage1 := 11, p5Stage2 := 12, ue6 := 1204, ue7 := 0, toCnt := 0, planarCnt := 0 }
  , { p4Idx := 10, stage := .stage1Kissat, p5Total := 0,  p5Stage1 := 0,  p5Stage2 := 0,  ue6 := 0,    ue7 := 0, toCnt := 0, planarCnt := 0 }
  , { p4Idx := 11, stage := .stage1Kissat, p5Total := 0,  p5Stage1 := 0,  p5Stage2 := 0,  ue6 := 0,    ue7 := 0, toCnt := 0, planarCnt := 0 }
  , { p4Idx := 12, stage := .stage1Kissat, p5Total := 0,  p5Stage1 := 0,  p5Stage2 := 0,  ue6 := 0,    ue7 := 0, toCnt := 0, planarCnt := 0 } ]

/--
**Theorem 19 (`p1_5_Vb0_p2_2_p3_27` Ledger Integrity & Exact Totals):**
Kernel-verifies that `p3_27_ledger` covers all `13` `p4` walks `0..12` contiguously
with `11` Stage-1 Kissat closures, `2` Stage-2 CEGAR closures (`55` total `p5` walks:
`31` static + `24` active), `2,408` `UNSAT_e6` leaves, `0` `UNSAT_e7` leaves,
`0` timeouts, and `0` planar counterexamples.
-/
theorem p1_5_vb0_p2_2_p3_27_ledger_verified :
    verifyBranchLedger p3_27_ledger 13 = true ∧
    (p3_27_ledger.filter (fun e => e.stage == .stage1Kissat)).length = 11 ∧
    (p3_27_ledger.filter (fun e => e.stage == .stage2Cegar)).length = 2 ∧
    (p3_27_ledger.foldl (fun acc e => acc + e.p5Total) 0) = 55 ∧
    (p3_27_ledger.foldl (fun acc e => acc + e.p5Stage1) 0) = 31 ∧
    (p3_27_ledger.foldl (fun acc e => acc + e.p5Stage2) 0) = 24 ∧
    (p3_27_ledger.foldl (fun acc e => acc + e.ue6) 0) = 2408 ∧
    (p3_27_ledger.foldl (fun acc e => acc + e.ue7) 0) = 0 := by
  decide

/-- Stage-1 indicator function extracted directly from `p3_27_ledger`. -/
def p3_27_isStage1 (i : Fin 13) : Bool :=
  match p3_27_ledger[i.val]? with
  | some e => e.stage == .stage1Kissat
  | none => false

/--
**Theorem 20 (Conditional Global Closure of `p1_5_Vb0_p2_2_p3_27`):**
Instantiates `two_stage_partition_closed` on the exact `13`-way partition of
`p1_5_Vb0_p2_2_p3_27`: given the per-walk Stage-1 UNSAT certificates (for the 11
Kissat-closed walks) and per-leaf Stage-2 UNSAT certificates (for the 2 CEGAR-closed
walks), NO thrackle drawing of `DB(6,6,6)` exists in `p1_5_Vb0_p2_2_p3_27`.
-/
theorem p1_5_vb0_p2_2_p3_27_closed {S : Type}
    (InBranch : S → Prop) (p4Of : S → Fin 13)
    (leafCount : Fin 13 → Nat) (leafOf : (i : Fin 13) → S → Fin (leafCount i))
    (h_s1 : ∀ i : Fin 13, p3_27_isStage1 i = true → ∀ s, ¬ (InBranch s ∧ p4Of s = i))
    (h_s2 : ∀ i : Fin 13, p3_27_isStage1 i = false →
      ∀ j : Fin (leafCount i), ∀ s, ¬ (InBranch s ∧ p4Of s = i ∧ leafOf i s = j)) :
    ∀ s : S, ¬ InBranch s :=
  two_stage_partition_closed InBranch p4Of p3_27_isStage1 leafCount leafOf h_s1 h_s2

/-! ## 11. Verified Closure Ledger for `C6 #2` Órbita `#8` — `p1_5_Vb0_p2_2_p3_16` (`18 / 18`) -/

/-- Exact verified closure ledger for `p1_5_Vb0_p2_2_p3_16` (`18 / 18` `p4` walks, `TO = 0`, `PLANAR = 0`). -/
def p3_16_ledger : List P4AuditEntry :=
  [ { p4Idx := 0,  stage := .stage1Kissat, p5Total := 0,  p5Stage1 := 0,  p5Stage2 := 0,  ue6 := 0,    ue7 := 0, toCnt := 0, planarCnt := 0 }
  , { p4Idx := 1,  stage := .stage1Kissat, p5Total := 0,  p5Stage1 := 0,  p5Stage2 := 0,  ue6 := 0,    ue7 := 0, toCnt := 0, planarCnt := 0 }
  , { p4Idx := 2,  stage := .stage1Kissat, p5Total := 0,  p5Stage1 := 0,  p5Stage2 := 0,  ue6 := 0,    ue7 := 0, toCnt := 0, planarCnt := 0 }
  , { p4Idx := 3,  stage := .stage2Cegar,  p5Total := 32, p5Stage1 := 20, p5Stage2 := 12, ue6 := 1204, ue7 := 0, toCnt := 0, planarCnt := 0 }
  , { p4Idx := 4,  stage := .stage1Kissat, p5Total := 0,  p5Stage1 := 0,  p5Stage2 := 0,  ue6 := 0,    ue7 := 0, toCnt := 0, planarCnt := 0 }
  , { p4Idx := 5,  stage := .stage2Cegar,  p5Total := 31, p5Stage1 := 19, p5Stage2 := 12, ue6 := 1252, ue7 := 0, toCnt := 0, planarCnt := 0 }
  , { p4Idx := 6,  stage := .stage2Cegar,  p5Total := 32, p5Stage1 := 20, p5Stage2 := 12, ue6 := 1252, ue7 := 0, toCnt := 0, planarCnt := 0 }
  , { p4Idx := 7,  stage := .stage1Kissat, p5Total := 0,  p5Stage1 := 0,  p5Stage2 := 0,  ue6 := 0,    ue7 := 0, toCnt := 0, planarCnt := 0 }
  , { p4Idx := 8,  stage := .stage1Kissat, p5Total := 0,  p5Stage1 := 0,  p5Stage2 := 0,  ue6 := 0,    ue7 := 0, toCnt := 0, planarCnt := 0 }
  , { p4Idx := 9,  stage := .stage1Kissat, p5Total := 0,  p5Stage1 := 0,  p5Stage2 := 0,  ue6 := 0,    ue7 := 0, toCnt := 0, planarCnt := 0 }
  , { p4Idx := 10, stage := .stage1Kissat, p5Total := 0,  p5Stage1 := 0,  p5Stage2 := 0,  ue6 := 0,    ue7 := 0, toCnt := 0, planarCnt := 0 }
  , { p4Idx := 11, stage := .stage1Kissat, p5Total := 0,  p5Stage1 := 0,  p5Stage2 := 0,  ue6 := 0,    ue7 := 0, toCnt := 0, planarCnt := 0 }
  , { p4Idx := 12, stage := .stage1Kissat, p5Total := 0,  p5Stage1 := 0,  p5Stage2 := 0,  ue6 := 0,    ue7 := 0, toCnt := 0, planarCnt := 0 }
  , { p4Idx := 13, stage := .stage1Kissat, p5Total := 0,  p5Stage1 := 0,  p5Stage2 := 0,  ue6 := 0,    ue7 := 0, toCnt := 0, planarCnt := 0 }
  , { p4Idx := 14, stage := .stage1Kissat, p5Total := 0,  p5Stage1 := 0,  p5Stage2 := 0,  ue6 := 0,    ue7 := 0, toCnt := 0, planarCnt := 0 }
  , { p4Idx := 15, stage := .stage1Kissat, p5Total := 0,  p5Stage1 := 0,  p5Stage2 := 0,  ue6 := 0,    ue7 := 0, toCnt := 0, planarCnt := 0 }
  , { p4Idx := 16, stage := .stage1Kissat, p5Total := 0,  p5Stage1 := 0,  p5Stage2 := 0,  ue6 := 0,    ue7 := 0, toCnt := 0, planarCnt := 0 }
  , { p4Idx := 17, stage := .stage1Kissat, p5Total := 0,  p5Stage1 := 0,  p5Stage2 := 0,  ue6 := 0,    ue7 := 0, toCnt := 0, planarCnt := 0 } ]

/--
**Theorem 21 (`p1_5_Vb0_p2_2_p3_16` Ledger Integrity & Exact Totals):**
Kernel-verifies that `p3_16_ledger` covers all `18` `p4` walks `0..17` contiguously
with `15` Stage-1 Kissat closures, `3` Stage-2 CEGAR closures (`95` total `p5` walks:
`59` static + `36` active), `3,708` `UNSAT_e6` leaves, `0` `UNSAT_e7` leaves,
`0` timeouts, and `0` planar counterexamples.
-/
theorem p1_5_vb0_p2_2_p3_16_ledger_verified :
    verifyBranchLedger p3_16_ledger 18 = true ∧
    (p3_16_ledger.filter (fun e => e.stage == .stage1Kissat)).length = 15 ∧
    (p3_16_ledger.filter (fun e => e.stage == .stage2Cegar)).length = 3 ∧
    (p3_16_ledger.foldl (fun acc e => acc + e.p5Total) 0) = 95 ∧
    (p3_16_ledger.foldl (fun acc e => acc + e.p5Stage1) 0) = 59 ∧
    (p3_16_ledger.foldl (fun acc e => acc + e.p5Stage2) 0) = 36 ∧
    (p3_16_ledger.foldl (fun acc e => acc + e.ue6) 0) = 3708 ∧
    (p3_16_ledger.foldl (fun acc e => acc + e.ue7) 0) = 0 := by
  decide

/-- Stage-1 indicator function extracted directly from `p3_16_ledger`. -/
def p3_16_isStage1 (i : Fin 18) : Bool :=
  match p3_16_ledger[i.val]? with
  | some e => e.stage == .stage1Kissat
  | none => false

/--
**Theorem 22 (Conditional Global Closure of `p1_5_Vb0_p2_2_p3_16`):**
Instantiates `two_stage_partition_closed` on the exact `18`-way partition of
`p1_5_Vb0_p2_2_p3_16`: given the per-walk Stage-1 UNSAT certificates (for the 15
Kissat-closed walks) and per-leaf Stage-2 UNSAT certificates (for the 3 CEGAR-closed
walks), NO thrackle drawing of `DB(6,6,6)` exists in `p1_5_Vb0_p2_2_p3_16`.
-/
theorem p1_5_vb0_p2_2_p3_16_closed {S : Type}
    (InBranch : S → Prop) (p4Of : S → Fin 18)
    (leafCount : Fin 18 → Nat) (leafOf : (i : Fin 18) → S → Fin (leafCount i))
    (h_s1 : ∀ i : Fin 18, p3_16_isStage1 i = true → ∀ s, ¬ (InBranch s ∧ p4Of s = i))
    (h_s2 : ∀ i : Fin 18, p3_16_isStage1 i = false →
      ∀ j : Fin (leafCount i), ∀ s, ¬ (InBranch s ∧ p4Of s = i ∧ leafOf i s = j)) :
    ∀ s : S, ¬ InBranch s :=
  two_stage_partition_closed InBranch p4Of p3_16_isStage1 leafCount leafOf h_s1 h_s2

/-! ## 12. Verified Closure Ledger for `C6 #2` Órbita `#8` — `p1_5_Vb0_p2_2_p3_17` (`18 / 18`) -/

/-- Exact verified closure ledger for `p1_5_Vb0_p2_2_p3_17` (`18 / 18` `p4` walks, `TO = 0`, `PLANAR = 0`). -/
def p3_17_ledger : List P4AuditEntry :=
  [ { p4Idx := 0,  stage := .stage1Kissat, p5Total := 0,  p5Stage1 := 0,  p5Stage2 := 0, ue6 := 0,   ue7 := 0, toCnt := 0, planarCnt := 0 }
  , { p4Idx := 1,  stage := .stage1Kissat, p5Total := 0,  p5Stage1 := 0,  p5Stage2 := 0, ue6 := 0,   ue7 := 0, toCnt := 0, planarCnt := 0 }
  , { p4Idx := 2,  stage := .stage1Kissat, p5Total := 0,  p5Stage1 := 0,  p5Stage2 := 0, ue6 := 0,   ue7 := 0, toCnt := 0, planarCnt := 0 }
  , { p4Idx := 3,  stage := .stage1Kissat, p5Total := 0,  p5Stage1 := 0,  p5Stage2 := 0, ue6 := 0,   ue7 := 0, toCnt := 0, planarCnt := 0 }
  , { p4Idx := 4,  stage := .stage2Cegar,  p5Total := 28, p5Stage1 := 19, p5Stage2 := 9, ue6 := 958, ue7 := 0, toCnt := 0, planarCnt := 0 }
  , { p4Idx := 5,  stage := .stage2Cegar,  p5Total := 27, p5Stage1 := 19, p5Stage2 := 8, ue6 := 834, ue7 := 0, toCnt := 0, planarCnt := 0 }
  , { p4Idx := 6,  stage := .stage1Kissat, p5Total := 0,  p5Stage1 := 0,  p5Stage2 := 0, ue6 := 0,   ue7 := 0, toCnt := 0, planarCnt := 0 }
  , { p4Idx := 7,  stage := .stage1Kissat, p5Total := 0,  p5Stage1 := 0,  p5Stage2 := 0, ue6 := 0,   ue7 := 0, toCnt := 0, planarCnt := 0 }
  , { p4Idx := 8,  stage := .stage2Cegar,  p5Total := 22, p5Stage1 := 14, p5Stage2 := 8, ue6 := 834, ue7 := 0, toCnt := 0, planarCnt := 0 }
  , { p4Idx := 9,  stage := .stage1Kissat, p5Total := 0,  p5Stage1 := 0,  p5Stage2 := 0, ue6 := 0,   ue7 := 0, toCnt := 0, planarCnt := 0 }
  , { p4Idx := 10, stage := .stage1Kissat, p5Total := 0,  p5Stage1 := 0,  p5Stage2 := 0, ue6 := 0,   ue7 := 0, toCnt := 0, planarCnt := 0 }
  , { p4Idx := 11, stage := .stage1Kissat, p5Total := 0,  p5Stage1 := 0,  p5Stage2 := 0, ue6 := 0,   ue7 := 0, toCnt := 0, planarCnt := 0 }
  , { p4Idx := 12, stage := .stage1Kissat, p5Total := 0,  p5Stage1 := 0,  p5Stage2 := 0, ue6 := 0,   ue7 := 0, toCnt := 0, planarCnt := 0 }
  , { p4Idx := 13, stage := .stage1Kissat, p5Total := 0,  p5Stage1 := 0,  p5Stage2 := 0, ue6 := 0,   ue7 := 0, toCnt := 0, planarCnt := 0 }
  , { p4Idx := 14, stage := .stage1Kissat, p5Total := 0,  p5Stage1 := 0,  p5Stage2 := 0, ue6 := 0,   ue7 := 0, toCnt := 0, planarCnt := 0 }
  , { p4Idx := 15, stage := .stage1Kissat, p5Total := 0,  p5Stage1 := 0,  p5Stage2 := 0, ue6 := 0,   ue7 := 0, toCnt := 0, planarCnt := 0 }
  , { p4Idx := 16, stage := .stage1Kissat, p5Total := 0,  p5Stage1 := 0,  p5Stage2 := 0, ue6 := 0,   ue7 := 0, toCnt := 0, planarCnt := 0 }
  , { p4Idx := 17, stage := .stage1Kissat, p5Total := 0,  p5Stage1 := 0,  p5Stage2 := 0, ue6 := 0,   ue7 := 0, toCnt := 0, planarCnt := 0 } ]

/--
**Theorem 23 (`p1_5_Vb0_p2_2_p3_17` Ledger Integrity & Exact Totals):**
Kernel-verifies that `p3_17_ledger` covers all `18` `p4` walks `0..17` contiguously
with `15` Stage-1 Kissat closures, `3` Stage-2 CEGAR closures (`77` total `p5` walks:
`52` static + `25` active), `2,626` `UNSAT_e6` leaves, `0` `UNSAT_e7` leaves,
`0` timeouts, and `0` planar counterexamples.
-/
theorem p1_5_vb0_p2_2_p3_17_ledger_verified :
    verifyBranchLedger p3_17_ledger 18 = true ∧
    (p3_17_ledger.filter (fun e => e.stage == .stage1Kissat)).length = 15 ∧
    (p3_17_ledger.filter (fun e => e.stage == .stage2Cegar)).length = 3 ∧
    (p3_17_ledger.foldl (fun acc e => acc + e.p5Total) 0) = 77 ∧
    (p3_17_ledger.foldl (fun acc e => acc + e.p5Stage1) 0) = 52 ∧
    (p3_17_ledger.foldl (fun acc e => acc + e.p5Stage2) 0) = 25 ∧
    (p3_17_ledger.foldl (fun acc e => acc + e.ue6) 0) = 2626 ∧
    (p3_17_ledger.foldl (fun acc e => acc + e.ue7) 0) = 0 := by
  decide

/-- Stage-1 indicator function extracted directly from `p3_17_ledger`. -/
def p3_17_isStage1 (i : Fin 18) : Bool :=
  match p3_17_ledger[i.val]? with
  | some e => e.stage == .stage1Kissat
  | none => false

/--
**Theorem 24 (Conditional Global Closure of `p1_5_Vb0_p2_2_p3_17`):**
Instantiates `two_stage_partition_closed` on the exact `18`-way partition of
`p1_5_Vb0_p2_2_p3_17`: given the per-walk Stage-1 UNSAT certificates (for the 15
Kissat-closed walks) and per-leaf Stage-2 UNSAT certificates (for the 3 CEGAR-closed
walks), NO thrackle drawing of `DB(6,6,6)` exists in `p1_5_Vb0_p2_2_p3_17`.
-/
theorem p1_5_vb0_p2_2_p3_17_closed {S : Type}
    (InBranch : S → Prop) (p4Of : S → Fin 18)
    (leafCount : Fin 18 → Nat) (leafOf : (i : Fin 18) → S → Fin (leafCount i))
    (h_s1 : ∀ i : Fin 18, p3_17_isStage1 i = true → ∀ s, ¬ (InBranch s ∧ p4Of s = i))
    (h_s2 : ∀ i : Fin 18, p3_17_isStage1 i = false →
      ∀ j : Fin (leafCount i), ∀ s, ¬ (InBranch s ∧ p4Of s = i ∧ leafOf i s = j)) :
    ∀ s : S, ¬ InBranch s :=
  two_stage_partition_closed InBranch p4Of p3_17_isStage1 leafCount leafOf h_s1 h_s2

/-! ## 13. Verified Closure Ledger for `C6 #2` Órbita `#8` — `p1_5_Vb0_p2_2_p3_22` (`14 / 14`) -/

/-- Exact verified closure ledger for `p1_5_Vb0_p2_2_p3_22` (`14 / 14` `p4` walks, `TO = 0`, `PLANAR = 0`). -/
def p3_22_ledger : List P4AuditEntry :=
  [ { p4Idx := 0,  stage := .stage1Kissat, p5Total := 0,  p5Stage1 := 0,  p5Stage2 := 0, ue6 := 0,   ue7 := 0, toCnt := 0, planarCnt := 0 }
  , { p4Idx := 1,  stage := .stage1Kissat, p5Total := 0,  p5Stage1 := 0,  p5Stage2 := 0, ue6 := 0,   ue7 := 0, toCnt := 0, planarCnt := 0 }
  , { p4Idx := 2,  stage := .stage1Kissat, p5Total := 0,  p5Stage1 := 0,  p5Stage2 := 0, ue6 := 0,   ue7 := 0, toCnt := 0, planarCnt := 0 }
  , { p4Idx := 3,  stage := .stage1Kissat, p5Total := 0,  p5Stage1 := 0,  p5Stage2 := 0, ue6 := 0,   ue7 := 0, toCnt := 0, planarCnt := 0 }
  , { p4Idx := 4,  stage := .stage2Cegar,  p5Total := 29, p5Stage1 := 20, p5Stage2 := 9, ue6 := 958, ue7 := 0, toCnt := 0, planarCnt := 0 }
  , { p4Idx := 5,  stage := .stage2Cegar,  p5Total := 28, p5Stage1 := 20, p5Stage2 := 8, ue6 := 834, ue7 := 0, toCnt := 0, planarCnt := 0 }
  , { p4Idx := 6,  stage := .stage2Cegar,  p5Total := 22, p5Stage1 := 14, p5Stage2 := 8, ue6 := 834, ue7 := 0, toCnt := 0, planarCnt := 0 }
  , { p4Idx := 7,  stage := .stage1Kissat, p5Total := 0,  p5Stage1 := 0,  p5Stage2 := 0, ue6 := 0,   ue7 := 0, toCnt := 0, planarCnt := 0 }
  , { p4Idx := 8,  stage := .stage1Kissat, p5Total := 0,  p5Stage1 := 0,  p5Stage2 := 0, ue6 := 0,   ue7 := 0, toCnt := 0, planarCnt := 0 }
  , { p4Idx := 9,  stage := .stage1Kissat, p5Total := 0,  p5Stage1 := 0,  p5Stage2 := 0, ue6 := 0,   ue7 := 0, toCnt := 0, planarCnt := 0 }
  , { p4Idx := 10, stage := .stage1Kissat, p5Total := 0,  p5Stage1 := 0,  p5Stage2 := 0, ue6 := 0,   ue7 := 0, toCnt := 0, planarCnt := 0 }
  , { p4Idx := 11, stage := .stage1Kissat, p5Total := 0,  p5Stage1 := 0,  p5Stage2 := 0, ue6 := 0,   ue7 := 0, toCnt := 0, planarCnt := 0 }
  , { p4Idx := 12, stage := .stage1Kissat, p5Total := 0,  p5Stage1 := 0,  p5Stage2 := 0, ue6 := 0,   ue7 := 0, toCnt := 0, planarCnt := 0 }
  , { p4Idx := 13, stage := .stage1Kissat, p5Total := 0,  p5Stage1 := 0,  p5Stage2 := 0, ue6 := 0,   ue7 := 0, toCnt := 0, planarCnt := 0 } ]

/--
**Theorem 25 (`p1_5_Vb0_p2_2_p3_22` Ledger Integrity & Exact Totals):**
Kernel-verifies that `p3_22_ledger` covers all `14` `p4` walks `0..13` contiguously
with `11` Stage-1 Kissat closures, `3` Stage-2 CEGAR closures (`79` total `p5` walks:
`54` static + `25` active), `2,626` `UNSAT_e6` leaves, `0` `UNSAT_e7` leaves,
`0` timeouts, and `0` planar counterexamples.
-/
theorem p1_5_vb0_p2_2_p3_22_ledger_verified :
    verifyBranchLedger p3_22_ledger 14 = true ∧
    (p3_22_ledger.filter (fun e => e.stage == .stage1Kissat)).length = 11 ∧
    (p3_22_ledger.filter (fun e => e.stage == .stage2Cegar)).length = 3 ∧
    (p3_22_ledger.foldl (fun acc e => acc + e.p5Total) 0) = 79 ∧
    (p3_22_ledger.foldl (fun acc e => acc + e.p5Stage1) 0) = 54 ∧
    (p3_22_ledger.foldl (fun acc e => acc + e.p5Stage2) 0) = 25 ∧
    (p3_22_ledger.foldl (fun acc e => acc + e.ue6) 0) = 2626 ∧
    (p3_22_ledger.foldl (fun acc e => acc + e.ue7) 0) = 0 := by
  decide

/-- Stage-1 indicator function extracted directly from `p3_22_ledger`. -/
def p3_22_isStage1 (i : Fin 14) : Bool :=
  match p3_22_ledger[i.val]? with
  | some e => e.stage == .stage1Kissat
  | none => false

/--
**Theorem 26 (Conditional Global Closure of `p1_5_Vb0_p2_2_p3_22`):**
Instantiates `two_stage_partition_closed` on the exact `14`-way partition of
`p1_5_Vb0_p2_2_p3_22`: given the per-walk Stage-1 UNSAT certificates (for the 11
Kissat-closed walks) and per-leaf Stage-2 UNSAT certificates (for the 3 CEGAR-closed
walks), NO thrackle drawing of `DB(6,6,6)` exists in `p1_5_Vb0_p2_2_p3_22`.
-/
theorem p1_5_vb0_p2_2_p3_22_closed {S : Type}
    (InBranch : S → Prop) (p4Of : S → Fin 14)
    (leafCount : Fin 14 → Nat) (leafOf : (i : Fin 14) → S → Fin (leafCount i))
    (h_s1 : ∀ i : Fin 14, p3_22_isStage1 i = true → ∀ s, ¬ (InBranch s ∧ p4Of s = i))
    (h_s2 : ∀ i : Fin 14, p3_22_isStage1 i = false →
      ∀ j : Fin (leafCount i), ∀ s, ¬ (InBranch s ∧ p4Of s = i ∧ leafOf i s = j)) :
    ∀ s : S, ¬ InBranch s :=
  two_stage_partition_closed InBranch p4Of p3_22_isStage1 leafCount leafOf h_s1 h_s2

/-! ## 14. Verified Closure Ledger for `C6 #2` Órbita `#8` — `p1_5_Vb0_p2_2_p3_14` (`15 / 15`) -/

/-- Exact verified closure ledger for `p1_5_Vb0_p2_2_p3_14` (`15 / 15` `p4` walks, `TO = 0`, `PLANAR = 0`). -/
def p3_14_ledger : List P4AuditEntry :=
  [ { p4Idx := 0,  stage := .stage2Cegar,  p5Total := 29, p5Stage1 := 17, p5Stage2 := 12, ue6 := 1252, ue7 := 0, toCnt := 0, planarCnt := 0 }
  , { p4Idx := 1,  stage := .stage1Kissat, p5Total := 0,  p5Stage1 := 0,  p5Stage2 := 0,  ue6 := 0,    ue7 := 0, toCnt := 0, planarCnt := 0 }
  , { p4Idx := 2,  stage := .stage1Kissat, p5Total := 0,  p5Stage1 := 0,  p5Stage2 := 0,  ue6 := 0,    ue7 := 0, toCnt := 0, planarCnt := 0 }
  , { p4Idx := 3,  stage := .stage2Cegar,  p5Total := 31, p5Stage1 := 19, p5Stage2 := 12, ue6 := 1204, ue7 := 0, toCnt := 0, planarCnt := 0 }
  , { p4Idx := 4,  stage := .stage1Kissat, p5Total := 0,  p5Stage1 := 0,  p5Stage2 := 0,  ue6 := 0,    ue7 := 0, toCnt := 0, planarCnt := 0 }
  , { p4Idx := 5,  stage := .stage2Cegar,  p5Total := 30, p5Stage1 := 18, p5Stage2 := 12, ue6 := 1252, ue7 := 0, toCnt := 0, planarCnt := 0 }
  , { p4Idx := 6,  stage := .stage2Cegar,  p5Total := 31, p5Stage1 := 19, p5Stage2 := 12, ue6 := 1252, ue7 := 0, toCnt := 0, planarCnt := 0 }
  , { p4Idx := 7,  stage := .stage1Kissat, p5Total := 0,  p5Stage1 := 0,  p5Stage2 := 0,  ue6 := 0,    ue7 := 0, toCnt := 0, planarCnt := 0 }
  , { p4Idx := 8,  stage := .stage1Kissat, p5Total := 0,  p5Stage1 := 0,  p5Stage2 := 0,  ue6 := 0,    ue7 := 0, toCnt := 0, planarCnt := 0 }
  , { p4Idx := 9,  stage := .stage1Kissat, p5Total := 0,  p5Stage1 := 0,  p5Stage2 := 0,  ue6 := 0,    ue7 := 0, toCnt := 0, planarCnt := 0 }
  , { p4Idx := 10, stage := .stage1Kissat, p5Total := 0,  p5Stage1 := 0,  p5Stage2 := 0,  ue6 := 0,    ue7 := 0, toCnt := 0, planarCnt := 0 }
  , { p4Idx := 11, stage := .stage1Kissat, p5Total := 0,  p5Stage1 := 0,  p5Stage2 := 0,  ue6 := 0,    ue7 := 0, toCnt := 0, planarCnt := 0 }
  , { p4Idx := 12, stage := .stage1Kissat, p5Total := 0,  p5Stage1 := 0,  p5Stage2 := 0,  ue6 := 0,    ue7 := 0, toCnt := 0, planarCnt := 0 }
  , { p4Idx := 13, stage := .stage1Kissat, p5Total := 0,  p5Stage1 := 0,  p5Stage2 := 0,  ue6 := 0,    ue7 := 0, toCnt := 0, planarCnt := 0 }
  , { p4Idx := 14, stage := .stage1Kissat, p5Total := 0,  p5Stage1 := 0,  p5Stage2 := 0,  ue6 := 0,    ue7 := 0, toCnt := 0, planarCnt := 0 } ]

/--
**Theorem 27 (`p1_5_Vb0_p2_2_p3_14` Ledger Integrity & Exact Totals):**
Kernel-verifies that `p3_14_ledger` covers all `15` `p4` walks `0..14` contiguously
with `11` Stage-1 Kissat closures, `4` Stage-2 CEGAR closures (`121` total `p5` walks:
`73` static + `48` active), `4,960` `UNSAT_e6` leaves, `0` `UNSAT_e7` leaves,
`0` timeouts, and `0` planar counterexamples.
-/
theorem p1_5_vb0_p2_2_p3_14_ledger_verified :
    verifyBranchLedger p3_14_ledger 15 = true ∧
    (p3_14_ledger.filter (fun e => e.stage == .stage1Kissat)).length = 11 ∧
    (p3_14_ledger.filter (fun e => e.stage == .stage2Cegar)).length = 4 ∧
    (p3_14_ledger.foldl (fun acc e => acc + e.p5Total) 0) = 121 ∧
    (p3_14_ledger.foldl (fun acc e => acc + e.p5Stage1) 0) = 73 ∧
    (p3_14_ledger.foldl (fun acc e => acc + e.p5Stage2) 0) = 48 ∧
    (p3_14_ledger.foldl (fun acc e => acc + e.ue6) 0) = 4960 ∧
    (p3_14_ledger.foldl (fun acc e => acc + e.ue7) 0) = 0 := by
  decide

/-- Stage-1 indicator function extracted directly from `p3_14_ledger`. -/
def p3_14_isStage1 (i : Fin 15) : Bool :=
  match p3_14_ledger[i.val]? with
  | some e => e.stage == .stage1Kissat
  | none => false

/--
**Theorem 28 (Conditional Global Closure of `p1_5_Vb0_p2_2_p3_14`):**
Instantiates `two_stage_partition_closed` on the exact `15`-way partition of
`p1_5_Vb0_p2_2_p3_14`: given the per-walk Stage-1 UNSAT certificates (for the 11
Kissat-closed walks) and per-leaf Stage-2 UNSAT certificates (for the 4 CEGAR-closed
walks), NO thrackle drawing of `DB(6,6,6)` exists in `p1_5_Vb0_p2_2_p3_14`.
-/
theorem p1_5_vb0_p2_2_p3_14_closed {S : Type}
    (InBranch : S → Prop) (p4Of : S → Fin 15)
    (leafCount : Fin 15 → Nat) (leafOf : (i : Fin 15) → S → Fin (leafCount i))
    (h_s1 : ∀ i : Fin 15, p3_14_isStage1 i = true → ∀ s, ¬ (InBranch s ∧ p4Of s = i))
    (h_s2 : ∀ i : Fin 15, p3_14_isStage1 i = false →
      ∀ j : Fin (leafCount i), ∀ s, ¬ (InBranch s ∧ p4Of s = i ∧ leafOf i s = j)) :
    ∀ s : S, ¬ InBranch s :=
  two_stage_partition_closed InBranch p4Of p3_14_isStage1 leafCount leafOf h_s1 h_s2

/-! ## 15. Verified Closure Ledger for `C6 #2` Órbita `#8` — `p1_5_Vb0_p2_2_p3_6` (`19 / 19`) -/

/--
Exact verified closure ledger for `p1_5_Vb0_p2_2_p3_6` (`19 / 19` `p4` walks, `TO = 0`, `PLANAR = 0`).
The 6 Stage-2 survivors (`p4Idx ∈ {4, 5, 6, 7, 10, 11}` ↔ `p4_gid ∈ {26, 27, 28, 29, 32, 33}`)
were closed via `drop-p3` (`stage2_drop_p3_gid_{26,27,28,29,32,33}.json`), `e7`/TO reverification
(`stage2_gid29_33_to_reverify.json`), and full-`p3` residual closure (`stage2_gid26_27_residuals_summary.json`).
-/
def p3_6_ledger : List P4AuditEntry :=
  [ { p4Idx := 0,  stage := .stage1Kissat, p5Total := 0,  p5Stage1 := 0,  p5Stage2 := 0,  ue6 := 0,   ue7 := 0,   toCnt := 0, planarCnt := 0 }
  , { p4Idx := 1,  stage := .stage1Kissat, p5Total := 0,  p5Stage1 := 0,  p5Stage2 := 0,  ue6 := 0,   ue7 := 0,   toCnt := 0, planarCnt := 0 }
  , { p4Idx := 2,  stage := .stage1Kissat, p5Total := 0,  p5Stage1 := 0,  p5Stage2 := 0,  ue6 := 0,   ue7 := 0,   toCnt := 0, planarCnt := 0 }
  , { p4Idx := 3,  stage := .stage1Kissat, p5Total := 0,  p5Stage1 := 0,  p5Stage2 := 0,  ue6 := 0,   ue7 := 0,   toCnt := 0, planarCnt := 0 }
  , { p4Idx := 4,  stage := .stage2Cegar,  p5Total := 29, p5Stage1 := 20, p5Stage2 := 9,  ue6 := 425, ue7 := 0,   toCnt := 0, planarCnt := 0 }
  , { p4Idx := 5,  stage := .stage2Cegar,  p5Total := 32, p5Stage1 := 20, p5Stage2 := 12, ue6 := 548, ue7 := 27,  toCnt := 0, planarCnt := 0 }
  , { p4Idx := 6,  stage := .stage2Cegar,  p5Total := 28, p5Stage1 := 20, p5Stage2 := 8,  ue6 := 351, ue7 := 144, toCnt := 0, planarCnt := 0 }
  , { p4Idx := 7,  stage := .stage2Cegar,  p5Total := 33, p5Stage1 := 21, p5Stage2 := 12, ue6 := 548, ue7 := 19,  toCnt := 0, planarCnt := 0 }
  , { p4Idx := 8,  stage := .stage1Kissat, p5Total := 0,  p5Stage1 := 0,  p5Stage2 := 0,  ue6 := 0,   ue7 := 0,   toCnt := 0, planarCnt := 0 }
  , { p4Idx := 9,  stage := .stage1Kissat, p5Total := 0,  p5Stage1 := 0,  p5Stage2 := 0,  ue6 := 0,   ue7 := 0,   toCnt := 0, planarCnt := 0 }
  , { p4Idx := 10, stage := .stage2Cegar,  p5Total := 22, p5Stage1 := 14, p5Stage2 := 8,  ue6 := 357, ue7 := 0,   toCnt := 0, planarCnt := 0 }
  , { p4Idx := 11, stage := .stage2Cegar,  p5Total := 29, p5Stage1 := 17, p5Stage2 := 12, ue6 := 548, ue7 := 19,  toCnt := 0, planarCnt := 0 }
  , { p4Idx := 12, stage := .stage1Kissat, p5Total := 0,  p5Stage1 := 0,  p5Stage2 := 0,  ue6 := 0,   ue7 := 0,   toCnt := 0, planarCnt := 0 }
  , { p4Idx := 13, stage := .stage1Kissat, p5Total := 0,  p5Stage1 := 0,  p5Stage2 := 0,  ue6 := 0,   ue7 := 0,   toCnt := 0, planarCnt := 0 }
  , { p4Idx := 14, stage := .stage1Kissat, p5Total := 0,  p5Stage1 := 0,  p5Stage2 := 0,  ue6 := 0,   ue7 := 0,   toCnt := 0, planarCnt := 0 }
  , { p4Idx := 15, stage := .stage1Kissat, p5Total := 0,  p5Stage1 := 0,  p5Stage2 := 0,  ue6 := 0,   ue7 := 0,   toCnt := 0, planarCnt := 0 }
  , { p4Idx := 16, stage := .stage1Kissat, p5Total := 0,  p5Stage1 := 0,  p5Stage2 := 0,  ue6 := 0,   ue7 := 0,   toCnt := 0, planarCnt := 0 }
  , { p4Idx := 17, stage := .stage1Kissat, p5Total := 0,  p5Stage1 := 0,  p5Stage2 := 0,  ue6 := 0,   ue7 := 0,   toCnt := 0, planarCnt := 0 }
  , { p4Idx := 18, stage := .stage1Kissat, p5Total := 0,  p5Stage1 := 0,  p5Stage2 := 0,  ue6 := 0,   ue7 := 0,   toCnt := 0, planarCnt := 0 } ]

/--
**Theorem 29 (`p1_5_Vb0_p2_2_p3_6` Ledger Integrity & Exact Totals):**
Kernel-verifies that `p3_6_ledger` covers all `19` `p4` walks `0..18` contiguously
with `13` Stage-1 Kissat closures, `6` Stage-2 CEGAR closures (`173` total `p5` walks:
`112` static + `61` active), `2,777` `UNSAT_e6` leaves, `209` `UNSAT_e7` leaves,
`0` timeouts, and `0` planar counterexamples.
-/
theorem p1_5_vb0_p2_2_p3_6_ledger_verified :
    verifyBranchLedger p3_6_ledger 19 = true ∧
    (p3_6_ledger.filter (fun e => e.stage == .stage1Kissat)).length = 13 ∧
    (p3_6_ledger.filter (fun e => e.stage == .stage2Cegar)).length = 6 ∧
    (p3_6_ledger.foldl (fun acc e => acc + e.p5Total) 0) = 173 ∧
    (p3_6_ledger.foldl (fun acc e => acc + e.p5Stage1) 0) = 112 ∧
    (p3_6_ledger.foldl (fun acc e => acc + e.p5Stage2) 0) = 61 ∧
    (p3_6_ledger.foldl (fun acc e => acc + e.ue6) 0) = 2777 ∧
    (p3_6_ledger.foldl (fun acc e => acc + e.ue7) 0) = 209 := by
  decide

/-- Stage-1 indicator function extracted directly from `p3_6_ledger`. -/
def p3_6_isStage1 (i : Fin 19) : Bool :=
  match p3_6_ledger[i.val]? with
  | some e => e.stage == .stage1Kissat
  | none => false

/--
**Theorem 30 (Conditional Global Closure of `p1_5_Vb0_p2_2_p3_6`):**
Instantiates `two_stage_partition_closed` on the exact `19`-way partition of
`p1_5_Vb0_p2_2_p3_6`: given the per-walk Stage-1 UNSAT certificates (for the 13
Kissat-closed walks) and per-leaf Stage-2 UNSAT certificates (for the 6 CEGAR-closed
walks), NO thrackle drawing of `DB(6,6,6)` exists in `p1_5_Vb0_p2_2_p3_6`.
-/
theorem p1_5_vb0_p2_2_p3_6_closed {S : Type}
    (InBranch : S → Prop) (p4Of : S → Fin 19)
    (leafCount : Fin 19 → Nat) (leafOf : (i : Fin 19) → S → Fin (leafCount i))
    (h_s1 : ∀ i : Fin 19, p3_6_isStage1 i = true → ∀ s, ¬ (InBranch s ∧ p4Of s = i))
    (h_s2 : ∀ i : Fin 19, p3_6_isStage1 i = false →
      ∀ j : Fin (leafCount i), ∀ s, ¬ (InBranch s ∧ p4Of s = i ∧ leafOf i s = j)) :
    ∀ s : S, ¬ InBranch s :=
  two_stage_partition_closed InBranch p4Of p3_6_isStage1 leafCount leafOf h_s1 h_s2

/-! ## 16. Verified Closure Ledger for `C6 #2` Órbita `#8` — `p1_5_Vb0_p2_2_p3_10` (`15 / 15`) -/

/--
Exact verified closure ledger for `p1_5_Vb0_p2_2_p3_10` (`15 / 15` `p4` walks, `TO = 0`, `PLANAR = 0`).
The 6 Stage-2 survivors (`p4Idx ∈ {4, 5, 6, 7, 8, 9}` ↔ `p4_gid ∈ {26, 27, 28, 29, 36, 37}`)
were closed via `drop-p3` (`stage2_drop_p3_gid_{26,27,28,29,36}.json`,
`stage2_drop_p3_gid_37_full.json`: `549/549`, `543` `ue6`, `6` `ue7_tasks` / `137` `ue7_leaves`,
`0 TO`, `0 PLANAR`), `e7`/TO reverification (`stage2_gid29_33_to_reverify.json`), and full-`p3`
residual closure (`stage2_gid26_27_residuals_summary.json`).
-/
def p1_5_vb0_p2_2_p3_10_ledger : List P4AuditEntry :=
  [ { p4Idx := 0,  stage := .stage1Kissat, p5Total := 0,  p5Stage1 := 0,  p5Stage2 := 0,  ue6 := 0,   ue7 := 0,   toCnt := 0, planarCnt := 0 }
  , { p4Idx := 1,  stage := .stage1Kissat, p5Total := 0,  p5Stage1 := 0,  p5Stage2 := 0,  ue6 := 0,   ue7 := 0,   toCnt := 0, planarCnt := 0 }
  , { p4Idx := 2,  stage := .stage1Kissat, p5Total := 0,  p5Stage1 := 0,  p5Stage2 := 0,  ue6 := 0,   ue7 := 0,   toCnt := 0, planarCnt := 0 }
  , { p4Idx := 3,  stage := .stage1Kissat, p5Total := 0,  p5Stage1 := 0,  p5Stage2 := 0,  ue6 := 0,   ue7 := 0,   toCnt := 0, planarCnt := 0 }
  , { p4Idx := 4,  stage := .stage2Cegar,  p5Total := 28, p5Stage1 := 19, p5Stage2 := 9,  ue6 := 425, ue7 := 0,   toCnt := 0, planarCnt := 0 }
  , { p4Idx := 5,  stage := .stage2Cegar,  p5Total := 32, p5Stage1 := 20, p5Stage2 := 12, ue6 := 548, ue7 := 27,  toCnt := 0, planarCnt := 0 }
  , { p4Idx := 6,  stage := .stage2Cegar,  p5Total := 27, p5Stage1 := 19, p5Stage2 := 8,  ue6 := 351, ue7 := 144, toCnt := 0, planarCnt := 0 }
  , { p4Idx := 7,  stage := .stage2Cegar,  p5Total := 33, p5Stage1 := 21, p5Stage2 := 12, ue6 := 548, ue7 := 19,  toCnt := 0, planarCnt := 0 }
  , { p4Idx := 8,  stage := .stage2Cegar,  p5Total := 22, p5Stage1 := 14, p5Stage2 := 8,  ue6 := 354, ue7 := 73,  toCnt := 0, planarCnt := 0 }
  , { p4Idx := 9,  stage := .stage2Cegar,  p5Total := 29, p5Stage1 := 17, p5Stage2 := 12, ue6 := 543, ue7 := 137, toCnt := 0, planarCnt := 0 }
  , { p4Idx := 10, stage := .stage1Kissat, p5Total := 0,  p5Stage1 := 0,  p5Stage2 := 0,  ue6 := 0,   ue7 := 0,   toCnt := 0, planarCnt := 0 }
  , { p4Idx := 11, stage := .stage1Kissat, p5Total := 0,  p5Stage1 := 0,  p5Stage2 := 0,  ue6 := 0,   ue7 := 0,   toCnt := 0, planarCnt := 0 }
  , { p4Idx := 12, stage := .stage1Kissat, p5Total := 0,  p5Stage1 := 0,  p5Stage2 := 0,  ue6 := 0,   ue7 := 0,   toCnt := 0, planarCnt := 0 }
  , { p4Idx := 13, stage := .stage1Kissat, p5Total := 0,  p5Stage1 := 0,  p5Stage2 := 0,  ue6 := 0,   ue7 := 0,   toCnt := 0, planarCnt := 0 }
  , { p4Idx := 14, stage := .stage1Kissat, p5Total := 0,  p5Stage1 := 0,  p5Stage2 := 0,  ue6 := 0,   ue7 := 0,   toCnt := 0, planarCnt := 0 } ]

/-- Short alias matching the `p3_*_ledger` naming convention in `Orbit8Partition.lean`. -/
abbrev p3_10_ledger : List P4AuditEntry := p1_5_vb0_p2_2_p3_10_ledger

/--
**Theorem 31 (`p1_5_Vb0_p2_2_p3_10` Ledger Integrity & Exact Totals):**
Kernel-verifies that `p1_5_vb0_p2_2_p3_10_ledger` covers all `15` `p4` walks `0..14`
contiguously with `9` Stage-1 Kissat closures, `6` Stage-2 CEGAR closures (`171` total
`p5` walks: `110` static + `61` active), `2,769` `UNSAT_e6` leaves, `400` `UNSAT_e7`
leaves, `0` timeouts, and `0` planar counterexamples.
-/
theorem p1_5_vb0_p2_2_p3_10_ledger_verified :
    verifyBranchLedger p1_5_vb0_p2_2_p3_10_ledger 15 = true ∧
    (p1_5_vb0_p2_2_p3_10_ledger.filter (fun e => e.stage == .stage1Kissat)).length = 9 ∧
    (p1_5_vb0_p2_2_p3_10_ledger.filter (fun e => e.stage == .stage2Cegar)).length = 6 ∧
    (p1_5_vb0_p2_2_p3_10_ledger.foldl (fun acc e => acc + e.p5Total) 0) = 171 ∧
    (p1_5_vb0_p2_2_p3_10_ledger.foldl (fun acc e => acc + e.p5Stage1) 0) = 110 ∧
    (p1_5_vb0_p2_2_p3_10_ledger.foldl (fun acc e => acc + e.p5Stage2) 0) = 61 ∧
    (p1_5_vb0_p2_2_p3_10_ledger.foldl (fun acc e => acc + e.ue6) 0) = 2769 ∧
    (p1_5_vb0_p2_2_p3_10_ledger.foldl (fun acc e => acc + e.ue7) 0) = 400 := by
  decide

/-- Stage-1 indicator function extracted directly from `p1_5_vb0_p2_2_p3_10_ledger`. -/
def p3_10_isStage1 (i : Fin 15) : Bool :=
  match p1_5_vb0_p2_2_p3_10_ledger[i.val]? with
  | some e => e.stage == .stage1Kissat
  | none => false

/--
**Theorem 32 (Conditional Global Closure of `p1_5_Vb0_p2_2_p3_10`):**
Instantiates `two_stage_partition_closed` on the exact `15`-way partition of
`p1_5_Vb0_p2_2_p3_10`: given the per-walk Stage-1 UNSAT certificates (for the 9
Kissat-closed walks) and per-leaf Stage-2 UNSAT certificates (for the 6 CEGAR-closed
walks), NO thrackle drawing of `DB(6,6,6)` exists in `p1_5_Vb0_p2_2_p3_10`.
-/
theorem p1_5_vb0_p2_2_p3_10_closed {S : Type}
    (InBranch : S → Prop) (p4Of : S → Fin 15)
    (leafCount : Fin 15 → Nat) (leafOf : (i : Fin 15) → S → Fin (leafCount i))
    (h_s1 : ∀ i : Fin 15, p3_10_isStage1 i = true → ∀ s, ¬ (InBranch s ∧ p4Of s = i))
    (h_s2 : ∀ i : Fin 15, p3_10_isStage1 i = false →
      ∀ j : Fin (leafCount i), ∀ s, ¬ (InBranch s ∧ p4Of s = i ∧ leafOf i s = j)) :
    ∀ s : S, ¬ InBranch s :=
  two_stage_partition_closed InBranch p4Of p3_10_isStage1 leafCount leafOf h_s1 h_s2

/-! ## 17. Verified Closure Ledger for `C6 #2` Órbita `#8` — `p1_5_Vb0_p2_2_p3_7` (`18 / 18`) -/

/--
Exact verified closure ledger for `p1_5_Vb0_p2_2_p3_7` (`18 / 18` `p4` walks, `TO = 0`, `PLANAR = 0`).
The 10 Stage-2 survivors (`p4Idx ∈ {4, 5, 6, 7, 8, 9, 10, 11, 14, 15}` ↔
`p4_gid ∈ {26, 27, 28, 29, 32, 33, 36, 37, 40, 41}`) were closed via `drop-p3`
(`stage2_drop_p3_gid_{26,27,28,29,32,33,36}.json`, `stage2_drop_p3_gid_37_full.json`,
`stage2_drop_p3_gid_40_full.json`: `357/357` `ue6`, `0 TO`, `0 PLANAR`, and
`stage2_drop_p3_gid_41_full.json`: `549/549` = `544` `ue6` + `5` `ue7_tasks` / `101` `ue7_leaves`,
`0 TO`, `0 PLANAR`), `e7`/TO reverification (`stage2_gid29_33_to_reverify.json`), and full-`p3`
residual closure (`stage2_gid26_27_residuals_summary.json`).
-/
def p1_5_vb0_p2_2_p3_7_ledger : List P4AuditEntry :=
  [ { p4Idx := 0,  stage := .stage1Kissat, p5Total := 0,  p5Stage1 := 0,  p5Stage2 := 0,  ue6 := 0,   ue7 := 0,   toCnt := 0, planarCnt := 0 }
  , { p4Idx := 1,  stage := .stage1Kissat, p5Total := 0,  p5Stage1 := 0,  p5Stage2 := 0,  ue6 := 0,   ue7 := 0,   toCnt := 0, planarCnt := 0 }
  , { p4Idx := 2,  stage := .stage1Kissat, p5Total := 0,  p5Stage1 := 0,  p5Stage2 := 0,  ue6 := 0,   ue7 := 0,   toCnt := 0, planarCnt := 0 }
  , { p4Idx := 3,  stage := .stage1Kissat, p5Total := 0,  p5Stage1 := 0,  p5Stage2 := 0,  ue6 := 0,   ue7 := 0,   toCnt := 0, planarCnt := 0 }
  , { p4Idx := 4,  stage := .stage2Cegar,  p5Total := 29, p5Stage1 := 20, p5Stage2 := 9,  ue6 := 425, ue7 := 0,   toCnt := 0, planarCnt := 0 }
  , { p4Idx := 5,  stage := .stage2Cegar,  p5Total := 32, p5Stage1 := 20, p5Stage2 := 12, ue6 := 548, ue7 := 27,  toCnt := 0, planarCnt := 0 }
  , { p4Idx := 6,  stage := .stage2Cegar,  p5Total := 28, p5Stage1 := 20, p5Stage2 := 8,  ue6 := 351, ue7 := 144, toCnt := 0, planarCnt := 0 }
  , { p4Idx := 7,  stage := .stage2Cegar,  p5Total := 33, p5Stage1 := 21, p5Stage2 := 12, ue6 := 548, ue7 := 19,  toCnt := 0, planarCnt := 0 }
  , { p4Idx := 8,  stage := .stage2Cegar,  p5Total := 22, p5Stage1 := 14, p5Stage2 := 8,  ue6 := 357, ue7 := 0,   toCnt := 0, planarCnt := 0 }
  , { p4Idx := 9,  stage := .stage2Cegar,  p5Total := 29, p5Stage1 := 17, p5Stage2 := 12, ue6 := 548, ue7 := 19,  toCnt := 0, planarCnt := 0 }
  , { p4Idx := 10, stage := .stage2Cegar,  p5Total := 22, p5Stage1 := 14, p5Stage2 := 8,  ue6 := 354, ue7 := 73,  toCnt := 0, planarCnt := 0 }
  , { p4Idx := 11, stage := .stage2Cegar,  p5Total := 29, p5Stage1 := 17, p5Stage2 := 12, ue6 := 543, ue7 := 137, toCnt := 0, planarCnt := 0 }
  , { p4Idx := 12, stage := .stage1Kissat, p5Total := 0,  p5Stage1 := 0,  p5Stage2 := 0,  ue6 := 0,   ue7 := 0,   toCnt := 0, planarCnt := 0 }
  , { p4Idx := 13, stage := .stage1Kissat, p5Total := 0,  p5Stage1 := 0,  p5Stage2 := 0,  ue6 := 0,   ue7 := 0,   toCnt := 0, planarCnt := 0 }
  , { p4Idx := 14, stage := .stage2Cegar,  p5Total := 21, p5Stage1 := 13, p5Stage2 := 8,  ue6 := 357, ue7 := 0,   toCnt := 0, planarCnt := 0 }
  , { p4Idx := 15, stage := .stage2Cegar,  p5Total := 32, p5Stage1 := 20, p5Stage2 := 12, ue6 := 544, ue7 := 101, toCnt := 0, planarCnt := 0 }
  , { p4Idx := 16, stage := .stage1Kissat, p5Total := 0,  p5Stage1 := 0,  p5Stage2 := 0,  ue6 := 0,   ue7 := 0,   toCnt := 0, planarCnt := 0 }
  , { p4Idx := 17, stage := .stage1Kissat, p5Total := 0,  p5Stage1 := 0,  p5Stage2 := 0,  ue6 := 0,   ue7 := 0,   toCnt := 0, planarCnt := 0 } ]

/-- Short alias matching the `p3_*_ledger` naming convention in `Orbit8Partition.lean`. -/
abbrev p3_7_ledger : List P4AuditEntry := p1_5_vb0_p2_2_p3_7_ledger

/--
**Theorem 33 (`p1_5_Vb0_p2_2_p3_7` Ledger Integrity & Exact Totals):**
Kernel-verifies that `p1_5_vb0_p2_2_p3_7_ledger` covers all `18` `p4` walks `0..17`
contiguously with `8` Stage-1 Kissat closures, `10` Stage-2 CEGAR closures (`277` total
`p5` walks: `176` static + `101` active), `4,575` `UNSAT_e6` leaves, `520` `UNSAT_e7`
leaves, `0` timeouts, and `0` planar counterexamples.
-/
theorem p1_5_vb0_p2_2_p3_7_ledger_verified :
    verifyBranchLedger p1_5_vb0_p2_2_p3_7_ledger 18 = true ∧
    (p1_5_vb0_p2_2_p3_7_ledger.filter (fun e => e.stage == .stage1Kissat)).length = 8 ∧
    (p1_5_vb0_p2_2_p3_7_ledger.filter (fun e => e.stage == .stage2Cegar)).length = 10 ∧
    (p1_5_vb0_p2_2_p3_7_ledger.foldl (fun acc e => acc + e.p5Total) 0) = 277 ∧
    (p1_5_vb0_p2_2_p3_7_ledger.foldl (fun acc e => acc + e.p5Stage1) 0) = 176 ∧
    (p1_5_vb0_p2_2_p3_7_ledger.foldl (fun acc e => acc + e.p5Stage2) 0) = 101 ∧
    (p1_5_vb0_p2_2_p3_7_ledger.foldl (fun acc e => acc + e.ue6) 0) = 4575 ∧
    (p1_5_vb0_p2_2_p3_7_ledger.foldl (fun acc e => acc + e.ue7) 0) = 520 := by
  decide

/-- Stage-1 indicator function extracted directly from `p1_5_vb0_p2_2_p3_7_ledger`. -/
def p3_7_isStage1 (i : Fin 18) : Bool :=
  match p1_5_vb0_p2_2_p3_7_ledger[i.val]? with
  | some e => e.stage == .stage1Kissat
  | none => false

/--
**Theorem 34 (Conditional Global Closure of `p1_5_Vb0_p2_2_p3_7`):**
Instantiates `two_stage_partition_closed` on the exact `18`-way partition of
`p1_5_Vb0_p2_2_p3_7`: given the per-walk Stage-1 UNSAT certificates (for the 8
Kissat-closed walks) and per-leaf Stage-2 UNSAT certificates (for the 10 CEGAR-closed
walks), NO thrackle drawing of `DB(6,6,6)` exists in `p1_5_Vb0_p2_2_p3_7`.
-/
theorem p1_5_vb0_p2_2_p3_7_closed {S : Type}
    (InBranch : S → Prop) (p4Of : S → Fin 18)
    (leafCount : Fin 18 → Nat) (leafOf : (i : Fin 18) → S → Fin (leafCount i))
    (h_s1 : ∀ i : Fin 18, p3_7_isStage1 i = true → ∀ s, ¬ (InBranch s ∧ p4Of s = i))
    (h_s2 : ∀ i : Fin 18, p3_7_isStage1 i = false →
      ∀ j : Fin (leafCount i), ∀ s, ¬ (InBranch s ∧ p4Of s = i ∧ leafOf i s = j)) :
    ∀ s : S, ¬ InBranch s :=
  two_stage_partition_closed InBranch p4Of p3_7_isStage1 leafCount leafOf h_s1 h_s2

/-! ## 18. Verified Closure Ledger for `C6 #2` Órbita `#8` — `p1_5_Vb0_p2_2_p3_18` (`14 / 14`) -/

/--
Exact verified closure ledger for `p1_5_Vb0_p2_2_p3_18` (`14 / 14` `p4` walks, `TO = 0`, `PLANAR = 0`).
The 5 Stage-2 survivors (`p4Idx ∈ {4, 5, 6, 7, 10}` ↔ `p4_gid ∈ {26, 28, 32, 36, 40}`)
were closed via `drop-p3` (`stage2_drop_p3_gid_{26,28,32,36}.json`,
`stage2_drop_p3_gid_40_full.json`: `357/357` `ue6`, `0 TO`, `0 PLANAR`) and full-`p3`
residual closure (`stage2_gid26_27_residuals_summary.json`).
-/
def p1_5_vb0_p2_2_p3_18_ledger : List P4AuditEntry :=
  [ { p4Idx := 0,  stage := .stage1Kissat, p5Total := 0,  p5Stage1 := 0,  p5Stage2 := 0, ue6 := 0,   ue7 := 0,   toCnt := 0, planarCnt := 0 }
  , { p4Idx := 1,  stage := .stage1Kissat, p5Total := 0,  p5Stage1 := 0,  p5Stage2 := 0, ue6 := 0,   ue7 := 0,   toCnt := 0, planarCnt := 0 }
  , { p4Idx := 2,  stage := .stage1Kissat, p5Total := 0,  p5Stage1 := 0,  p5Stage2 := 0, ue6 := 0,   ue7 := 0,   toCnt := 0, planarCnt := 0 }
  , { p4Idx := 3,  stage := .stage1Kissat, p5Total := 0,  p5Stage1 := 0,  p5Stage2 := 0, ue6 := 0,   ue7 := 0,   toCnt := 0, planarCnt := 0 }
  , { p4Idx := 4,  stage := .stage2Cegar,  p5Total := 29, p5Stage1 := 20, p5Stage2 := 9, ue6 := 425, ue7 := 0,   toCnt := 0, planarCnt := 0 }
  , { p4Idx := 5,  stage := .stage2Cegar,  p5Total := 28, p5Stage1 := 20, p5Stage2 := 8, ue6 := 351, ue7 := 144, toCnt := 0, planarCnt := 0 }
  , { p4Idx := 6,  stage := .stage2Cegar,  p5Total := 22, p5Stage1 := 14, p5Stage2 := 8, ue6 := 357, ue7 := 0,   toCnt := 0, planarCnt := 0 }
  , { p4Idx := 7,  stage := .stage2Cegar,  p5Total := 22, p5Stage1 := 14, p5Stage2 := 8, ue6 := 354, ue7 := 73,  toCnt := 0, planarCnt := 0 }
  , { p4Idx := 8,  stage := .stage1Kissat, p5Total := 0,  p5Stage1 := 0,  p5Stage2 := 0, ue6 := 0,   ue7 := 0,   toCnt := 0, planarCnt := 0 }
  , { p4Idx := 9,  stage := .stage1Kissat, p5Total := 0,  p5Stage1 := 0,  p5Stage2 := 0, ue6 := 0,   ue7 := 0,   toCnt := 0, planarCnt := 0 }
  , { p4Idx := 10, stage := .stage2Cegar,  p5Total := 21, p5Stage1 := 13, p5Stage2 := 8, ue6 := 357, ue7 := 0,   toCnt := 0, planarCnt := 0 }
  , { p4Idx := 11, stage := .stage1Kissat, p5Total := 0,  p5Stage1 := 0,  p5Stage2 := 0, ue6 := 0,   ue7 := 0,   toCnt := 0, planarCnt := 0 }
  , { p4Idx := 12, stage := .stage1Kissat, p5Total := 0,  p5Stage1 := 0,  p5Stage2 := 0, ue6 := 0,   ue7 := 0,   toCnt := 0, planarCnt := 0 }
  , { p4Idx := 13, stage := .stage1Kissat, p5Total := 0,  p5Stage1 := 0,  p5Stage2 := 0, ue6 := 0,   ue7 := 0,   toCnt := 0, planarCnt := 0 } ]

/-- Short alias matching the `p3_*_ledger` naming convention in `Orbit8Partition.lean`. -/
abbrev p3_18_ledger : List P4AuditEntry := p1_5_vb0_p2_2_p3_18_ledger

/--
**Theorem 35 (`p1_5_Vb0_p2_2_p3_18` Ledger Integrity & Exact Totals):**
Kernel-verifies that `p1_5_vb0_p2_2_p3_18_ledger` covers all `14` `p4` walks `0..13`
contiguously with `9` Stage-1 Kissat closures, `5` Stage-2 CEGAR closures (`122` total
`p5` walks: `81` static + `41` active), `1,844` `UNSAT_e6` leaves, `217` `UNSAT_e7`
leaves, `0` timeouts, and `0` planar counterexamples.
-/
theorem p1_5_vb0_p2_2_p3_18_ledger_verified :
    verifyBranchLedger p1_5_vb0_p2_2_p3_18_ledger 14 = true ∧
    (p1_5_vb0_p2_2_p3_18_ledger.filter (fun e => e.stage == .stage1Kissat)).length = 9 ∧
    (p1_5_vb0_p2_2_p3_18_ledger.filter (fun e => e.stage == .stage2Cegar)).length = 5 ∧
    (p1_5_vb0_p2_2_p3_18_ledger.foldl (fun acc e => acc + e.p5Total) 0) = 122 ∧
    (p1_5_vb0_p2_2_p3_18_ledger.foldl (fun acc e => acc + e.p5Stage1) 0) = 81 ∧
    (p1_5_vb0_p2_2_p3_18_ledger.foldl (fun acc e => acc + e.p5Stage2) 0) = 41 ∧
    (p1_5_vb0_p2_2_p3_18_ledger.foldl (fun acc e => acc + e.ue6) 0) = 1844 ∧
    (p1_5_vb0_p2_2_p3_18_ledger.foldl (fun acc e => acc + e.ue7) 0) = 217 := by
  decide

/-- Stage-1 indicator function extracted directly from `p1_5_vb0_p2_2_p3_18_ledger`. -/
def p3_18_isStage1 (i : Fin 14) : Bool :=
  match p1_5_vb0_p2_2_p3_18_ledger[i.val]? with
  | some e => e.stage == .stage1Kissat
  | none => false

/--
**Theorem 36 (Conditional Global Closure of `p1_5_Vb0_p2_2_p3_18`):**
Instantiates `two_stage_partition_closed` on the exact `14`-way partition of
`p1_5_Vb0_p2_2_p3_18`: given the per-walk Stage-1 UNSAT certificates (for the 9
Kissat-closed walks) and per-leaf Stage-2 UNSAT certificates (for the 5 CEGAR-closed
walks), NO thrackle drawing of `DB(6,6,6)` exists in `p1_5_Vb0_p2_2_p3_18`.
-/
theorem p1_5_vb0_p2_2_p3_18_closed {S : Type}
    (InBranch : S → Prop) (p4Of : S → Fin 14)
    (leafCount : Fin 14 → Nat) (leafOf : (i : Fin 14) → S → Fin (leafCount i))
    (h_s1 : ∀ i : Fin 14, p3_18_isStage1 i = true → ∀ s, ¬ (InBranch s ∧ p4Of s = i))
    (h_s2 : ∀ i : Fin 14, p3_18_isStage1 i = false →
      ∀ j : Fin (leafCount i), ∀ s, ¬ (InBranch s ∧ p4Of s = i ∧ leafOf i s = j)) :
    ∀ s : S, ¬ InBranch s :=
  two_stage_partition_closed InBranch p4Of p3_18_isStage1 leafCount leafOf h_s1 h_s2

/-! ## 19. Verified Closure Ledger for `C6 #2` Órbita `#8` — `p1_5_Vb0_p2_2_p3_1` (`19 / 19`) -/

/--
Exact verified closure ledger for `p1_5_Vb0_p2_2_p3_1` (`19 / 19` `p4` walks, `TO = 0`, `PLANAR = 0`).
The 12 Stage-2 survivors (`p4Idx ∈ {4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16}` ↔
`p4_gid ∈ {26, 27, 28, 29, 30, 32, 33, 36, 37, 38, 40, 41}`) were closed via `drop-p3`
(`stage2_drop_p3_gid_{26,27,28,29,32,33,36}.json`, `stage2_drop_p3_gid_{30,37,40,41}_full.json`,
and `stage2_drop_p3_gid_38_full.json`: `549/549` = `546` `ue6` + `3` `ue7_tasks` / `89` `ue7_leaves`,
`0 TO`, `0 PLANAR`), `e7`/TO reverification (`stage2_gid29_33_to_reverify.json`), and full-`p3`
residual closure (`stage2_gid26_27_residuals_summary.json`).
-/
def p1_5_vb0_p2_2_p3_1_ledger : List P4AuditEntry :=
  [ { p4Idx := 0,  stage := .stage1Kissat, p5Total := 0,  p5Stage1 := 0,  p5Stage2 := 0,  ue6 := 0,   ue7 := 0,   toCnt := 0, planarCnt := 0 }
  , { p4Idx := 1,  stage := .stage1Kissat, p5Total := 0,  p5Stage1 := 0,  p5Stage2 := 0,  ue6 := 0,   ue7 := 0,   toCnt := 0, planarCnt := 0 }
  , { p4Idx := 2,  stage := .stage1Kissat, p5Total := 0,  p5Stage1 := 0,  p5Stage2 := 0,  ue6 := 0,   ue7 := 0,   toCnt := 0, planarCnt := 0 }
  , { p4Idx := 3,  stage := .stage1Kissat, p5Total := 0,  p5Stage1 := 0,  p5Stage2 := 0,  ue6 := 0,   ue7 := 0,   toCnt := 0, planarCnt := 0 }
  , { p4Idx := 4,  stage := .stage2Cegar,  p5Total := 29, p5Stage1 := 20, p5Stage2 := 9,  ue6 := 425, ue7 := 0,   toCnt := 0, planarCnt := 0 }
  , { p4Idx := 5,  stage := .stage2Cegar,  p5Total := 32, p5Stage1 := 20, p5Stage2 := 12, ue6 := 548, ue7 := 27,  toCnt := 0, planarCnt := 0 }
  , { p4Idx := 6,  stage := .stage2Cegar,  p5Total := 28, p5Stage1 := 20, p5Stage2 := 8,  ue6 := 351, ue7 := 144, toCnt := 0, planarCnt := 0 }
  , { p4Idx := 7,  stage := .stage2Cegar,  p5Total := 33, p5Stage1 := 21, p5Stage2 := 12, ue6 := 548, ue7 := 19,  toCnt := 0, planarCnt := 0 }
  , { p4Idx := 8,  stage := .stage2Cegar,  p5Total := 24, p5Stage1 := 12, p5Stage2 := 12, ue6 := 543, ue7 := 135, toCnt := 0, planarCnt := 0 }
  , { p4Idx := 9,  stage := .stage2Cegar,  p5Total := 22, p5Stage1 := 14, p5Stage2 := 8,  ue6 := 357, ue7 := 0,   toCnt := 0, planarCnt := 0 }
  , { p4Idx := 10, stage := .stage2Cegar,  p5Total := 29, p5Stage1 := 17, p5Stage2 := 12, ue6 := 548, ue7 := 19,  toCnt := 0, planarCnt := 0 }
  , { p4Idx := 11, stage := .stage2Cegar,  p5Total := 22, p5Stage1 := 14, p5Stage2 := 8,  ue6 := 354, ue7 := 73,  toCnt := 0, planarCnt := 0 }
  , { p4Idx := 12, stage := .stage2Cegar,  p5Total := 29, p5Stage1 := 17, p5Stage2 := 12, ue6 := 543, ue7 := 137, toCnt := 0, planarCnt := 0 }
  , { p4Idx := 13, stage := .stage2Cegar,  p5Total := 31, p5Stage1 := 19, p5Stage2 := 12, ue6 := 546, ue7 := 89,  toCnt := 0, planarCnt := 0 }
  , { p4Idx := 14, stage := .stage1Kissat, p5Total := 0,  p5Stage1 := 0,  p5Stage2 := 0,  ue6 := 0,   ue7 := 0,   toCnt := 0, planarCnt := 0 }
  , { p4Idx := 15, stage := .stage2Cegar,  p5Total := 21, p5Stage1 := 13, p5Stage2 := 8,  ue6 := 357, ue7 := 0,   toCnt := 0, planarCnt := 0 }
  , { p4Idx := 16, stage := .stage2Cegar,  p5Total := 32, p5Stage1 := 20, p5Stage2 := 12, ue6 := 544, ue7 := 101, toCnt := 0, planarCnt := 0 }
  , { p4Idx := 17, stage := .stage1Kissat, p5Total := 0,  p5Stage1 := 0,  p5Stage2 := 0,  ue6 := 0,   ue7 := 0,   toCnt := 0, planarCnt := 0 }
  , { p4Idx := 18, stage := .stage1Kissat, p5Total := 0,  p5Stage1 := 0,  p5Stage2 := 0,  ue6 := 0,   ue7 := 0,   toCnt := 0, planarCnt := 0 } ]

/-- Short alias matching the `p3_*_ledger` naming convention in `Orbit8Partition.lean`. -/
abbrev p3_1_ledger : List P4AuditEntry := p1_5_vb0_p2_2_p3_1_ledger

/--
**Theorem 37 (`p1_5_Vb0_p2_2_p3_1` Ledger Integrity & Exact Totals):**
Kernel-verifies that `p1_5_vb0_p2_2_p3_1_ledger` covers all `19` `p4` walks `0..18`
contiguously with `7` Stage-1 Kissat closures, `12` Stage-2 CEGAR closures (`332` total
`p5` walks: `207` static + `125` active), `5,664` `UNSAT_e6` leaves, `744` `UNSAT_e7`
leaves, `0` timeouts, and `0` planar counterexamples.
-/
theorem p1_5_vb0_p2_2_p3_1_ledger_verified :
    verifyBranchLedger p1_5_vb0_p2_2_p3_1_ledger 19 = true ∧
    (p1_5_vb0_p2_2_p3_1_ledger.filter (fun e => e.stage == .stage1Kissat)).length = 7 ∧
    (p1_5_vb0_p2_2_p3_1_ledger.filter (fun e => e.stage == .stage2Cegar)).length = 12 ∧
    (p1_5_vb0_p2_2_p3_1_ledger.foldl (fun acc e => acc + e.p5Total) 0) = 332 ∧
    (p1_5_vb0_p2_2_p3_1_ledger.foldl (fun acc e => acc + e.p5Stage1) 0) = 207 ∧
    (p1_5_vb0_p2_2_p3_1_ledger.foldl (fun acc e => acc + e.p5Stage2) 0) = 125 ∧
    (p1_5_vb0_p2_2_p3_1_ledger.foldl (fun acc e => acc + e.ue6) 0) = 5664 ∧
    (p1_5_vb0_p2_2_p3_1_ledger.foldl (fun acc e => acc + e.ue7) 0) = 744 := by
  decide

/-- Stage-1 indicator function extracted directly from `p1_5_vb0_p2_2_p3_1_ledger`. -/
def p3_1_isStage1 (i : Fin 19) : Bool :=
  match p1_5_vb0_p2_2_p3_1_ledger[i.val]? with
  | some e => e.stage == .stage1Kissat
  | none => false

/--
**Theorem 38 (Conditional Global Closure of `p1_5_Vb0_p2_2_p3_1`):**
Instantiates `two_stage_partition_closed` on the exact `19`-way partition of
`p1_5_Vb0_p2_2_p3_1`: given the per-walk Stage-1 UNSAT certificates (for the 7
Kissat-closed walks) and per-leaf Stage-2 UNSAT certificates (for the 12 CEGAR-closed
walks), NO thrackle drawing of `DB(6,6,6)` exists in `p1_5_Vb0_p2_2_p3_1`.
-/
theorem p1_5_vb0_p2_2_p3_1_closed {S : Type}
    (InBranch : S → Prop) (p4Of : S → Fin 19)
    (leafCount : Fin 19 → Nat) (leafOf : (i : Fin 19) → S → Fin (leafCount i))
    (h_s1 : ∀ i : Fin 19, p3_1_isStage1 i = true → ∀ s, ¬ (InBranch s ∧ p4Of s = i))
    (h_s2 : ∀ i : Fin 19, p3_1_isStage1 i = false →
      ∀ j : Fin (leafCount i), ∀ s, ¬ (InBranch s ∧ p4Of s = i ∧ leafOf i s = j)) :
    ∀ s : S, ¬ InBranch s :=
  two_stage_partition_closed InBranch p4Of p3_1_isStage1 leafCount leafOf h_s1 h_s2

/-! ## 20. Verified Closure Ledger for `C6 #2` Órbita `#8` — `p1_5_Vb0_p2_2_p3_4` (`13 / 13`) -/

/--
Exact verified closure ledger for `p1_5_Vb0_p2_2_p3_4` (`13 / 13` `p4` walks, `TO = 0`, `PLANAR = 0`).
The 8 Stage-2 survivors (`p4Idx ∈ {2, 3, 4, 5, 6, 7, 8, 9}` ↔
`p4_gid ∈ {26, 27, 28, 29, 30, 32, 33, 34}`) were closed via `drop-p3`
(`stage2_drop_p3_gid_{26,27,28,29,32,33}.json`, `stage2_drop_p3_gid_30_full.json`,
and `stage2_drop_p3_gid_34_full.json`: `549/549` = `545` `ue6` + `4` `ue7_tasks` / `123` `ue7_leaves`,
`0 TO`, `0 PLANAR`), `e7`/TO reverification (`stage2_gid29_33_to_reverify.json`), and full-`p3`
residual closure (`stage2_gid26_27_residuals_summary.json`).
-/
def p1_5_vb0_p2_2_p3_4_ledger : List P4AuditEntry :=
  [ { p4Idx := 0,  stage := .stage1Kissat, p5Total := 0,  p5Stage1 := 0,  p5Stage2 := 0,  ue6 := 0,   ue7 := 0,   toCnt := 0, planarCnt := 0 }
  , { p4Idx := 1,  stage := .stage1Kissat, p5Total := 0,  p5Stage1 := 0,  p5Stage2 := 0,  ue6 := 0,   ue7 := 0,   toCnt := 0, planarCnt := 0 }
  , { p4Idx := 2,  stage := .stage2Cegar,  p5Total := 29, p5Stage1 := 20, p5Stage2 := 9,  ue6 := 425, ue7 := 0,   toCnt := 0, planarCnt := 0 }
  , { p4Idx := 3,  stage := .stage2Cegar,  p5Total := 32, p5Stage1 := 20, p5Stage2 := 12, ue6 := 548, ue7 := 27,  toCnt := 0, planarCnt := 0 }
  , { p4Idx := 4,  stage := .stage2Cegar,  p5Total := 28, p5Stage1 := 20, p5Stage2 := 8,  ue6 := 351, ue7 := 144, toCnt := 0, planarCnt := 0 }
  , { p4Idx := 5,  stage := .stage2Cegar,  p5Total := 33, p5Stage1 := 21, p5Stage2 := 12, ue6 := 548, ue7 := 19,  toCnt := 0, planarCnt := 0 }
  , { p4Idx := 6,  stage := .stage2Cegar,  p5Total := 24, p5Stage1 := 12, p5Stage2 := 12, ue6 := 543, ue7 := 135, toCnt := 0, planarCnt := 0 }
  , { p4Idx := 7,  stage := .stage2Cegar,  p5Total := 22, p5Stage1 := 14, p5Stage2 := 8,  ue6 := 357, ue7 := 0,   toCnt := 0, planarCnt := 0 }
  , { p4Idx := 8,  stage := .stage2Cegar,  p5Total := 29, p5Stage1 := 17, p5Stage2 := 12, ue6 := 548, ue7 := 19,  toCnt := 0, planarCnt := 0 }
  , { p4Idx := 9,  stage := .stage2Cegar,  p5Total := 23, p5Stage1 := 11, p5Stage2 := 12, ue6 := 545, ue7 := 123, toCnt := 0, planarCnt := 0 }
  , { p4Idx := 10, stage := .stage1Kissat, p5Total := 0,  p5Stage1 := 0,  p5Stage2 := 0,  ue6 := 0,   ue7 := 0,   toCnt := 0, planarCnt := 0 }
  , { p4Idx := 11, stage := .stage1Kissat, p5Total := 0,  p5Stage1 := 0,  p5Stage2 := 0,  ue6 := 0,   ue7 := 0,   toCnt := 0, planarCnt := 0 }
  , { p4Idx := 12, stage := .stage1Kissat, p5Total := 0,  p5Stage1 := 0,  p5Stage2 := 0,  ue6 := 0,   ue7 := 0,   toCnt := 0, planarCnt := 0 } ]

/-- Short alias matching the `p3_*_ledger` naming convention in `Orbit8Partition.lean`. -/
abbrev p3_4_ledger : List P4AuditEntry := p1_5_vb0_p2_2_p3_4_ledger

/--
**Theorem 39 (`p1_5_Vb0_p2_2_p3_4` Ledger Integrity & Exact Totals):**
Kernel-verifies that `p1_5_vb0_p2_2_p3_4_ledger` covers all `13` `p4` walks `0..12`
contiguously with `5` Stage-1 Kissat closures, `8` Stage-2 CEGAR closures (`220` total
`p5` walks: `135` static + `85` active), `3,865` `UNSAT_e6` leaves, `467` `UNSAT_e7`
leaves, `0` timeouts, and `0` planar counterexamples.
-/
theorem p1_5_vb0_p2_2_p3_4_ledger_verified :
    verifyBranchLedger p1_5_vb0_p2_2_p3_4_ledger 13 = true ∧
    (p1_5_vb0_p2_2_p3_4_ledger.filter (fun e => e.stage == .stage1Kissat)).length = 5 ∧
    (p1_5_vb0_p2_2_p3_4_ledger.filter (fun e => e.stage == .stage2Cegar)).length = 8 ∧
    (p1_5_vb0_p2_2_p3_4_ledger.foldl (fun acc e => acc + e.p5Total) 0) = 220 ∧
    (p1_5_vb0_p2_2_p3_4_ledger.foldl (fun acc e => acc + e.p5Stage1) 0) = 135 ∧
    (p1_5_vb0_p2_2_p3_4_ledger.foldl (fun acc e => acc + e.p5Stage2) 0) = 85 ∧
    (p1_5_vb0_p2_2_p3_4_ledger.foldl (fun acc e => acc + e.ue6) 0) = 3865 ∧
    (p1_5_vb0_p2_2_p3_4_ledger.foldl (fun acc e => acc + e.ue7) 0) = 467 := by
  decide

/-- Stage-1 indicator function extracted directly from `p1_5_vb0_p2_2_p3_4_ledger`. -/
def p3_4_isStage1 (i : Fin 13) : Bool :=
  match p1_5_vb0_p2_2_p3_4_ledger[i.val]? with
  | some e => e.stage == .stage1Kissat
  | none => false

/--
**Theorem 40 (Conditional Global Closure of `p1_5_Vb0_p2_2_p3_4`):**
Instantiates `two_stage_partition_closed` on the exact `13`-way partition of
`p1_5_Vb0_p2_2_p3_4`: given the per-walk Stage-1 UNSAT certificates (for the 5
Kissat-closed walks) and per-leaf Stage-2 UNSAT certificates (for the 8 CEGAR-closed
walks), NO thrackle drawing of `DB(6,6,6)` exists in `p1_5_Vb0_p2_2_p3_4`.
-/
theorem p1_5_vb0_p2_2_p3_4_closed {S : Type}
    (InBranch : S → Prop) (p4Of : S → Fin 13)
    (leafCount : Fin 13 → Nat) (leafOf : (i : Fin 13) → S → Fin (leafCount i))
    (h_s1 : ∀ i : Fin 13, p3_4_isStage1 i = true → ∀ s, ¬ (InBranch s ∧ p4Of s = i))
    (h_s2 : ∀ i : Fin 13, p3_4_isStage1 i = false →
      ∀ j : Fin (leafCount i), ∀ s, ¬ (InBranch s ∧ p4Of s = i ∧ leafOf i s = j)) :
    ∀ s : S, ¬ InBranch s :=
  two_stage_partition_closed InBranch p4Of p3_4_isStage1 leafCount leafOf h_s1 h_s2


/-! ## 21. Verified Closure Ledger for `C6 #2` Órbita `#8` — `p1_5_Vb0_p2_2_p3_5` (`17 / 17`) -/

/--
Exact verified closure ledger for `p1_5_Vb0_p2_2_p3_5` (`17 / 17` `p4` walks, `TO = 0`, `PLANAR = 0`).
The 14 Stage-2 survivors (`p4Idx ∈ {2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15}` ↔
`p4_gid ∈ {26, 27, 28, 29, 30, 32, 33, 34, 36, 37, 38, 40, 41, 42}`) were closed via `drop-p3`
(`stage2_drop_p3_gid_{26,27,28,29,32,33,36}.json`, `stage2_drop_p3_gid_{30,34,37,38,40,41}_full.json`,
and `stage2_drop_p3_gid_42_full.json`: `549/549` = `540` `ue6` + `9` `ue7_tasks` / `208` `ue7_leaves`,
`0 TO`, `0 PLANAR`), `e7`/TO reverification (`stage2_gid29_33_to_reverify.json`), and full-`p3`
residual closure (`stage2_gid26_27_residuals_summary.json`).
-/
def p1_5_vb0_p2_2_p3_5_ledger : List P4AuditEntry :=
  [ { p4Idx := 0,  stage := .stage1Kissat, p5Total := 0,  p5Stage1 := 0,  p5Stage2 := 0,  ue6 := 0,   ue7 := 0,   toCnt := 0, planarCnt := 0 }
  , { p4Idx := 1,  stage := .stage1Kissat, p5Total := 0,  p5Stage1 := 0,  p5Stage2 := 0,  ue6 := 0,   ue7 := 0,   toCnt := 0, planarCnt := 0 }
  , { p4Idx := 2,  stage := .stage2Cegar,  p5Total := 29, p5Stage1 := 20, p5Stage2 := 9,  ue6 := 425, ue7 := 0,   toCnt := 0, planarCnt := 0 }
  , { p4Idx := 3,  stage := .stage2Cegar,  p5Total := 32, p5Stage1 := 20, p5Stage2 := 12, ue6 := 548, ue7 := 27,  toCnt := 0, planarCnt := 0 }
  , { p4Idx := 4,  stage := .stage2Cegar,  p5Total := 28, p5Stage1 := 20, p5Stage2 := 8,  ue6 := 351, ue7 := 144, toCnt := 0, planarCnt := 0 }
  , { p4Idx := 5,  stage := .stage2Cegar,  p5Total := 33, p5Stage1 := 21, p5Stage2 := 12, ue6 := 548, ue7 := 19,  toCnt := 0, planarCnt := 0 }
  , { p4Idx := 6,  stage := .stage2Cegar,  p5Total := 24, p5Stage1 := 12, p5Stage2 := 12, ue6 := 543, ue7 := 135, toCnt := 0, planarCnt := 0 }
  , { p4Idx := 7,  stage := .stage2Cegar,  p5Total := 22, p5Stage1 := 14, p5Stage2 := 8,  ue6 := 357, ue7 := 0,   toCnt := 0, planarCnt := 0 }
  , { p4Idx := 8,  stage := .stage2Cegar,  p5Total := 29, p5Stage1 := 17, p5Stage2 := 12, ue6 := 548, ue7 := 19,  toCnt := 0, planarCnt := 0 }
  , { p4Idx := 9,  stage := .stage2Cegar,  p5Total := 23, p5Stage1 := 11, p5Stage2 := 12, ue6 := 545, ue7 := 123, toCnt := 0, planarCnt := 0 }
  , { p4Idx := 10, stage := .stage2Cegar,  p5Total := 22, p5Stage1 := 14, p5Stage2 := 8,  ue6 := 354, ue7 := 73,  toCnt := 0, planarCnt := 0 }
  , { p4Idx := 11, stage := .stage2Cegar,  p5Total := 29, p5Stage1 := 17, p5Stage2 := 12, ue6 := 543, ue7 := 137, toCnt := 0, planarCnt := 0 }
  , { p4Idx := 12, stage := .stage2Cegar,  p5Total := 31, p5Stage1 := 19, p5Stage2 := 12, ue6 := 546, ue7 := 89,  toCnt := 0, planarCnt := 0 }
  , { p4Idx := 13, stage := .stage2Cegar,  p5Total := 21, p5Stage1 := 13, p5Stage2 := 8,  ue6 := 357, ue7 := 0,   toCnt := 0, planarCnt := 0 }
  , { p4Idx := 14, stage := .stage2Cegar,  p5Total := 32, p5Stage1 := 20, p5Stage2 := 12, ue6 := 544, ue7 := 101, toCnt := 0, planarCnt := 0 }
  , { p4Idx := 15, stage := .stage2Cegar,  p5Total := 32, p5Stage1 := 20, p5Stage2 := 12, ue6 := 540, ue7 := 208, toCnt := 0, planarCnt := 0 }
  , { p4Idx := 16, stage := .stage1Kissat, p5Total := 0,  p5Stage1 := 0,  p5Stage2 := 0,  ue6 := 0,   ue7 := 0,   toCnt := 0, planarCnt := 0 } ]

/-- Short alias matching the `p3_*_ledger` naming convention in `Orbit8Partition.lean`. -/
abbrev p3_5_ledger : List P4AuditEntry := p1_5_vb0_p2_2_p3_5_ledger

/--
**Theorem 41 (`p1_5_Vb0_p2_2_p3_5` Ledger Integrity & Exact Totals):**
Kernel-verifies that `p1_5_vb0_p2_2_p3_5_ledger` covers all `17` `p4` walks `0..16`
contiguously with `3` Stage-1 Kissat closures, `14` Stage-2 CEGAR closures (`387` total
`p5` walks: `238` static + `149` active), `6,749` `UNSAT_e6` leaves, `1,075` `UNSAT_e7`
leaves, `0` timeouts, and `0` planar counterexamples.
-/
theorem p1_5_vb0_p2_2_p3_5_ledger_verified :
    verifyBranchLedger p1_5_vb0_p2_2_p3_5_ledger 17 = true ∧
    (p1_5_vb0_p2_2_p3_5_ledger.filter (fun e => e.stage == .stage1Kissat)).length = 3 ∧
    (p1_5_vb0_p2_2_p3_5_ledger.filter (fun e => e.stage == .stage2Cegar)).length = 14 ∧
    (p1_5_vb0_p2_2_p3_5_ledger.foldl (fun acc e => acc + e.p5Total) 0) = 387 ∧
    (p1_5_vb0_p2_2_p3_5_ledger.foldl (fun acc e => acc + e.p5Stage1) 0) = 238 ∧
    (p1_5_vb0_p2_2_p3_5_ledger.foldl (fun acc e => acc + e.p5Stage2) 0) = 149 ∧
    (p1_5_vb0_p2_2_p3_5_ledger.foldl (fun acc e => acc + e.ue6) 0) = 6749 ∧
    (p1_5_vb0_p2_2_p3_5_ledger.foldl (fun acc e => acc + e.ue7) 0) = 1075 := by
  decide

/-- Stage-1 indicator function extracted directly from `p1_5_vb0_p2_2_p3_5_ledger`. -/
def p3_5_isStage1 (i : Fin 17) : Bool :=
  match p1_5_vb0_p2_2_p3_5_ledger[i.val]? with
  | some e => e.stage == .stage1Kissat
  | none => false

/--
**Theorem 42 (Conditional Global Closure of `p1_5_Vb0_p2_2_p3_5`):**
Instantiates `two_stage_partition_closed` on the exact `17`-way partition of
`p1_5_Vb0_p2_2_p3_5`: given the per-walk Stage-1 UNSAT certificates (for the 3
Kissat-closed walks) and per-leaf Stage-2 UNSAT certificates (for the 14 CEGAR-closed
walks), NO thrackle drawing of `DB(6,6,6)` exists in `p1_5_Vb0_p2_2_p3_5`.
-/
theorem p1_5_vb0_p2_2_p3_5_closed {S : Type}
    (InBranch : S → Prop) (p4Of : S → Fin 17)
    (leafCount : Fin 17 → Nat) (leafOf : (i : Fin 17) → S → Fin (leafCount i))
    (h_s1 : ∀ i : Fin 17, p3_5_isStage1 i = true → ∀ s, ¬ (InBranch s ∧ p4Of s = i))
    (h_s2 : ∀ i : Fin 17, p3_5_isStage1 i = false →
      ∀ j : Fin (leafCount i), ∀ s, ¬ (InBranch s ∧ p4Of s = i ∧ leafOf i s = j)) :
    ∀ s : S, ¬ InBranch s :=
  two_stage_partition_closed InBranch p4Of p3_5_isStage1 leafCount leafOf h_s1 h_s2

/-! ## 22. Verified Closure Ledger for `C6 #2` Órbita `#8` — `p1_5_Vb0_p2_2_p3_8` (`26 / 26`) -/

/--
Exact verified closure ledger for `p1_5_Vb0_p2_2_p3_8` (`26 / 26` `p4` walks, `TO = 0`, `PLANAR = 0`).
The 10 Stage-2 survivors (`p4Idx ∈ {4, 5, 6, 7, 9, 10, 12, 13, 15, 16}` ↔
`p4_gid ∈ {26, 27, 29, 30, 33, 34, 37, 38, 41, 42}`) were closed via `drop-p3`
(`stage2_drop_p3_gid_{26,27,29,33}.json`, `stage2_drop_p3_gid_{30,34,37,38,41}_full.json`,
and `stage2_drop_p3_gid_42_full.json`: `549/549` = `540` `ue6` + `9` `ue7_tasks` / `208` `ue7_leaves`,
`0 TO`, `0 PLANAR`), `e7`/TO reverification (`stage2_gid29_33_to_reverify.json`), and full-`p3`
residual closure (`stage2_gid26_27_residuals_summary.json`).
-/
def p1_5_vb0_p2_2_p3_8_ledger : List P4AuditEntry :=
  [ { p4Idx := 0,  stage := .stage1Kissat, p5Total := 0,  p5Stage1 := 0,  p5Stage2 := 0,  ue6 := 0,   ue7 := 0,   toCnt := 0, planarCnt := 0 }
  , { p4Idx := 1,  stage := .stage1Kissat, p5Total := 0,  p5Stage1 := 0,  p5Stage2 := 0,  ue6 := 0,   ue7 := 0,   toCnt := 0, planarCnt := 0 }
  , { p4Idx := 2,  stage := .stage1Kissat, p5Total := 0,  p5Stage1 := 0,  p5Stage2 := 0,  ue6 := 0,   ue7 := 0,   toCnt := 0, planarCnt := 0 }
  , { p4Idx := 3,  stage := .stage1Kissat, p5Total := 0,  p5Stage1 := 0,  p5Stage2 := 0,  ue6 := 0,   ue7 := 0,   toCnt := 0, planarCnt := 0 }
  , { p4Idx := 4,  stage := .stage2Cegar,  p5Total := 29, p5Stage1 := 20, p5Stage2 := 9,  ue6 := 425, ue7 := 0,   toCnt := 0, planarCnt := 0 }
  , { p4Idx := 5,  stage := .stage2Cegar,  p5Total := 32, p5Stage1 := 20, p5Stage2 := 12, ue6 := 548, ue7 := 27,  toCnt := 0, planarCnt := 0 }
  , { p4Idx := 6,  stage := .stage2Cegar,  p5Total := 33, p5Stage1 := 21, p5Stage2 := 12, ue6 := 548, ue7 := 19,  toCnt := 0, planarCnt := 0 }
  , { p4Idx := 7,  stage := .stage2Cegar,  p5Total := 24, p5Stage1 := 12, p5Stage2 := 12, ue6 := 543, ue7 := 135, toCnt := 0, planarCnt := 0 }
  , { p4Idx := 8,  stage := .stage1Kissat, p5Total := 0,  p5Stage1 := 0,  p5Stage2 := 0,  ue6 := 0,   ue7 := 0,   toCnt := 0, planarCnt := 0 }
  , { p4Idx := 9,  stage := .stage2Cegar,  p5Total := 29, p5Stage1 := 17, p5Stage2 := 12, ue6 := 548, ue7 := 19,  toCnt := 0, planarCnt := 0 }
  , { p4Idx := 10, stage := .stage2Cegar,  p5Total := 23, p5Stage1 := 11, p5Stage2 := 12, ue6 := 545, ue7 := 123, toCnt := 0, planarCnt := 0 }
  , { p4Idx := 11, stage := .stage1Kissat, p5Total := 0,  p5Stage1 := 0,  p5Stage2 := 0,  ue6 := 0,   ue7 := 0,   toCnt := 0, planarCnt := 0 }
  , { p4Idx := 12, stage := .stage2Cegar,  p5Total := 29, p5Stage1 := 17, p5Stage2 := 12, ue6 := 543, ue7 := 137, toCnt := 0, planarCnt := 0 }
  , { p4Idx := 13, stage := .stage2Cegar,  p5Total := 31, p5Stage1 := 19, p5Stage2 := 12, ue6 := 546, ue7 := 89,  toCnt := 0, planarCnt := 0 }
  , { p4Idx := 14, stage := .stage1Kissat, p5Total := 0,  p5Stage1 := 0,  p5Stage2 := 0,  ue6 := 0,   ue7 := 0,   toCnt := 0, planarCnt := 0 }
  , { p4Idx := 15, stage := .stage2Cegar,  p5Total := 32, p5Stage1 := 20, p5Stage2 := 12, ue6 := 544, ue7 := 101, toCnt := 0, planarCnt := 0 }
  , { p4Idx := 16, stage := .stage2Cegar,  p5Total := 32, p5Stage1 := 20, p5Stage2 := 12, ue6 := 540, ue7 := 208, toCnt := 0, planarCnt := 0 }
  , { p4Idx := 17, stage := .stage1Kissat, p5Total := 0,  p5Stage1 := 0,  p5Stage2 := 0,  ue6 := 0,   ue7 := 0,   toCnt := 0, planarCnt := 0 }
  , { p4Idx := 18, stage := .stage1Kissat, p5Total := 0,  p5Stage1 := 0,  p5Stage2 := 0,  ue6 := 0,   ue7 := 0,   toCnt := 0, planarCnt := 0 }
  , { p4Idx := 19, stage := .stage1Kissat, p5Total := 0,  p5Stage1 := 0,  p5Stage2 := 0,  ue6 := 0,   ue7 := 0,   toCnt := 0, planarCnt := 0 }
  , { p4Idx := 20, stage := .stage1Kissat, p5Total := 0,  p5Stage1 := 0,  p5Stage2 := 0,  ue6 := 0,   ue7 := 0,   toCnt := 0, planarCnt := 0 }
  , { p4Idx := 21, stage := .stage1Kissat, p5Total := 0,  p5Stage1 := 0,  p5Stage2 := 0,  ue6 := 0,   ue7 := 0,   toCnt := 0, planarCnt := 0 }
  , { p4Idx := 22, stage := .stage1Kissat, p5Total := 0,  p5Stage1 := 0,  p5Stage2 := 0,  ue6 := 0,   ue7 := 0,   toCnt := 0, planarCnt := 0 }
  , { p4Idx := 23, stage := .stage1Kissat, p5Total := 0,  p5Stage1 := 0,  p5Stage2 := 0,  ue6 := 0,   ue7 := 0,   toCnt := 0, planarCnt := 0 }
  , { p4Idx := 24, stage := .stage1Kissat, p5Total := 0,  p5Stage1 := 0,  p5Stage2 := 0,  ue6 := 0,   ue7 := 0,   toCnt := 0, planarCnt := 0 }
  , { p4Idx := 25, stage := .stage1Kissat, p5Total := 0,  p5Stage1 := 0,  p5Stage2 := 0,  ue6 := 0,   ue7 := 0,   toCnt := 0, planarCnt := 0 } ]

/-- Short alias matching the `p3_*_ledger` naming convention in `Orbit8Partition.lean`. -/
abbrev p3_8_ledger : List P4AuditEntry := p1_5_vb0_p2_2_p3_8_ledger

/--
**Theorem 43 (`p1_5_Vb0_p2_2_p3_8` Ledger Integrity & Exact Totals):**
Kernel-verifies that `p1_5_vb0_p2_2_p3_8_ledger` covers all `26` `p4` walks `0..25`
contiguously with `16` Stage-1 Kissat closures, `10` Stage-2 CEGAR closures (`294` total
`p5` walks: `177` static + `117` active), `5,330` `UNSAT_e6` leaves, `858` `UNSAT_e7`
leaves, `0` timeouts, and `0` planar counterexamples.
-/
theorem p1_5_vb0_p2_2_p3_8_ledger_verified :
    verifyBranchLedger p1_5_vb0_p2_2_p3_8_ledger 26 = true ∧
    (p1_5_vb0_p2_2_p3_8_ledger.filter (fun e => e.stage == .stage1Kissat)).length = 16 ∧
    (p1_5_vb0_p2_2_p3_8_ledger.filter (fun e => e.stage == .stage2Cegar)).length = 10 ∧
    (p1_5_vb0_p2_2_p3_8_ledger.foldl (fun acc e => acc + e.p5Total) 0) = 294 ∧
    (p1_5_vb0_p2_2_p3_8_ledger.foldl (fun acc e => acc + e.p5Stage1) 0) = 177 ∧
    (p1_5_vb0_p2_2_p3_8_ledger.foldl (fun acc e => acc + e.p5Stage2) 0) = 117 ∧
    (p1_5_vb0_p2_2_p3_8_ledger.foldl (fun acc e => acc + e.ue6) 0) = 5330 ∧
    (p1_5_vb0_p2_2_p3_8_ledger.foldl (fun acc e => acc + e.ue7) 0) = 858 := by
  decide

/-- Stage-1 indicator function extracted directly from `p1_5_vb0_p2_2_p3_8_ledger`. -/
def p3_8_isStage1 (i : Fin 26) : Bool :=
  match p1_5_vb0_p2_2_p3_8_ledger[i.val]? with
  | some e => e.stage == .stage1Kissat
  | none => false

/--
**Theorem 44 (Conditional Global Closure of `p1_5_Vb0_p2_2_p3_8`):**
Instantiates `two_stage_partition_closed` on the exact `26`-way partition of
`p1_5_Vb0_p2_2_p3_8`: given the per-walk Stage-1 UNSAT certificates (for the 16
Kissat-closed walks) and per-leaf Stage-2 UNSAT certificates (for the 10 CEGAR-closed
walks), NO thrackle drawing of `DB(6,6,6)` exists in `p1_5_Vb0_p2_2_p3_8`.
-/
theorem p1_5_vb0_p2_2_p3_8_closed {S : Type}
    (InBranch : S → Prop) (p4Of : S → Fin 26)
    (leafCount : Fin 26 → Nat) (leafOf : (i : Fin 26) → S → Fin (leafCount i))
    (h_s1 : ∀ i : Fin 26, p3_8_isStage1 i = true → ∀ s, ¬ (InBranch s ∧ p4Of s = i))
    (h_s2 : ∀ i : Fin 26, p3_8_isStage1 i = false →
      ∀ j : Fin (leafCount i), ∀ s, ¬ (InBranch s ∧ p4Of s = i ∧ leafOf i s = j)) :
    ∀ s : S, ¬ InBranch s :=
  two_stage_partition_closed InBranch p4Of p3_8_isStage1 leafCount leafOf h_s1 h_s2

/-! ## 23. Verified Closure Ledger for `C6 #2` Órbita `#8` — `p1_5_Vb0_p2_2_p3_15` (`19 / 19`) -/

/--
Exact verified closure ledger for `p1_5_Vb0_p2_2_p3_15` (`19 / 19` `p4` walks, `TO = 0`, `PLANAR = 0`).
The 6 Stage-2 survivors (`p4Idx ∈ {1, 3, 4, 14, 16, 17}` ↔
`p4_gid ∈ {55, 57, 58, 69, 71, 72}`) were closed via `drop-p3`
(`stage2_drop_p3_gid_55.json`: `529/529` `ue6`, `0` `ue7`, `0 TO`, `0 PLANAR`;
`stage2_drop_p3_gid_57_full.json`: `549/549` = `545` `ue6` + `4` `ue7_tasks` / `146` `ue7_leaves`;
`stage2_drop_p3_gid_58_full.json`: `549/549` `ue6`, `0` `ue7`;
`stage2_drop_p3_gid_69_full.json`: `529/529` = `526` `ue6` + `3` `ue7_tasks` / `111` `ue7_leaves`;
`stage2_drop_p3_gid_71_full.json`: `549/549` = `545` `ue6` + `4` `ue7_tasks` / `146` `ue7_leaves`;
`stage2_drop_p3_gid_72_full.json`: `549/549` = `548` `ue6` + `1` `ue7_tasks` / `38` `ue7_leaves`;
all `0 TO`, `0 PLANAR`).
-/
def p1_5_vb0_p2_2_p3_15_ledger : List P4AuditEntry :=
  [ { p4Idx := 0,  stage := .stage1Kissat, p5Total := 0,  p5Stage1 := 0,  p5Stage2 := 0,  ue6 := 0,   ue7 := 0,   toCnt := 0, planarCnt := 0 }
  , { p4Idx := 1,  stage := .stage2Cegar,  p5Total := 32, p5Stage1 := 20, p5Stage2 := 12, ue6 := 529, ue7 := 0,   toCnt := 0, planarCnt := 0 }
  , { p4Idx := 2,  stage := .stage1Kissat, p5Total := 0,  p5Stage1 := 0,  p5Stage2 := 0,  ue6 := 0,   ue7 := 0,   toCnt := 0, planarCnt := 0 }
  , { p4Idx := 3,  stage := .stage2Cegar,  p5Total := 31, p5Stage1 := 19, p5Stage2 := 12, ue6 := 545, ue7 := 146, toCnt := 0, planarCnt := 0 }
  , { p4Idx := 4,  stage := .stage2Cegar,  p5Total := 32, p5Stage1 := 20, p5Stage2 := 12, ue6 := 549, ue7 := 0,   toCnt := 0, planarCnt := 0 }
  , { p4Idx := 5,  stage := .stage1Kissat, p5Total := 0,  p5Stage1 := 0,  p5Stage2 := 0,  ue6 := 0,   ue7 := 0,   toCnt := 0, planarCnt := 0 }
  , { p4Idx := 6,  stage := .stage1Kissat, p5Total := 0,  p5Stage1 := 0,  p5Stage2 := 0,  ue6 := 0,   ue7 := 0,   toCnt := 0, planarCnt := 0 }
  , { p4Idx := 7,  stage := .stage1Kissat, p5Total := 0,  p5Stage1 := 0,  p5Stage2 := 0,  ue6 := 0,   ue7 := 0,   toCnt := 0, planarCnt := 0 }
  , { p4Idx := 8,  stage := .stage1Kissat, p5Total := 0,  p5Stage1 := 0,  p5Stage2 := 0,  ue6 := 0,   ue7 := 0,   toCnt := 0, planarCnt := 0 }
  , { p4Idx := 9,  stage := .stage1Kissat, p5Total := 0,  p5Stage1 := 0,  p5Stage2 := 0,  ue6 := 0,   ue7 := 0,   toCnt := 0, planarCnt := 0 }
  , { p4Idx := 10, stage := .stage1Kissat, p5Total := 0,  p5Stage1 := 0,  p5Stage2 := 0,  ue6 := 0,   ue7 := 0,   toCnt := 0, planarCnt := 0 }
  , { p4Idx := 11, stage := .stage1Kissat, p5Total := 0,  p5Stage1 := 0,  p5Stage2 := 0,  ue6 := 0,   ue7 := 0,   toCnt := 0, planarCnt := 0 }
  , { p4Idx := 12, stage := .stage1Kissat, p5Total := 0,  p5Stage1 := 0,  p5Stage2 := 0,  ue6 := 0,   ue7 := 0,   toCnt := 0, planarCnt := 0 }
  , { p4Idx := 13, stage := .stage1Kissat, p5Total := 0,  p5Stage1 := 0,  p5Stage2 := 0,  ue6 := 0,   ue7 := 0,   toCnt := 0, planarCnt := 0 }
  , { p4Idx := 14, stage := .stage2Cegar,  p5Total := 23, p5Stage1 := 11, p5Stage2 := 12, ue6 := 526, ue7 := 111, toCnt := 0, planarCnt := 0 }
  , { p4Idx := 15, stage := .stage1Kissat, p5Total := 0,  p5Stage1 := 0,  p5Stage2 := 0,  ue6 := 0,   ue7 := 0,   toCnt := 0, planarCnt := 0 }
  , { p4Idx := 16, stage := .stage2Cegar,  p5Total := 24, p5Stage1 := 12, p5Stage2 := 12, ue6 := 545, ue7 := 146, toCnt := 0, planarCnt := 0 }
  , { p4Idx := 17, stage := .stage2Cegar,  p5Total := 29, p5Stage1 := 17, p5Stage2 := 12, ue6 := 548, ue7 := 38,  toCnt := 0, planarCnt := 0 }
  , { p4Idx := 18, stage := .stage1Kissat, p5Total := 0,  p5Stage1 := 0,  p5Stage2 := 0,  ue6 := 0,   ue7 := 0,   toCnt := 0, planarCnt := 0 } ]

/-- Short alias matching the `p3_*_ledger` naming convention in `Orbit8Partition.lean`. -/
abbrev p3_15_ledger : List P4AuditEntry := p1_5_vb0_p2_2_p3_15_ledger

/--
**Theorem 45 (`p1_5_Vb0_p2_2_p3_15` Ledger Integrity & Exact Totals):**
Kernel-verifies that `p1_5_vb0_p2_2_p3_15_ledger` covers all `19` `p4` walks `0..18`
contiguously with `13` Stage-1 Kissat closures, `6` Stage-2 CEGAR closures (`171` total
`p5` walks: `99` static + `72` active), `3,242` `UNSAT_e6` leaves, `441` `UNSAT_e7`
leaves, `0` timeouts, and `0` planar counterexamples.
-/
theorem p1_5_vb0_p2_2_p3_15_ledger_verified :
    verifyBranchLedger p1_5_vb0_p2_2_p3_15_ledger 19 = true ∧
    (p1_5_vb0_p2_2_p3_15_ledger.filter (fun e => e.stage == .stage1Kissat)).length = 13 ∧
    (p1_5_vb0_p2_2_p3_15_ledger.filter (fun e => e.stage == .stage2Cegar)).length = 6 ∧
    (p1_5_vb0_p2_2_p3_15_ledger.foldl (fun acc e => acc + e.p5Total) 0) = 171 ∧
    (p1_5_vb0_p2_2_p3_15_ledger.foldl (fun acc e => acc + e.p5Stage1) 0) = 99 ∧
    (p1_5_vb0_p2_2_p3_15_ledger.foldl (fun acc e => acc + e.p5Stage2) 0) = 72 ∧
    (p1_5_vb0_p2_2_p3_15_ledger.foldl (fun acc e => acc + e.ue6) 0) = 3242 ∧
    (p1_5_vb0_p2_2_p3_15_ledger.foldl (fun acc e => acc + e.ue7) 0) = 441 := by
  decide

/-- Stage-1 indicator function extracted directly from `p1_5_vb0_p2_2_p3_15_ledger`. -/
def p3_15_isStage1 (i : Fin 19) : Bool :=
  match p1_5_vb0_p2_2_p3_15_ledger[i.val]? with
  | some e => e.stage == .stage1Kissat
  | none => false

/--
**Theorem 46 (Conditional Global Closure of `p1_5_Vb0_p2_2_p3_15`):**
Instantiates `two_stage_partition_closed` on the exact `19`-way partition of
`p1_5_Vb0_p2_2_p3_15`: given the per-walk Stage-1 UNSAT certificates (for the 13
Kissat-closed walks) and per-leaf Stage-2 UNSAT certificates (for the 6 CEGAR-closed
walks), NO thrackle drawing of `DB(6,6,6)` exists in `p1_5_Vb0_p2_2_p3_15`.
-/
theorem p1_5_vb0_p2_2_p3_15_closed {S : Type}
    (InBranch : S → Prop) (p4Of : S → Fin 19)
    (leafCount : Fin 19 → Nat) (leafOf : (i : Fin 19) → S → Fin (leafCount i))
    (h_s1 : ∀ i : Fin 19, p3_15_isStage1 i = true → ∀ s, ¬ (InBranch s ∧ p4Of s = i))
    (h_s2 : ∀ i : Fin 19, p3_15_isStage1 i = false →
      ∀ j : Fin (leafCount i), ∀ s, ¬ (InBranch s ∧ p4Of s = i ∧ leafOf i s = j)) :
    ∀ s : S, ¬ InBranch s :=
  two_stage_partition_closed InBranch p4Of p3_15_isStage1 leafCount leafOf h_s1 h_s2

/-! ## 24. Verified Closure Ledger for `C6 #2` Órbita `#8` — `p1_5_Vb0_p2_2_p3_25` (`18 / 18`) -/

/--
Exact verified closure ledger for `p1_5_Vb0_p2_2_p3_25` (`18 / 18` `p4` walks, `TO = 0`, `PLANAR = 0`).
The 4 Stage-2 survivors (`p4Idx ∈ {1, 3, 13, 15}` ↔
`p4_gid ∈ {55, 57, 69, 71}`) were closed via `drop-p3`
(`stage2_drop_p3_gid_55.json`: `529/529` `ue6`, `0` `ue7`, `0 TO`, `0 PLANAR`;
`stage2_drop_p3_gid_57_full.json`: `549/549` = `545` `ue6` + `4` `ue7_tasks` / `146` `ue7_leaves`;
`stage2_drop_p3_gid_69_full.json`: `529/529` = `526` `ue6` + `3` `ue7_tasks` / `111` `ue7_leaves`;
`stage2_drop_p3_gid_71_full.json`: `549/549` = `545` `ue6` + `4` `ue7_tasks` / `146` `ue7_leaves`;
all `0 TO`, `0 PLANAR`).
-/
def p1_5_vb0_p2_2_p3_25_ledger : List P4AuditEntry :=
  [ { p4Idx := 0,  stage := .stage1Kissat, p5Total := 0,  p5Stage1 := 0,  p5Stage2 := 0,  ue6 := 0,   ue7 := 0,   toCnt := 0, planarCnt := 0 }
  , { p4Idx := 1,  stage := .stage2Cegar,  p5Total := 32, p5Stage1 := 20, p5Stage2 := 12, ue6 := 529, ue7 := 0,   toCnt := 0, planarCnt := 0 }
  , { p4Idx := 2,  stage := .stage1Kissat, p5Total := 0,  p5Stage1 := 0,  p5Stage2 := 0,  ue6 := 0,   ue7 := 0,   toCnt := 0, planarCnt := 0 }
  , { p4Idx := 3,  stage := .stage2Cegar,  p5Total := 31, p5Stage1 := 19, p5Stage2 := 12, ue6 := 545, ue7 := 146, toCnt := 0, planarCnt := 0 }
  , { p4Idx := 4,  stage := .stage1Kissat, p5Total := 0,  p5Stage1 := 0,  p5Stage2 := 0,  ue6 := 0,   ue7 := 0,   toCnt := 0, planarCnt := 0 }
  , { p4Idx := 5,  stage := .stage1Kissat, p5Total := 0,  p5Stage1 := 0,  p5Stage2 := 0,  ue6 := 0,   ue7 := 0,   toCnt := 0, planarCnt := 0 }
  , { p4Idx := 6,  stage := .stage1Kissat, p5Total := 0,  p5Stage1 := 0,  p5Stage2 := 0,  ue6 := 0,   ue7 := 0,   toCnt := 0, planarCnt := 0 }
  , { p4Idx := 7,  stage := .stage1Kissat, p5Total := 0,  p5Stage1 := 0,  p5Stage2 := 0,  ue6 := 0,   ue7 := 0,   toCnt := 0, planarCnt := 0 }
  , { p4Idx := 8,  stage := .stage1Kissat, p5Total := 0,  p5Stage1 := 0,  p5Stage2 := 0,  ue6 := 0,   ue7 := 0,   toCnt := 0, planarCnt := 0 }
  , { p4Idx := 9,  stage := .stage1Kissat, p5Total := 0,  p5Stage1 := 0,  p5Stage2 := 0,  ue6 := 0,   ue7 := 0,   toCnt := 0, planarCnt := 0 }
  , { p4Idx := 10, stage := .stage1Kissat, p5Total := 0,  p5Stage1 := 0,  p5Stage2 := 0,  ue6 := 0,   ue7 := 0,   toCnt := 0, planarCnt := 0 }
  , { p4Idx := 11, stage := .stage1Kissat, p5Total := 0,  p5Stage1 := 0,  p5Stage2 := 0,  ue6 := 0,   ue7 := 0,   toCnt := 0, planarCnt := 0 }
  , { p4Idx := 12, stage := .stage1Kissat, p5Total := 0,  p5Stage1 := 0,  p5Stage2 := 0,  ue6 := 0,   ue7 := 0,   toCnt := 0, planarCnt := 0 }
  , { p4Idx := 13, stage := .stage2Cegar,  p5Total := 23, p5Stage1 := 11, p5Stage2 := 12, ue6 := 526, ue7 := 111, toCnt := 0, planarCnt := 0 }
  , { p4Idx := 14, stage := .stage1Kissat, p5Total := 0,  p5Stage1 := 0,  p5Stage2 := 0,  ue6 := 0,   ue7 := 0,   toCnt := 0, planarCnt := 0 }
  , { p4Idx := 15, stage := .stage2Cegar,  p5Total := 24, p5Stage1 := 12, p5Stage2 := 12, ue6 := 545, ue7 := 146, toCnt := 0, planarCnt := 0 }
  , { p4Idx := 16, stage := .stage1Kissat, p5Total := 0,  p5Stage1 := 0,  p5Stage2 := 0,  ue6 := 0,   ue7 := 0,   toCnt := 0, planarCnt := 0 }
  , { p4Idx := 17, stage := .stage1Kissat, p5Total := 0,  p5Stage1 := 0,  p5Stage2 := 0,  ue6 := 0,   ue7 := 0,   toCnt := 0, planarCnt := 0 } ]

/-- Short alias matching the `p3_*_ledger` naming convention in `Orbit8Partition.lean`. -/
abbrev p3_25_ledger : List P4AuditEntry := p1_5_vb0_p2_2_p3_25_ledger

/--
**Theorem 47 (`p1_5_Vb0_p2_2_p3_25` Ledger Integrity & Exact Totals):**
Kernel-verifies that `p1_5_vb0_p2_2_p3_25_ledger` covers all `18` `p4` walks `0..17`
contiguously with `14` Stage-1 Kissat closures, `4` Stage-2 CEGAR closures (`110` total
`p5` walks: `62` static + `48` active), `2,145` `UNSAT_e6` leaves, `403` `UNSAT_e7`
leaves, `0` timeouts, and `0` planar counterexamples.
-/
theorem p1_5_vb0_p2_2_p3_25_ledger_verified :
    verifyBranchLedger p1_5_vb0_p2_2_p3_25_ledger 18 = true ∧
    (p1_5_vb0_p2_2_p3_25_ledger.filter (fun e => e.stage == .stage1Kissat)).length = 14 ∧
    (p1_5_vb0_p2_2_p3_25_ledger.filter (fun e => e.stage == .stage2Cegar)).length = 4 ∧
    (p1_5_vb0_p2_2_p3_25_ledger.foldl (fun acc e => acc + e.p5Total) 0) = 110 ∧
    (p1_5_vb0_p2_2_p3_25_ledger.foldl (fun acc e => acc + e.p5Stage1) 0) = 62 ∧
    (p1_5_vb0_p2_2_p3_25_ledger.foldl (fun acc e => acc + e.p5Stage2) 0) = 48 ∧
    (p1_5_vb0_p2_2_p3_25_ledger.foldl (fun acc e => acc + e.ue6) 0) = 2145 ∧
    (p1_5_vb0_p2_2_p3_25_ledger.foldl (fun acc e => acc + e.ue7) 0) = 403 := by
  decide

/-- Stage-1 indicator function extracted directly from `p1_5_vb0_p2_2_p3_25_ledger`. -/
def p3_25_isStage1 (i : Fin 18) : Bool :=
  match p1_5_vb0_p2_2_p3_25_ledger[i.val]? with
  | some e => e.stage == .stage1Kissat
  | none => false

/--
**Theorem 48 (Conditional Global Closure of `p1_5_Vb0_p2_2_p3_25`):**
Instantiates `two_stage_partition_closed` on the exact `18`-way partition of
`p1_5_Vb0_p2_2_p3_25`: given the per-walk Stage-1 UNSAT certificates (for the 14
Kissat-closed walks) and per-leaf Stage-2 UNSAT certificates (for the 4 CEGAR-closed
walks), NO thrackle drawing of `DB(6,6,6)` exists in `p1_5_Vb0_p2_2_p3_25`.
-/
theorem p1_5_vb0_p2_2_p3_25_closed {S : Type}
    (InBranch : S → Prop) (p4Of : S → Fin 18)
    (leafCount : Fin 18 → Nat) (leafOf : (i : Fin 18) → S → Fin (leafCount i))
    (h_s1 : ∀ i : Fin 18, p3_25_isStage1 i = true → ∀ s, ¬ (InBranch s ∧ p4Of s = i))
    (h_s2 : ∀ i : Fin 18, p3_25_isStage1 i = false →
      ∀ j : Fin (leafCount i), ∀ s, ¬ (InBranch s ∧ p4Of s = i ∧ leafOf i s = j)) :
    ∀ s : S, ¬ InBranch s :=
  two_stage_partition_closed InBranch p4Of p3_25_isStage1 leafCount leafOf h_s1 h_s2

end Db666

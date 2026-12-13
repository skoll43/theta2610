import Db666Verify.SatGraphBridge
import Db666Verify.CegarCutSoundness

/-!
# SubgraphMonotonicity: CNF Subset UNSAT Monotonicity & Disk/Sphere Subgraph Projection

Formally verifies two monotonicity principles used across the `DB(6,6,6)` global
thrackle refutation pipeline in pure Lean 4 core (`0 sorry`, `0` custom axioms,
`0 native_decide`, `0` warnings):

1. **CNF Unsatisfiability Monotonicity (`CnfSat`, `CnfUnsat`, `cnf_eval_mono`,
   `cnf_unsat_mono`, `cnf_unsat_via_projection`, `cnf_subset_lrat_unsat`)**:
   Connects directly to `Db666.CNF`, `Db666.CNF.eval`, `Db666.ClauseDB`, and
   `Db666.checkLratProof`: if `Φ_sub ⊆ Φ_full` and `CnfUnsat Φ_sub`, then
   `CnfUnsat Φ_full` (and likewise under any model-preserving assignment projection
   or kernel-verified LRAT refutation of `Φ_sub`).
2. **Disk/Sphere Subgraph Realizability Monotonicity (`subgraph_projection_unsat`,
   `drop_p3_unsat_implies_full_unsat`, `drop_p3_p4_unsat_implies_full_unsat`,
   `drop_p3_p4_cnf_lrat_closes_all_walks`)**:
   If deleting edge `p3` (or deleting both `p3` and `p4`) yields a subgraph that
   admits no planar thrackle drawing compatible with the projected constraints,
   then NO extension with ANY walk pair `(w3, w4)` admits a compatible planar
   thrackle drawing.
-/

namespace Db666

/-! ## 1. CNF Satisfiability & Subset UNSAT Monotonicity -/

/-- A CNF formula `Φ` is satisfiable iff some total Boolean assignment satisfies it. -/
def CnfSat (Φ : CNF) : Prop :=
  ∃ a : Assign, Φ.eval a = true

/-- A CNF formula `Φ` is unsatisfiable iff every total Boolean assignment falsifies it. -/
def CnfUnsat (Φ : CNF) : Prop :=
  ∀ a : Assign, Φ.eval a = false

/-- Exact equivalence between `CnfUnsat Φ` and `¬ CnfSat Φ`. -/
theorem cnfUnsat_iff_not_cnfSat (Φ : CNF) :
    CnfUnsat Φ ↔ ¬ CnfSat Φ := by
  unfold CnfUnsat CnfSat
  constructor
  · intro hunsat ⟨a, hsat⟩
    have hfalse := hunsat a
    rw [hsat] at hfalse
    exact Bool.noConfusion hfalse
  · intro hnot a
    cases h : Φ.eval a with
    | false => rfl
    | true => exact False.elim (hnot ⟨a, h⟩)

/--
If every clause of `Φ_sub` belongs to `Φ_full`, then any model `a` of `Φ_full`
is also a model of `Φ_sub`.
-/
theorem cnf_eval_mono (Φ_sub Φ_full : CNF)
    (hsub : ∀ c ∈ Φ_sub, c ∈ Φ_full)
    (a : Assign) (hfull : Φ_full.eval a = true) :
    Φ_sub.eval a = true := by
  simp only [CNF.eval, List.all_eq_true] at hfull ⊢
  intro c hc
  exact hfull c (hsub c hc)

/--
**Theorem 1 (CNF Subset UNSAT Monotonicity):**
If `Φ_sub ⊆ Φ_full` and `CnfUnsat Φ_sub`, then `CnfUnsat Φ_full`.
-/
theorem cnf_unsat_mono (Φ_sub Φ_full : CNF)
    (hsub : ∀ c ∈ Φ_sub, c ∈ Φ_full)
    (hunsat : CnfUnsat Φ_sub) :
    CnfUnsat Φ_full := by
  intro a
  cases hfull : Φ_full.eval a with
  | false => rfl
  | true =>
    have hsubTrue := cnf_eval_mono Φ_sub Φ_full hsub a hfull
    have hsubFalse := hunsat a
    rw [hsubTrue] at hsubFalse
    exact Bool.noConfusion hsubFalse

/-- Appending additional clauses on the right preserves `CnfUnsat`. -/
theorem cnf_append_left_unsat (Φ1 Φ2 : CNF) (hunsat : CnfUnsat Φ1) :
    CnfUnsat (Φ1 ++ Φ2) :=
  cnf_unsat_mono Φ1 (Φ1 ++ Φ2) (fun _ hc => List.mem_append_left Φ2 hc) hunsat

/-- Appending additional clauses on the left preserves `CnfUnsat`. -/
theorem cnf_append_right_unsat (Φ1 Φ2 : CNF) (hunsat : CnfUnsat Φ2) :
    CnfUnsat (Φ1 ++ Φ2) :=
  cnf_unsat_mono Φ2 (Φ1 ++ Φ2) (fun _ hc => List.mem_append_right Φ1 hc) hunsat

/--
**Theorem 2 (Projected CNF UNSAT Monotonicity):**
If an assignment projection `proj : Assign → Assign` maps every model of `Φ_full`
to a model of `Φ_sub` (e.g., forgetting walk variables for `p3`/`p4` or renaming
variables), and `CnfUnsat Φ_sub`, then `CnfUnsat Φ_full`.
-/
theorem cnf_unsat_via_projection (Φ_sub Φ_full : CNF)
    (proj : Assign → Assign)
    (hproj : ∀ a : Assign, Φ_full.eval a = true → Φ_sub.eval (proj a) = true)
    (hunsat : CnfUnsat Φ_sub) :
    CnfUnsat Φ_full := by
  intro a
  cases hfull : Φ_full.eval a with
  | false => rfl
  | true =>
    have hsubTrue := hproj a hfull
    have hsubFalse := hunsat (proj a)
    rw [hsubTrue] at hsubFalse
    exact Bool.noConfusion hsubFalse

/--
**Theorem 3 (LRAT-Backed CNF Subset Monotonicity):**
If `Φ_sub ⊆ Φ_full` and `clauseListToDB startId Φ_sub` has a kernel-verified LRAT
refutation `steps`, then `CnfUnsat Φ_full`.
-/
theorem cnf_subset_lrat_unsat (Φ_sub Φ_full : CNF)
    (startId : Nat) (steps : List LratStep)
    (hsub : ∀ c ∈ Φ_sub, c ∈ Φ_full)
    (hlrat : checkLratProof (clauseListToDB startId Φ_sub) steps = true) :
    CnfUnsat Φ_full := by
  apply cnf_unsat_mono Φ_sub Φ_full hsub
  intro a
  have hdb := checkLratProof_sound (clauseListToDB startId Φ_sub) steps hlrat a
  rw [dbEval_clauseListToDB_eq_cnfEval] at hdb
  exact hdb

/-! ## 2. Disk/Sphere Subgraph Monotonicity for Thrackle Realizability -/

/--
**Theorem 4 (Abstract Subgraph Projection Monotonicity):**
If every valid planar thrackle drawing `s : Full` projects via `project s : Sub`
to a valid planar thrackle drawing of a subgraph, and the subgraph admits no valid
planar thrackle drawing, then `Full` admits no valid planar thrackle drawing.
-/
theorem subgraph_projection_unsat {Full Sub : Type}
    (IsPlanarFull : Full → Prop)
    (IsPlanarSub : Sub → Prop)
    (project : Full → Sub)
    (h_proj : ∀ s : Full, IsPlanarFull s → IsPlanarSub (project s))
    (h_sub_unsat : ∀ t : Sub, ¬ IsPlanarSub t) :
    ∀ s : Full, ¬ IsPlanarFull s := by
  intro s hs
  exact h_sub_unsat (project s) (h_proj s hs)

/--
**Theorem 5 (`drop_p3` Subgraph Monotonicity):**
If the subgraph obtained by deleting edge `p3` (`dropP3 : Full → SubNoP3`) admits
no planar thrackle drawing compatible with the projected constraints, then NO
extension `s : Full` with ANY walk pair `(w3, w4) : W3 × W4` admits a compatible
planar thrackle drawing.
-/
theorem drop_p3_unsat_implies_full_unsat {Full SubNoP3 W3 W4 : Type}
    (IsPlanarThrackle : Full → Prop)
    (CompatFull : Full → Prop)
    (IsSubPlanarThrackle : SubNoP3 → Prop)
    (CompatSub : SubNoP3 → Prop)
    (walkOf : Full → W3 × W4)
    (dropP3 : Full → SubNoP3)
    (h_proj : ∀ s : Full, IsPlanarThrackle s → CompatFull s →
      IsSubPlanarThrackle (dropP3 s) ∧ CompatSub (dropP3 s))
    (h_sub_unsat : ∀ t : SubNoP3, ¬ (IsSubPlanarThrackle t ∧ CompatSub t)) :
    ∀ (w3 : W3) (w4 : W4) (s : Full),
      walkOf s = (w3, w4) → ¬ (IsPlanarThrackle s ∧ CompatFull s) := by
  intro _w3 _w4 s _hwalk ⟨hplanar, hcompat⟩
  exact h_sub_unsat (dropP3 s) (h_proj s hplanar hcompat)

/--
**Theorem 6 (`drop_p3_p4` Subgraph Monotonicity):**
If the subgraph obtained by deleting both edges `p3` and `p4`
(`dropP3P4 : Full → SubNoP3P4`) admits no planar thrackle drawing compatible with
the projected constraints, then NO extension `s : Full` with ANY walk pair
`(w3, w4) : W3 × W4` admits a compatible planar thrackle drawing.
-/
theorem drop_p3_p4_unsat_implies_full_unsat {Full SubNoP3P4 W3 W4 : Type}
    (IsPlanarThrackle : Full → Prop)
    (CompatFull : Full → Prop)
    (IsSubPlanarThrackle : SubNoP3P4 → Prop)
    (CompatSub : SubNoP3P4 → Prop)
    (walkOf : Full → W3 × W4)
    (dropP3P4 : Full → SubNoP3P4)
    (h_proj : ∀ s : Full, IsPlanarThrackle s → CompatFull s →
      IsSubPlanarThrackle (dropP3P4 s) ∧ CompatSub (dropP3P4 s))
    (h_sub_unsat : ∀ t : SubNoP3P4, ¬ (IsSubPlanarThrackle t ∧ CompatSub t)) :
    ∀ (w3 : W3) (w4 : W4) (s : Full),
      walkOf s = (w3, w4) → ¬ (IsPlanarThrackle s ∧ CompatFull s) := by
  intro _w3 _w4 s _hwalk ⟨hplanar, hcompat⟩
  exact h_sub_unsat (dropP3P4 s) (h_proj s hplanar hcompat)

/--
**Theorem 7 (End-to-End `drop_p3_p4` + Projected CNF + LRAT Closure into `ProofTree`):**
Combines `cnf_subset_lrat_unsat` with `drop_p3_p4_unsat_implies_full_unsat`:
if the projected subgraph without `(p3, p4)` encodes into `Φ_sub ⊆ Φ_full` and
`clauseListToDB startId Φ_sub` has a kernel-verified LRAT refutation, then every
walk extension `(w3, w4)` is refuted and the full branch closes as a `ProofTree`.
-/
theorem drop_p3_p4_cnf_lrat_closes_all_walks {Full SubNoP3P4 W3 W4 : Type}
    (IsPlanarThrackle : Full → Prop)
    (CompatFull : Full → Prop)
    (IsSubPlanarThrackle : SubNoP3P4 → Prop)
    (CompatSub : SubNoP3P4 → Prop)
    (walkOf : Full → W3 × W4)
    (dropP3P4 : Full → SubNoP3P4)
    (encodeSub : SubNoP3P4 → Assign)
    (Φ_sub Φ_full : CNF) (startId : Nat) (steps : List LratStep)
    (h_proj : ∀ s : Full, IsPlanarThrackle s → CompatFull s →
      IsSubPlanarThrackle (dropP3P4 s) ∧ CompatSub (dropP3P4 s))
    (h_enc_sub : ∀ t : SubNoP3P4, IsSubPlanarThrackle t → CompatSub t →
      Φ_full.eval (encodeSub t) = true)
    (h_sub_cnf : ∀ c ∈ Φ_sub, c ∈ Φ_full)
    (h_lrat : checkLratProof (clauseListToDB startId Φ_sub) steps = true) :
    (∀ (w3 : W3) (w4 : W4) (s : Full),
      walkOf s = (w3, w4) → ¬ (IsPlanarThrackle s ∧ CompatFull s)) ∧
    ProofTree (fun s : Full => IsPlanarThrackle s ∧ CompatFull s) := by
  have hFullCnfUnsat : CnfUnsat Φ_full :=
    cnf_subset_lrat_unsat Φ_sub Φ_full startId steps h_sub_cnf h_lrat
  have hSubUnsat : ∀ t : SubNoP3P4, ¬ (IsSubPlanarThrackle t ∧ CompatSub t) := by
    intro t ⟨hp, hc⟩
    have htrue := h_enc_sub t hp hc
    have hfalse := hFullCnfUnsat (encodeSub t)
    rw [htrue] at hfalse
    exact Bool.noConfusion hfalse
  refine ⟨drop_p3_p4_unsat_implies_full_unsat IsPlanarThrackle CompatFull
    IsSubPlanarThrackle CompatSub walkOf dropP3P4 h_proj hSubUnsat, ?_⟩
  exact ProofTree.leaf (fun s hs =>
    drop_p3_p4_unsat_implies_full_unsat IsPlanarThrackle CompatFull
      IsSubPlanarThrackle CompatSub walkOf dropP3P4 h_proj hSubUnsat
      (walkOf s).1 (walkOf s).2 s rfl hs)

end Db666

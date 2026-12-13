import Db666Verify.GlobalDb666CubeCover
import Db666Verify.LratVerifyFast

/-!
# Theta2610CubeCover293: Kernel-Verified 293-Leaf Partition & Global LRAT Composition

Formalizes the exact 293-leaf adaptive cube-and-conquer partition of $\Theta(2,6,10)$ `rot1`
from `theta2610_rot1_100pct_partition.json` (`Theta_2_6_10_rot1_with_T_cuts.cnf`,
`p cnf 103139 604230`) in pure Lean 4 core (`0 sorry`, `0` custom axioms, `0 native_decide`,
`0` warnings):

1. **Exact 293-Leaf Binary Decision Tree (`theta2610Tree293`)**:
   Every leaf carries its exact partition index and literal list.
2. **O(N) Kernel-Verified Completeness & Pairwise Disjointness**:
   - `theta2610_293_cubes_count`: `theta2610GlobalCubes293.length = 293`.
   - `theta2610_293_cubes_tautology_cover`: every assignment `a : Assign` satisfies
     at least one of the 293 cubes.
   - `theta2610_293_cubes_pairwise_disjoint`: no assignment satisfies two distinct cubes
     (all `42,778` pairs proved disjoint by structural induction on `CubeTree`).
3. **Global LRAT Composition (`theta2610_293_cubes_global_unsat_from_lrat`)**:
   Composes `theta2610_293_cubes_tautology_cover`, `checkLratProof_sound`, and
   `dbEval_append` to deduce `∀ a : Assign, dbEval a baseDB = false`.
-/

namespace Db666

/-- Base CNF variable count for `Theta_2_6_10_rot1_with_T_cuts.cnf` (`p cnf 103139 604230`). -/
def theta2610BaseCnfVars : Nat := 103139

/-- Base CNF clause count (`484,781` base + `119,449` universal `(T)` cuts). -/
def theta2610BaseCnfClauses : Nat := 604230

/-- Binary decision tree over propositional variables whose leaves are cube literal lists. -/
inductive CubeTree where
  | leaf (idx : Nat) (lits : List Lit)
  | split (v : Nat) (pos neg : CubeTree)
  deriving Repr

/-- Collect all leaf cube literal lists in tree order. -/
def CubeTree.leaves : CubeTree → List (List Lit)
  | .leaf _ lits => [lits]
  | .split _ pos neg => pos.leaves ++ neg.leaves

/-- Every literal accumulated along the path from the root must appear in the leaf's cube,
    and every leaf cube must only contain literals consistent with the root-to-leaf path. -/
def CubeTree.wellFormedAux (path : List Lit) : CubeTree → Bool
  | .leaf _ lits => path.all (fun p => lits.any (fun q => p == q))
  | .split v pos neg =>
    pos.wellFormedAux (posLit v :: path) && neg.wellFormedAux (negLit v :: path)

def CubeTree.wellFormed (t : CubeTree) : Bool := t.wellFormedAux []

private theorem lit_mem_of_any_eq {p : Lit} {lits : List Lit}
    (h : lits.any (fun q => p == q) = true) : p ∈ lits := by
  induction lits with
  | nil => simp at h
  | cons x xs ih =>
    simp only [List.any_cons, Bool.or_eq_true, beq_iff_eq] at h
    rcases h with rfl | hxs
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem x (ih hxs)

private theorem cubeSat_of_subset (a : Assign) {c1 c2 : List Lit}
    (hsub : ∀ l ∈ c1, l ∈ c2) (h2 : cubeSat a c2 = true) : cubeSat a c1 = true := by
  simp only [cubeSat, List.all_eq_true] at h2 ⊢
  intro l hl
  exact h2 l (hsub l hl)

/-- Every leaf in a well-formed `CubeTree` contains all path literals from the root. -/
theorem CubeTree.wellFormed_path_mem (t : CubeTree) (path : List Lit)
    (hwf : t.wellFormedAux path = true) :
    ∀ c ∈ t.leaves, ∀ l ∈ path, l ∈ c := by
  induction t generalizing path with
  | leaf idx lits =>
    intro c hc l hl
    simp only [CubeTree.leaves, List.mem_singleton] at hc
    subst hc
    simp only [CubeTree.wellFormedAux, List.all_eq_true] at hwf
    exact lit_mem_of_any_eq (hwf l hl)
  | split v pos neg ihp ihn =>
    simp only [CubeTree.wellFormedAux, Bool.and_eq_true] at hwf
    intro c hc l hl
    simp only [CubeTree.leaves, List.mem_append] at hc
    rcases hc with hp | hn
    · exact ihp (posLit v :: path) hwf.1 c hp l (List.mem_cons_of_mem _ hl)
    · exact ihn (negLit v :: path) hwf.2 c hn l (List.mem_cons_of_mem _ hl)

/-- **Exact Tautology Cover**: if `t` is well-formed and every leaf cube is a subset of
    its root-to-leaf path, then every assignment `a : Assign` satisfies some leaf cube. -/
def CubeTree.exactPathAux (path : List Lit) : CubeTree → Bool
  | .leaf _ lits =>
    path.all (fun p => lits.any (fun q => p == q)) &&
    lits.all (fun q => path.any (fun p => q == p))
  | .split v pos neg =>
    pos.exactPathAux (posLit v :: path) && neg.exactPathAux (negLit v :: path)

theorem CubeTree.covers_aux (t : CubeTree) (path : List Lit) (a : Assign)
    (hex : t.exactPathAux path = true) (hpath : cubeSat a path = true) :
    ∃ c ∈ t.leaves, cubeSat a c = true := by
  induction t generalizing path with
  | leaf idx lits =>
    refine ⟨lits, by simp [CubeTree.leaves], ?_⟩
    simp only [CubeTree.exactPathAux, Bool.and_eq_true, List.all_eq_true] at hex
    exact cubeSat_of_subset a (fun q hq => lit_mem_of_any_eq (hex.2 q hq)) hpath
  | split v pos neg ihp ihn =>
    simp only [CubeTree.exactPathAux, Bool.and_eq_true] at hex
    cases hv : a v with
    | true =>
      have hp : cubeSat a (posLit v :: path) = true := by
        simp only [cubeSat, List.all_cons, Lit.eval, posLit, hv, beq_self_eq_true, Bool.true_and]
        exact hpath
      obtain ⟨c, hc, hsat⟩ := ihp (posLit v :: path) hex.1 hp
      exact ⟨c, by simp [CubeTree.leaves, hc], hsat⟩
    | false =>
      have hn : cubeSat a (negLit v :: path) = true := by
        simp only [cubeSat, List.all_cons, Lit.eval, negLit, hv, beq_self_eq_true, Bool.true_and]
        exact hpath
      obtain ⟨c, hc, hsat⟩ := ihn (negLit v :: path) hex.2 hn
      exact ⟨c, by simp [CubeTree.leaves, hc], hsat⟩

theorem CubeTree.covers (t : CubeTree) (hex : t.exactPathAux [] = true) (a : Assign) :
    ∃ c ∈ t.leaves, cubeSat a c = true :=
  t.covers_aux [] a hex rfl

private theorem CubeTree.exactPath_imp_wellFormed (t : CubeTree) (path : List Lit)
    (hex : t.exactPathAux path = true) : t.wellFormedAux path = true := by
  induction t generalizing path with
  | leaf idx lits =>
    simp only [CubeTree.exactPathAux, Bool.and_eq_true] at hex
    exact hex.1
  | split v pos neg ihp ihn =>
    simp only [CubeTree.exactPathAux, CubeTree.wellFormedAux, Bool.and_eq_true] at hex ⊢
    exact ⟨ihp _ hex.1, ihn _ hex.2⟩

private theorem cubeSat_mem_true (a : Assign) {c : List Lit} {l : Lit}
    (hsat : cubeSat a c = true) (hmem : l ∈ c) : Lit.eval a l = true := by
  simp only [cubeSat, List.all_eq_true] at hsat
  exact hsat l hmem

/-- **Pairwise Disjointness by Structural Induction**: distinct leaves of any well-formed
    `CubeTree` are separated by at least one complementary split literal `(v, ¬v)`. -/
theorem CubeTree.pairwise_disjoint (t : CubeTree) (path : List Lit)
    (hwf : t.wellFormedAux path = true) :
    ∀ (i j : Nat) (hi : i < t.leaves.length) (hj : j < t.leaves.length),
      i ≠ j → ∀ a : Assign, ¬ (cubeSat a t.leaves[i] = true ∧ cubeSat a t.leaves[j] = true) := by
  induction t generalizing path with
  | leaf idx lits =>
    intro i j hi hj hne
    simp only [CubeTree.leaves, List.length_singleton] at hi hj
    omega
  | split v pos neg ihp ihn =>
    simp only [CubeTree.wellFormedAux, Bool.and_eq_true] at hwf
    intro i j hi hj hne a ⟨hsi, hsj⟩
    simp only [CubeTree.leaves, List.length_append] at hi hj
    by_cases hip : i < pos.leaves.length
    · by_cases hjp : j < pos.leaves.length
      · simp only [CubeTree.leaves, List.getElem_append_left hip, List.getElem_append_left hjp] at hsi hsj
        exact ihp (posLit v :: path) hwf.1 i j hip hjp hne a ⟨hsi, hsj⟩
      · have hjn : j - pos.leaves.length < neg.leaves.length := by omega
        simp only [CubeTree.leaves, List.getElem_append_left hip, List.getElem_append_right (Nat.le_of_not_lt hjp)] at hsi hsj
        have hmemP : posLit v ∈ pos.leaves[i] :=
          pos.wellFormed_path_mem (posLit v :: path) hwf.1 _ (List.getElem_mem hip) _ List.mem_cons_self
        have hmemN : negLit v ∈ neg.leaves[j - pos.leaves.length] :=
          neg.wellFormed_path_mem (negLit v :: path) hwf.2 _ (List.getElem_mem hjn) _ List.mem_cons_self
        have hp := cubeSat_mem_true a hsi hmemP
        have hn := cubeSat_mem_true a hsj hmemN
        simp [Lit.eval, posLit, negLit] at hp hn
        rw [hp] at hn; cases hn
    · by_cases hjp : j < pos.leaves.length
      · have hin : i - pos.leaves.length < neg.leaves.length := by omega
        simp only [CubeTree.leaves, List.getElem_append_right (Nat.le_of_not_lt hip), List.getElem_append_left hjp] at hsi hsj
        have hmemN : negLit v ∈ neg.leaves[i - pos.leaves.length] :=
          neg.wellFormed_path_mem (negLit v :: path) hwf.2 _ (List.getElem_mem hin) _ List.mem_cons_self
        have hmemP : posLit v ∈ pos.leaves[j] :=
          pos.wellFormed_path_mem (posLit v :: path) hwf.1 _ (List.getElem_mem hjp) _ List.mem_cons_self
        have hn := cubeSat_mem_true a hsi hmemN
        have hp := cubeSat_mem_true a hsj hmemP
        simp [Lit.eval, posLit, negLit] at hp hn
        rw [hp] at hn; cases hn
      · have hin : i - pos.leaves.length < neg.leaves.length := by omega
        have hjn : j - pos.leaves.length < neg.leaves.length := by omega
        simp only [CubeTree.leaves, List.getElem_append_right (Nat.le_of_not_lt hip), List.getElem_append_right (Nat.le_of_not_lt hjp)] at hsi hsj
        exact ihn (negLit v :: path) hwf.2 (i - pos.leaves.length) (j - pos.leaves.length) hin hjn (by omega) a ⟨hsi, hsj⟩

/-- Exact 293-leaf binary decision tree for $\Theta(2,6,10)$ `rot1`. -/
def theta2610Tree293 : CubeTree :=
  .split 19
    (
      .split 5
        (
          .split 87
            (
              .split 86
                (
                  .split 1917
                    (
                      .leaf 2 [posLit 19, posLit 87, posLit 1917, posLit 5, posLit 86]
                    )
                    (
                      .leaf 42 [posLit 19, posLit 87, negLit 1917, posLit 5, posLit 86]
                    )
                )
                (
                  .split 96
                    (
                      .split 1917
                        (
                          .split 14
                            (
                              .split 15
                                (
                                  .split 28
                                    (
                                      .split 6
                                        (
                                          .split 16
                                            (
                                              .leaf 16 [posLit 19, posLit 87, posLit 1917, posLit 5, negLit 86, posLit 96, posLit 15, posLit 14, posLit 28, posLit 6, posLit 16]
                                            )
                                            (
                                              .leaf 15 [posLit 19, posLit 87, posLit 1917, posLit 5, negLit 86, posLit 96, posLit 15, posLit 14, posLit 28, posLit 6, negLit 16]
                                            )
                                        )
                                        (
                                          .split 21
                                            (
                                              .leaf 35 [posLit 19, posLit 87, posLit 1917, posLit 5, negLit 86, posLit 96, posLit 15, posLit 14, posLit 28, negLit 6, posLit 21]
                                            )
                                            (
                                              .split 16
                                                (
                                                  .leaf 39 [posLit 19, posLit 87, posLit 1917, posLit 5, negLit 86, posLit 96, posLit 15, posLit 14, posLit 28, negLit 6, negLit 21, posLit 16]
                                                )
                                                (
                                                  .split 45
                                                    (
                                                      .leaf 38 [posLit 19, posLit 87, posLit 1917, posLit 5, negLit 86, posLit 96, posLit 15, posLit 14, posLit 28, negLit 6, negLit 21, negLit 16, posLit 45]
                                                    )
                                                    (
                                                      .split 29
                                                        (
                                                          .leaf 36 [posLit 19, posLit 87, posLit 1917, posLit 5, negLit 86, posLit 96, posLit 15, posLit 14, posLit 28, negLit 6, negLit 21, negLit 16, negLit 45, posLit 29]
                                                        )
                                                        (
                                                          .leaf 37 [posLit 19, posLit 87, posLit 1917, posLit 5, negLit 86, posLit 96, posLit 15, posLit 14, posLit 28, negLit 6, negLit 21, negLit 16, negLit 45, negLit 29]
                                                        )
                                                    )
                                                )
                                            )
                                        )
                                    )
                                    (
                                      .leaf 40 [posLit 19, posLit 87, posLit 1917, posLit 5, negLit 86, posLit 96, posLit 15, posLit 14, negLit 28]
                                    )
                                )
                                (
                                  .split 20
                                    (
                                      .leaf 12 [posLit 19, posLit 87, posLit 1917, posLit 5, negLit 86, posLit 96, negLit 15, posLit 14, posLit 20]
                                    )
                                    (
                                      .split 45
                                        (
                                          .leaf 11 [posLit 19, posLit 87, posLit 1917, posLit 5, negLit 86, posLit 96, negLit 15, posLit 14, negLit 20, posLit 45]
                                        )
                                        (
                                          .split 67
                                            (
                                              .leaf 10 [posLit 19, posLit 87, posLit 1917, posLit 5, negLit 86, posLit 96, negLit 15, posLit 14, negLit 20, negLit 45, posLit 67]
                                            )
                                            (
                                              .leaf 9 [posLit 19, posLit 87, posLit 1917, posLit 5, negLit 86, posLit 96, negLit 15, posLit 14, negLit 20, negLit 45, negLit 67]
                                            )
                                        )
                                    )
                                )
                            )
                            (
                              .split 15
                                (
                                  .leaf 14 [posLit 19, posLit 87, posLit 1917, posLit 5, negLit 86, posLit 96, posLit 15, negLit 14]
                                )
                                (
                                  .leaf 13 [posLit 19, posLit 87, posLit 1917, posLit 5, negLit 86, posLit 96, negLit 15, negLit 14]
                                )
                            )
                        )
                        (
                          .split 28
                            (
                              .split 14
                                (
                                  .split 13
                                    (
                                      .split 15
                                        (
                                          .leaf 289 [posLit 19, posLit 87, negLit 1917, posLit 5, negLit 86, posLit 96, posLit 28, posLit 14, posLit 15, posLit 13]
                                        )
                                        (
                                          .leaf 291 [posLit 19, posLit 87, negLit 1917, posLit 5, negLit 86, posLit 96, posLit 28, posLit 14, negLit 15, posLit 13]
                                        )
                                    )
                                    (
                                      .split 15
                                        (
                                          .split 20
                                            (
                                              .split 4
                                                (
                                                  .leaf 141 [posLit 19, posLit 87, negLit 1917, posLit 5, negLit 86, posLit 96, posLit 28, posLit 14, posLit 15, negLit 13, posLit 20, posLit 4]
                                                )
                                                (
                                                  .split 6
                                                    (
                                                      .leaf 145 [posLit 19, posLit 87, negLit 1917, posLit 5, negLit 86, posLit 96, posLit 28, posLit 14, posLit 15, negLit 13, posLit 20, negLit 4, posLit 6]
                                                    )
                                                    (
                                                      .leaf 146 [posLit 19, posLit 87, negLit 1917, posLit 5, negLit 86, posLit 96, posLit 28, posLit 14, posLit 15, negLit 13, posLit 20, negLit 4, negLit 6]
                                                    )
                                                )
                                            )
                                            (
                                              .leaf 290 [posLit 19, posLit 87, negLit 1917, posLit 5, negLit 86, posLit 96, posLit 28, posLit 14, posLit 15, negLit 13, negLit 20]
                                            )
                                        )
                                        (
                                          .split 4
                                            (
                                              .split 20
                                                (
                                                  .leaf 142 [posLit 19, posLit 87, negLit 1917, posLit 5, negLit 86, posLit 96, posLit 28, posLit 14, negLit 15, negLit 13, posLit 20, posLit 4]
                                                )
                                                (
                                                  .leaf 144 [posLit 19, posLit 87, negLit 1917, posLit 5, negLit 86, posLit 96, posLit 28, posLit 14, negLit 15, negLit 13, negLit 20, posLit 4]
                                                )
                                            )
                                            (
                                              .split 20
                                                (
                                                  .leaf 143 [posLit 19, posLit 87, negLit 1917, posLit 5, negLit 86, posLit 96, posLit 28, posLit 14, negLit 15, negLit 13, posLit 20, negLit 4]
                                                )
                                                (
                                                  .split 6
                                                    (
                                                      .leaf 147 [posLit 19, posLit 87, negLit 1917, posLit 5, negLit 86, posLit 96, posLit 28, posLit 14, negLit 15, negLit 13, negLit 20, negLit 4, posLit 6]
                                                    )
                                                    (
                                                      .split 67
                                                        (
                                                          .split 132
                                                            (
                                                              .split 102
                                                                (
                                                                  .leaf 154 [posLit 19, posLit 87, negLit 1917, posLit 5, negLit 86, posLit 96, posLit 28, posLit 14, negLit 15, negLit 13, negLit 20, negLit 4, negLit 6, posLit 67, posLit 132, posLit 102]
                                                                )
                                                                (
                                                                  .leaf 153 [posLit 19, posLit 87, negLit 1917, posLit 5, negLit 86, posLit 96, posLit 28, posLit 14, negLit 15, negLit 13, negLit 20, negLit 4, negLit 6, posLit 67, posLit 132, negLit 102]
                                                                )
                                                            )
                                                            (
                                                              .leaf 150 [posLit 19, posLit 87, negLit 1917, posLit 5, negLit 86, posLit 96, posLit 28, posLit 14, negLit 15, negLit 13, negLit 20, negLit 4, negLit 6, posLit 67, negLit 132]
                                                            )
                                                        )
                                                        (
                                                          .leaf 148 [posLit 19, posLit 87, negLit 1917, posLit 5, negLit 86, posLit 96, posLit 28, posLit 14, negLit 15, negLit 13, negLit 20, negLit 4, negLit 6, negLit 67]
                                                        )
                                                    )
                                                )
                                            )
                                        )
                                    )
                                )
                                (
                                  .leaf 82 [posLit 19, posLit 87, negLit 1917, posLit 5, negLit 86, posLit 96, posLit 28, negLit 14]
                                )
                            )
                            (
                              .leaf 79 [posLit 19, posLit 87, negLit 1917, posLit 5, negLit 86, posLit 96, negLit 28]
                            )
                        )
                    )
                    (
                      .split 14
                        (
                          .split 13
                            (
                              .split 1917
                                (
                                  .leaf 8 [posLit 19, posLit 87, posLit 1917, posLit 5, negLit 86, negLit 96, posLit 14, posLit 13]
                                )
                                (
                                  .split 15
                                    (
                                      .leaf 84 [posLit 19, posLit 87, negLit 1917, posLit 5, negLit 86, negLit 96, posLit 14, posLit 13, posLit 15]
                                    )
                                    (
                                      .split 20
                                        (
                                          .split 67
                                            (
                                              .leaf 292 [posLit 19, posLit 87, negLit 1917, posLit 5, negLit 86, negLit 96, posLit 14, posLit 13, negLit 15, posLit 67, posLit 20]
                                            )
                                            (
                                              .leaf 73 [posLit 19, posLit 87, negLit 1917, posLit 5, negLit 86, negLit 96, posLit 14, posLit 13, negLit 15, negLit 67, posLit 20]
                                            )
                                        )
                                        (
                                          .split 67
                                            (
                                              .split 132
                                                (
                                                  .leaf 140 [posLit 19, posLit 87, negLit 1917, posLit 5, negLit 86, negLit 96, posLit 14, posLit 13, negLit 15, posLit 67, negLit 20, posLit 132]
                                                )
                                                (
                                                  .split 102
                                                    (
                                                      .leaf 74 [posLit 19, posLit 87, negLit 1917, posLit 5, negLit 86, negLit 96, posLit 14, posLit 13, negLit 15, posLit 67, negLit 20, negLit 132, posLit 102]
                                                    )
                                                    (
                                                      .split 39
                                                        (
                                                          .leaf 75 [posLit 19, posLit 87, negLit 1917, posLit 5, negLit 86, negLit 96, posLit 14, posLit 13, negLit 15, posLit 67, negLit 20, negLit 132, negLit 102, posLit 39]
                                                        )
                                                        (
                                                          .split 45
                                                            (
                                                              .leaf 149 [posLit 19, posLit 87, negLit 1917, posLit 5, negLit 86, negLit 96, posLit 14, posLit 13, negLit 15, posLit 67, negLit 20, negLit 132, negLit 102, negLit 39, posLit 45]
                                                            )
                                                            (
                                                              .split 29
                                                                (
                                                                  .leaf 151 [posLit 19, posLit 87, negLit 1917, posLit 5, negLit 86, negLit 96, posLit 14, posLit 13, negLit 15, posLit 67, negLit 20, negLit 132, negLit 102, negLit 39, negLit 45, posLit 29]
                                                                )
                                                                (
                                                                  .leaf 152 [posLit 19, posLit 87, negLit 1917, posLit 5, negLit 86, negLit 96, posLit 14, posLit 13, negLit 15, posLit 67, negLit 20, negLit 132, negLit 102, negLit 39, negLit 45, negLit 29]
                                                                )
                                                            )
                                                        )
                                                    )
                                                )
                                            )
                                            (
                                              .split 132
                                                (
                                                  .leaf 72 [posLit 19, posLit 87, negLit 1917, posLit 5, negLit 86, negLit 96, posLit 14, posLit 13, negLit 15, negLit 67, negLit 20, posLit 132]
                                                )
                                                (
                                                  .leaf 71 [posLit 19, posLit 87, negLit 1917, posLit 5, negLit 86, negLit 96, posLit 14, posLit 13, negLit 15, negLit 67, negLit 20, negLit 132]
                                                )
                                            )
                                        )
                                    )
                                )
                            )
                            (
                              .split 15
                                (
                                  .split 1917
                                    (
                                      .leaf 7 [posLit 19, posLit 87, posLit 1917, posLit 5, negLit 86, negLit 96, posLit 14, negLit 13, posLit 15]
                                    )
                                    (
                                      .split 67
                                        (
                                          .split 16
                                            (
                                              .split 6
                                                (
                                                  .leaf 50 [posLit 19, posLit 87, negLit 1917, posLit 5, negLit 86, negLit 96, posLit 14, negLit 13, posLit 15, posLit 67, posLit 16, posLit 6]
                                                )
                                                (
                                                  .split 21
                                                    (
                                                      .leaf 51 [posLit 19, posLit 87, negLit 1917, posLit 5, negLit 86, negLit 96, posLit 14, negLit 13, posLit 15, posLit 67, posLit 16, negLit 6, posLit 21]
                                                    )
                                                    (
                                                      .leaf 52 [posLit 19, posLit 87, negLit 1917, posLit 5, negLit 86, negLit 96, posLit 14, negLit 13, posLit 15, posLit 67, posLit 16, negLit 6, negLit 21]
                                                    )
                                                )
                                            )
                                            (
                                              .leaf 49 [posLit 19, posLit 87, negLit 1917, posLit 5, negLit 86, negLit 96, posLit 14, negLit 13, posLit 15, posLit 67, negLit 16]
                                            )
                                        )
                                        (
                                          .leaf 48 [posLit 19, posLit 87, negLit 1917, posLit 5, negLit 86, negLit 96, posLit 14, negLit 13, posLit 15, negLit 67]
                                        )
                                    )
                                )
                                (
                                  .split 20
                                    (
                                      .split 1917
                                        (
                                          .leaf 6 [posLit 19, posLit 87, posLit 1917, posLit 5, negLit 86, negLit 96, posLit 14, negLit 13, negLit 15, posLit 20]
                                        )
                                        (
                                          .leaf 47 [posLit 19, posLit 87, negLit 1917, posLit 5, negLit 86, negLit 96, posLit 14, negLit 13, negLit 15, posLit 20]
                                        )
                                    )
                                    (
                                      .split 1917
                                        (
                                          .leaf 5 [posLit 19, posLit 87, posLit 1917, posLit 5, negLit 86, negLit 96, posLit 14, negLit 13, negLit 15, negLit 20]
                                        )
                                        (
                                          .split 67
                                            (
                                              .leaf 46 [posLit 19, posLit 87, negLit 1917, posLit 5, negLit 86, negLit 96, posLit 14, negLit 13, negLit 15, negLit 20, posLit 67]
                                            )
                                            (
                                              .leaf 45 [posLit 19, posLit 87, negLit 1917, posLit 5, negLit 86, negLit 96, posLit 14, negLit 13, negLit 15, negLit 20, negLit 67]
                                            )
                                        )
                                    )
                                )
                            )
                        )
                        (
                          .split 1917
                            (
                              .split 20
                                (
                                  .leaf 4 [posLit 19, posLit 87, posLit 1917, posLit 5, negLit 86, negLit 96, negLit 14, posLit 20]
                                )
                                (
                                  .leaf 3 [posLit 19, posLit 87, posLit 1917, posLit 5, negLit 86, negLit 96, negLit 14, negLit 20]
                                )
                            )
                            (
                              .split 15
                                (
                                  .leaf 43 [posLit 19, posLit 87, negLit 1917, posLit 5, negLit 86, negLit 96, negLit 14, posLit 15]
                                )
                                (
                                  .leaf 44 [posLit 19, posLit 87, negLit 1917, posLit 5, negLit 86, negLit 96, negLit 14, negLit 15]
                                )
                            )
                        )
                    )
                )
            )
            (
              .split 1917
                (
                  .split 86
                    (
                      .split 28
                        (
                          .split 96
                            (
                              .split 14
                                (
                                  .split 15
                                    (
                                      .leaf 85 [posLit 19, negLit 87, posLit 1917, posLit 5, posLit 96, posLit 86, posLit 28, posLit 14, posLit 15]
                                    )
                                    (
                                      .leaf 86 [posLit 19, negLit 87, posLit 1917, posLit 5, posLit 96, posLit 86, posLit 28, posLit 14, negLit 15]
                                    )
                                )
                                (
                                  .split 15
                                    (
                                      .leaf 87 [posLit 19, negLit 87, posLit 1917, posLit 5, posLit 96, posLit 86, posLit 28, negLit 14, posLit 15]
                                    )
                                    (
                                      .leaf 88 [posLit 19, negLit 87, posLit 1917, posLit 5, posLit 96, posLit 86, posLit 28, negLit 14, negLit 15]
                                    )
                                )
                            )
                            (
                              .leaf 81 [posLit 19, negLit 87, posLit 1917, posLit 5, negLit 96, posLit 86, posLit 28]
                            )
                        )
                        (
                          .split 96
                            (
                              .leaf 80 [posLit 19, negLit 87, posLit 1917, posLit 5, posLit 96, posLit 86, negLit 28]
                            )
                            (
                              .split 14
                                (
                                  .split 15
                                    (
                                      .split 13
                                        (
                                          .leaf 286 [posLit 19, negLit 87, posLit 1917, posLit 5, negLit 96, posLit 86, negLit 28, posLit 14, posLit 15, posLit 13]
                                        )
                                        (
                                          .split 20
                                            (
                                              .leaf 158 [posLit 19, negLit 87, posLit 1917, posLit 5, negLit 96, posLit 86, negLit 28, posLit 14, posLit 15, negLit 13, posLit 20]
                                            )
                                            (
                                              .leaf 159 [posLit 19, negLit 87, posLit 1917, posLit 5, negLit 96, posLit 86, negLit 28, posLit 14, posLit 15, negLit 13, negLit 20]
                                            )
                                        )
                                    )
                                    (
                                      .leaf 112 [posLit 19, negLit 87, posLit 1917, posLit 5, negLit 96, posLit 86, negLit 28, posLit 14, negLit 15]
                                    )
                                )
                                (
                                  .split 13
                                    (
                                      .split 15
                                        (
                                          .split 20
                                            (
                                              .leaf 156 [posLit 19, negLit 87, posLit 1917, posLit 5, negLit 96, posLit 86, negLit 28, negLit 14, posLit 15, posLit 13, posLit 20]
                                            )
                                            (
                                              .leaf 157 [posLit 19, negLit 87, posLit 1917, posLit 5, negLit 96, posLit 86, negLit 28, negLit 14, posLit 15, posLit 13, negLit 20]
                                            )
                                        )
                                        (
                                          .split 20
                                            (
                                              .leaf 155 [posLit 19, negLit 87, posLit 1917, posLit 5, negLit 96, posLit 86, negLit 28, negLit 14, negLit 15, posLit 13, posLit 20]
                                            )
                                            (
                                              .split 4
                                                (
                                                  .leaf 162 [posLit 19, negLit 87, posLit 1917, posLit 5, negLit 96, posLit 86, negLit 28, negLit 14, negLit 15, posLit 13, negLit 20, posLit 4]
                                                )
                                                (
                                                  .split 6
                                                    (
                                                      .leaf 163 [posLit 19, negLit 87, posLit 1917, posLit 5, negLit 96, posLit 86, negLit 28, negLit 14, negLit 15, posLit 13, negLit 20, negLit 4, posLit 6]
                                                    )
                                                    (
                                                      .split 67
                                                        (
                                                          .leaf 165 [posLit 19, negLit 87, posLit 1917, posLit 5, negLit 96, posLit 86, negLit 28, negLit 14, negLit 15, posLit 13, negLit 20, negLit 4, negLit 6, posLit 67]
                                                        )
                                                        (
                                                          .leaf 164 [posLit 19, negLit 87, posLit 1917, posLit 5, negLit 96, posLit 86, negLit 28, negLit 14, negLit 15, posLit 13, negLit 20, negLit 4, negLit 6, negLit 67]
                                                        )
                                                    )
                                                )
                                            )
                                        )
                                    )
                                    (
                                      .split 15
                                        (
                                          .leaf 287 [posLit 19, negLit 87, posLit 1917, posLit 5, negLit 96, posLit 86, negLit 28, negLit 14, posLit 15, negLit 13]
                                        )
                                        (
                                          .leaf 288 [posLit 19, negLit 87, posLit 1917, posLit 5, negLit 96, posLit 86, negLit 28, negLit 14, negLit 15, negLit 13]
                                        )
                                    )
                                )
                            )
                        )
                    )
                    (
                      .split 96
                        (
                          .split 14
                            (
                              .split 15
                                (
                                  .split 13
                                    (
                                      .split 28
                                        (
                                          .leaf 283 [posLit 19, negLit 87, posLit 1917, posLit 5, posLit 96, negLit 86, posLit 28, posLit 14, posLit 15, posLit 13]
                                        )
                                        (
                                          .leaf 284 [posLit 19, negLit 87, posLit 1917, posLit 5, posLit 96, negLit 86, negLit 28, posLit 14, posLit 15, posLit 13]
                                        )
                                    )
                                    (
                                      .split 28
                                        (
                                          .split 20
                                            (
                                              .leaf 161 [posLit 19, negLit 87, posLit 1917, posLit 5, posLit 96, negLit 86, posLit 28, posLit 14, posLit 15, negLit 13, posLit 20]
                                            )
                                            (
                                              .leaf 160 [posLit 19, negLit 87, posLit 1917, posLit 5, posLit 96, negLit 86, posLit 28, posLit 14, posLit 15, negLit 13, negLit 20]
                                            )
                                        )
                                        (
                                          .leaf 285 [posLit 19, negLit 87, posLit 1917, posLit 5, posLit 96, negLit 86, negLit 28, posLit 14, posLit 15, negLit 13]
                                        )
                                    )
                                )
                                (
                                  .split 28
                                    (
                                      .leaf 108 [posLit 19, negLit 87, posLit 1917, posLit 5, posLit 96, negLit 86, posLit 28, posLit 14, negLit 15]
                                    )
                                    (
                                      .leaf 111 [posLit 19, negLit 87, posLit 1917, posLit 5, posLit 96, negLit 86, negLit 28, posLit 14, negLit 15]
                                    )
                                )
                            )
                            (
                              .split 28
                                (
                                  .split 15
                                    (
                                      .leaf 109 [posLit 19, negLit 87, posLit 1917, posLit 5, posLit 96, negLit 86, posLit 28, negLit 14, posLit 15]
                                    )
                                    (
                                      .leaf 110 [posLit 19, negLit 87, posLit 1917, posLit 5, posLit 96, negLit 86, posLit 28, negLit 14, negLit 15]
                                    )
                                )
                                (
                                  .leaf 83 [posLit 19, negLit 87, posLit 1917, posLit 5, posLit 96, negLit 86, negLit 28, negLit 14]
                                )
                            )
                        )
                        (
                          .leaf 78 [posLit 19, negLit 87, posLit 1917, posLit 5, negLit 96, negLit 86]
                        )
                    )
                )
                (
                  .split 14
                    (
                      .split 15
                        (
                          .split 6
                            (
                              .split 16
                                (
                                  .leaf 25 [posLit 19, negLit 87, negLit 1917, posLit 5, posLit 14, posLit 15, posLit 6, posLit 16]
                                )
                                (
                                  .leaf 24 [posLit 19, negLit 87, negLit 1917, posLit 5, posLit 14, posLit 15, posLit 6, negLit 16]
                                )
                            )
                            (
                              .split 21
                                (
                                  .leaf 26 [posLit 19, negLit 87, negLit 1917, posLit 5, posLit 14, posLit 15, negLit 6, posLit 21]
                                )
                                (
                                  .leaf 27 [posLit 19, negLit 87, negLit 1917, posLit 5, posLit 14, posLit 15, negLit 6, negLit 21]
                                )
                            )
                        )
                        (
                          .split 20
                            (
                              .leaf 23 [posLit 19, negLit 87, negLit 1917, posLit 5, posLit 14, negLit 15, posLit 20]
                            )
                            (
                              .split 45
                                (
                                  .leaf 22 [posLit 19, negLit 87, negLit 1917, posLit 5, posLit 14, negLit 15, negLit 20, posLit 45]
                                )
                                (
                                  .split 29
                                    (
                                      .split 77
                                        (
                                          .split 67
                                            (
                                              .leaf 18 [posLit 19, negLit 87, negLit 1917, posLit 5, posLit 14, negLit 15, negLit 20, negLit 45, posLit 29, posLit 77, posLit 67]
                                            )
                                            (
                                              .split 6
                                                (
                                                  .leaf 20 [posLit 19, negLit 87, negLit 1917, posLit 5, posLit 14, negLit 15, negLit 20, negLit 45, posLit 29, posLit 77, negLit 67, posLit 6]
                                                )
                                                (
                                                  .leaf 19 [posLit 19, negLit 87, negLit 1917, posLit 5, posLit 14, negLit 15, negLit 20, negLit 45, posLit 29, posLit 77, negLit 67, negLit 6]
                                                )
                                            )
                                        )
                                        (
                                          .leaf 17 [posLit 19, negLit 87, negLit 1917, posLit 5, posLit 14, negLit 15, negLit 20, negLit 45, posLit 29, negLit 77]
                                        )
                                    )
                                    (
                                      .leaf 21 [posLit 19, negLit 87, negLit 1917, posLit 5, posLit 14, negLit 15, negLit 20, negLit 45, negLit 29]
                                    )
                                )
                            )
                        )
                    )
                    (
                      .split 15
                        (
                          .split 16
                            (
                              .split 6
                                (
                                  .leaf 30 [posLit 19, negLit 87, negLit 1917, posLit 5, negLit 14, posLit 15, posLit 16, posLit 6]
                                )
                                (
                                  .leaf 31 [posLit 19, negLit 87, negLit 1917, posLit 5, negLit 14, posLit 15, posLit 16, negLit 6]
                                )
                            )
                            (
                              .split 45
                                (
                                  .leaf 28 [posLit 19, negLit 87, negLit 1917, posLit 5, negLit 14, posLit 15, negLit 16, posLit 45]
                                )
                                (
                                  .leaf 29 [posLit 19, negLit 87, negLit 1917, posLit 5, negLit 14, posLit 15, negLit 16, negLit 45]
                                )
                            )
                        )
                        (
                          .split 20
                            (
                              .split 28
                                (
                                  .leaf 54 [posLit 19, negLit 87, negLit 1917, posLit 5, negLit 14, negLit 15, posLit 20, posLit 28]
                                )
                                (
                                  .leaf 34 [posLit 19, negLit 87, negLit 1917, posLit 5, negLit 14, negLit 15, posLit 20, negLit 28]
                                )
                            )
                            (
                              .split 96
                                (
                                  .leaf 33 [posLit 19, negLit 87, negLit 1917, posLit 5, negLit 14, negLit 15, negLit 20, posLit 96]
                                )
                                (
                                  .leaf 32 [posLit 19, negLit 87, negLit 1917, posLit 5, negLit 14, negLit 15, negLit 20, negLit 96]
                                )
                            )
                        )
                    )
                )
            )
        )
        (
          .split 87
            (
              .split 1917
                (
                  .leaf 41 [posLit 19, posLit 87, posLit 1917, negLit 5]
                )
                (
                  .leaf 76 [posLit 19, posLit 87, negLit 1917, negLit 5]
                )
            )
            (
              .split 1917
                (
                  .leaf 77 [posLit 19, negLit 87, posLit 1917, negLit 5]
                )
                (
                  .leaf 53 [posLit 19, negLit 87, negLit 1917, negLit 5]
                )
            )
        )
    )
    (
      .split 87
        (
          .split 5
            (
              .split 96
                (
                  .split 1917
                    (
                      .split 28
                        (
                          .split 4
                            (
                              .split 14
                                (
                                  .split 20
                                    (
                                      .split 15
                                        (
                                          .split 6
                                            (
                                              .leaf 68 [negLit 19, posLit 87, posLit 1917, posLit 96, posLit 28, posLit 5, posLit 4, posLit 14, posLit 20, posLit 15, posLit 6]
                                            )
                                            (
                                              .leaf 69 [negLit 19, posLit 87, posLit 1917, posLit 96, posLit 28, posLit 5, posLit 4, posLit 14, posLit 20, posLit 15, negLit 6]
                                            )
                                        )
                                        (
                                          .split 67
                                            (
                                              .split 31
                                                (
                                                  .split 6
                                                    (
                                                      .leaf 66 [negLit 19, posLit 87, posLit 1917, posLit 96, posLit 28, posLit 5, posLit 4, posLit 14, posLit 20, negLit 15, posLit 67, posLit 31, posLit 6]
                                                    )
                                                    (
                                                      .leaf 67 [negLit 19, posLit 87, posLit 1917, posLit 96, posLit 28, posLit 5, posLit 4, posLit 14, posLit 20, negLit 15, posLit 67, posLit 31, negLit 6]
                                                    )
                                                )
                                                (
                                                  .leaf 65 [negLit 19, posLit 87, posLit 1917, posLit 96, posLit 28, posLit 5, posLit 4, posLit 14, posLit 20, negLit 15, posLit 67, negLit 31]
                                                )
                                            )
                                            (
                                              .leaf 64 [negLit 19, posLit 87, posLit 1917, posLit 96, posLit 28, posLit 5, posLit 4, posLit 14, posLit 20, negLit 15, negLit 67]
                                            )
                                        )
                                    )
                                    (
                                      .split 132
                                        (
                                          .split 67
                                            (
                                              .leaf 62 [negLit 19, posLit 87, posLit 1917, posLit 96, posLit 28, posLit 5, posLit 4, posLit 14, negLit 20, posLit 132, posLit 67]
                                            )
                                            (
                                              .leaf 61 [negLit 19, posLit 87, posLit 1917, posLit 96, posLit 28, posLit 5, posLit 4, posLit 14, negLit 20, posLit 132, negLit 67]
                                            )
                                        )
                                        (
                                          .leaf 63 [negLit 19, posLit 87, posLit 1917, posLit 96, posLit 28, posLit 5, posLit 4, posLit 14, negLit 20, negLit 132]
                                        )
                                    )
                                )
                                (
                                  .leaf 60 [negLit 19, posLit 87, posLit 1917, posLit 96, posLit 28, posLit 5, posLit 4, negLit 14]
                                )
                            )
                            (
                              .split 14
                                (
                                  .split 20
                                    (
                                      .split 15
                                        (
                                          .split 86
                                            (
                                              .leaf 211 [negLit 19, posLit 87, posLit 1917, posLit 96, posLit 28, posLit 5, negLit 4, posLit 14, posLit 20, posLit 15, posLit 86]
                                            )
                                            (
                                              .split 13
                                                (
                                                  .leaf 218 [negLit 19, posLit 87, posLit 1917, posLit 96, posLit 28, posLit 5, negLit 4, posLit 14, posLit 20, posLit 15, negLit 86, posLit 13]
                                                )
                                                (
                                                  .split 6
                                                    (
                                                      .leaf 269 [negLit 19, posLit 87, posLit 1917, posLit 96, posLit 28, posLit 5, negLit 4, posLit 14, posLit 20, posLit 15, negLit 86, negLit 13, posLit 6]
                                                    )
                                                    (
                                                      .split 67
                                                        (
                                                          .leaf 273 [negLit 19, posLit 87, posLit 1917, posLit 96, posLit 28, posLit 5, negLit 4, posLit 14, posLit 20, posLit 15, negLit 86, negLit 13, negLit 6, posLit 67]
                                                        )
                                                        (
                                                          .leaf 272 [negLit 19, posLit 87, posLit 1917, posLit 96, posLit 28, posLit 5, negLit 4, posLit 14, posLit 20, posLit 15, negLit 86, negLit 13, negLit 6, negLit 67]
                                                        )
                                                    )
                                                )
                                            )
                                        )
                                        (
                                          .split 86
                                            (
                                              .leaf 210 [negLit 19, posLit 87, posLit 1917, posLit 96, posLit 28, posLit 5, negLit 4, posLit 14, posLit 20, negLit 15, posLit 86]
                                            )
                                            (
                                              .leaf 209 [negLit 19, posLit 87, posLit 1917, posLit 96, posLit 28, posLit 5, negLit 4, posLit 14, posLit 20, negLit 15, negLit 86]
                                            )
                                        )
                                    )
                                    (
                                      .leaf 70 [negLit 19, posLit 87, posLit 1917, posLit 96, posLit 28, posLit 5, negLit 4, posLit 14, negLit 20]
                                    )
                                )
                                (
                                  .split 86
                                    (
                                      .leaf 101 [negLit 19, posLit 87, posLit 1917, posLit 96, posLit 28, posLit 5, negLit 4, negLit 14, posLit 86]
                                    )
                                    (
                                      .split 15
                                        (
                                          .split 13
                                            (
                                              .leaf 249 [negLit 19, posLit 87, posLit 1917, posLit 96, posLit 28, posLit 5, negLit 4, negLit 14, negLit 86, posLit 15, posLit 13]
                                            )
                                            (
                                              .leaf 248 [negLit 19, posLit 87, posLit 1917, posLit 96, posLit 28, posLit 5, negLit 4, negLit 14, negLit 86, posLit 15, negLit 13]
                                            )
                                        )
                                        (
                                          .leaf 274 [negLit 19, posLit 87, posLit 1917, posLit 96, posLit 28, posLit 5, negLit 4, negLit 14, negLit 86, negLit 15]
                                        )
                                    )
                                )
                            )
                        )
                        (
                          .split 86
                            (
                              .leaf 91 [negLit 19, posLit 87, posLit 1917, posLit 96, negLit 28, posLit 5, posLit 86]
                            )
                            (
                              .split 14
                                (
                                  .split 13
                                    (
                                      .split 15
                                        (
                                          .split 20
                                            (
                                              .split 4
                                                (
                                                  .split 6
                                                    (
                                                      .leaf 268 [negLit 19, posLit 87, posLit 1917, posLit 96, negLit 28, posLit 5, negLit 86, posLit 14, posLit 15, posLit 13, posLit 20, posLit 4, posLit 6]
                                                    )
                                                    (
                                                      .leaf 267 [negLit 19, posLit 87, posLit 1917, posLit 96, negLit 28, posLit 5, negLit 86, posLit 14, posLit 15, posLit 13, posLit 20, posLit 4, negLit 6]
                                                    )
                                                )
                                                (
                                                  .leaf 217 [negLit 19, posLit 87, posLit 1917, posLit 96, negLit 28, posLit 5, negLit 86, posLit 14, posLit 15, posLit 13, posLit 20, negLit 4]
                                                )
                                            )
                                            (
                                              .leaf 208 [negLit 19, posLit 87, posLit 1917, posLit 96, negLit 28, posLit 5, negLit 86, posLit 14, posLit 15, posLit 13, negLit 20]
                                            )
                                        )
                                        (
                                          .split 20
                                            (
                                              .leaf 206 [negLit 19, posLit 87, posLit 1917, posLit 96, negLit 28, posLit 5, negLit 86, posLit 14, negLit 15, posLit 13, posLit 20]
                                            )
                                            (
                                              .leaf 205 [negLit 19, posLit 87, posLit 1917, posLit 96, negLit 28, posLit 5, negLit 86, posLit 14, negLit 15, posLit 13, negLit 20]
                                            )
                                        )
                                    )
                                    (
                                      .split 15
                                        (
                                          .split 20
                                            (
                                              .split 4
                                                (
                                                  .leaf 216 [negLit 19, posLit 87, posLit 1917, posLit 96, negLit 28, posLit 5, negLit 86, posLit 14, posLit 15, negLit 13, posLit 20, posLit 4]
                                                )
                                                (
                                                  .split 6
                                                    (
                                                      .split 67
                                                        (
                                                          .leaf 271 [negLit 19, posLit 87, posLit 1917, posLit 96, negLit 28, posLit 5, negLit 86, posLit 14, posLit 15, negLit 13, posLit 20, negLit 4, posLit 6, posLit 67]
                                                        )
                                                        (
                                                          .leaf 270 [negLit 19, posLit 87, posLit 1917, posLit 96, negLit 28, posLit 5, negLit 86, posLit 14, posLit 15, negLit 13, posLit 20, negLit 4, posLit 6, negLit 67]
                                                        )
                                                    )
                                                    (
                                                      .leaf 219 [negLit 19, posLit 87, posLit 1917, posLit 96, negLit 28, posLit 5, negLit 86, posLit 14, posLit 15, negLit 13, posLit 20, negLit 4, negLit 6]
                                                    )
                                                )
                                            )
                                            (
                                              .leaf 207 [negLit 19, posLit 87, posLit 1917, posLit 96, negLit 28, posLit 5, negLit 86, posLit 14, posLit 15, negLit 13, negLit 20]
                                            )
                                        )
                                        (
                                          .split 20
                                            (
                                              .leaf 204 [negLit 19, posLit 87, posLit 1917, posLit 96, negLit 28, posLit 5, negLit 86, posLit 14, negLit 15, negLit 13, posLit 20]
                                            )
                                            (
                                              .leaf 203 [negLit 19, posLit 87, posLit 1917, posLit 96, negLit 28, posLit 5, negLit 86, posLit 14, negLit 15, negLit 13, negLit 20]
                                            )
                                        )
                                    )
                                )
                                (
                                  .leaf 97 [negLit 19, posLit 87, posLit 1917, posLit 96, negLit 28, posLit 5, negLit 86, negLit 14]
                                )
                            )
                        )
                    )
                    (
                      .split 86
                        (
                          .leaf 89 [negLit 19, posLit 87, negLit 1917, posLit 5, posLit 96, posLit 86]
                        )
                        (
                          .split 14
                            (
                              .split 13
                                (
                                  .split 15
                                    (
                                      .split 28
                                        (
                                          .leaf 128 [negLit 19, posLit 87, negLit 1917, posLit 5, posLit 96, negLit 86, posLit 28, posLit 14, posLit 15, posLit 13]
                                        )
                                        (
                                          .split 20
                                            (
                                              .split 4
                                                (
                                                  .leaf 232 [negLit 19, posLit 87, negLit 1917, posLit 5, posLit 96, negLit 86, negLit 28, posLit 14, posLit 15, posLit 13, posLit 20, posLit 4]
                                                )
                                                (
                                                  .leaf 231 [negLit 19, posLit 87, negLit 1917, posLit 5, posLit 96, negLit 86, negLit 28, posLit 14, posLit 15, posLit 13, posLit 20, negLit 4]
                                                )
                                            )
                                            (
                                              .leaf 183 [negLit 19, posLit 87, negLit 1917, posLit 5, posLit 96, negLit 86, negLit 28, posLit 14, posLit 15, posLit 13, negLit 20]
                                            )
                                        )
                                    )
                                    (
                                      .split 28
                                        (
                                          .leaf 129 [negLit 19, posLit 87, negLit 1917, posLit 5, posLit 96, negLit 86, posLit 28, posLit 14, negLit 15, posLit 13]
                                        )
                                        (
                                          .split 20
                                            (
                                              .leaf 181 [negLit 19, posLit 87, negLit 1917, posLit 5, posLit 96, negLit 86, negLit 28, posLit 14, negLit 15, posLit 13, posLit 20]
                                            )
                                            (
                                              .split 4
                                                (
                                                  .leaf 229 [negLit 19, posLit 87, negLit 1917, posLit 5, posLit 96, negLit 86, negLit 28, posLit 14, negLit 15, posLit 13, negLit 20, posLit 4]
                                                )
                                                (
                                                  .leaf 228 [negLit 19, posLit 87, negLit 1917, posLit 5, posLit 96, negLit 86, negLit 28, posLit 14, negLit 15, posLit 13, negLit 20, negLit 4]
                                                )
                                            )
                                        )
                                    )
                                )
                                (
                                  .split 15
                                    (
                                      .split 20
                                        (
                                          .split 4
                                            (
                                              .split 28
                                                (
                                                  .leaf 236 [negLit 19, posLit 87, negLit 1917, posLit 5, posLit 96, negLit 86, posLit 28, posLit 14, posLit 15, negLit 13, posLit 20, posLit 4]
                                                )
                                                (
                                                  .leaf 230 [negLit 19, posLit 87, negLit 1917, posLit 5, posLit 96, negLit 86, negLit 28, posLit 14, posLit 15, negLit 13, posLit 20, posLit 4]
                                                )
                                            )
                                            (
                                              .split 28
                                                (
                                                  .leaf 235 [negLit 19, posLit 87, negLit 1917, posLit 5, posLit 96, negLit 86, posLit 28, posLit 14, posLit 15, negLit 13, posLit 20, negLit 4]
                                                )
                                                (
                                                  .split 67
                                                    (
                                                      .leaf 238 [negLit 19, posLit 87, negLit 1917, posLit 5, posLit 96, negLit 86, negLit 28, posLit 14, posLit 15, negLit 13, posLit 20, negLit 4, posLit 67]
                                                    )
                                                    (
                                                      .leaf 237 [negLit 19, posLit 87, negLit 1917, posLit 5, posLit 96, negLit 86, negLit 28, posLit 14, posLit 15, negLit 13, posLit 20, negLit 4, negLit 67]
                                                    )
                                                )
                                            )
                                        )
                                        (
                                          .split 28
                                            (
                                              .leaf 139 [negLit 19, posLit 87, negLit 1917, posLit 5, posLit 96, negLit 86, posLit 28, posLit 14, posLit 15, negLit 13, negLit 20]
                                            )
                                            (
                                              .leaf 182 [negLit 19, posLit 87, negLit 1917, posLit 5, posLit 96, negLit 86, negLit 28, posLit 14, posLit 15, negLit 13, negLit 20]
                                            )
                                        )
                                    )
                                    (
                                      .split 20
                                        (
                                          .split 28
                                            (
                                              .leaf 193 [negLit 19, posLit 87, negLit 1917, posLit 5, posLit 96, negLit 86, posLit 28, posLit 14, negLit 15, negLit 13, posLit 20]
                                            )
                                            (
                                              .leaf 180 [negLit 19, posLit 87, negLit 1917, posLit 5, posLit 96, negLit 86, negLit 28, posLit 14, negLit 15, negLit 13, posLit 20]
                                            )
                                        )
                                        (
                                          .split 28
                                            (
                                              .split 4
                                                (
                                                  .leaf 234 [negLit 19, posLit 87, negLit 1917, posLit 5, posLit 96, negLit 86, posLit 28, posLit 14, negLit 15, negLit 13, negLit 20, posLit 4]
                                                )
                                                (
                                                  .leaf 233 [negLit 19, posLit 87, negLit 1917, posLit 5, posLit 96, negLit 86, posLit 28, posLit 14, negLit 15, negLit 13, negLit 20, negLit 4]
                                                )
                                            )
                                            (
                                              .leaf 179 [negLit 19, posLit 87, negLit 1917, posLit 5, posLit 96, negLit 86, negLit 28, posLit 14, negLit 15, negLit 13, negLit 20]
                                            )
                                        )
                                    )
                                )
                            )
                            (
                              .split 28
                                (
                                  .split 15
                                    (
                                      .split 13
                                        (
                                          .split 20
                                            (
                                              .leaf 192 [negLit 19, posLit 87, negLit 1917, posLit 5, posLit 96, negLit 86, posLit 28, negLit 14, posLit 15, posLit 13, posLit 20]
                                            )
                                            (
                                              .leaf 191 [negLit 19, posLit 87, negLit 1917, posLit 5, posLit 96, negLit 86, posLit 28, negLit 14, posLit 15, posLit 13, negLit 20]
                                            )
                                        )
                                        (
                                          .leaf 130 [negLit 19, posLit 87, negLit 1917, posLit 5, posLit 96, negLit 86, posLit 28, negLit 14, posLit 15, negLit 13]
                                        )
                                    )
                                    (
                                      .leaf 122 [negLit 19, posLit 87, negLit 1917, posLit 5, posLit 96, negLit 86, posLit 28, negLit 14, negLit 15]
                                    )
                                )
                                (
                                  .leaf 117 [negLit 19, posLit 87, negLit 1917, posLit 5, posLit 96, negLit 86, negLit 28, negLit 14]
                                )
                            )
                        )
                    )
                )
                (
                  .split 28
                    (
                      .split 86
                        (
                          .split 1917
                            (
                              .leaf 93 [negLit 19, posLit 87, posLit 1917, negLit 96, posLit 5, posLit 86, posLit 28]
                            )
                            (
                              .leaf 113 [negLit 19, posLit 87, negLit 1917, posLit 5, negLit 96, posLit 86, posLit 28]
                            )
                        )
                        (
                          .split 1917
                            (
                              .leaf 94 [negLit 19, posLit 87, posLit 1917, negLit 96, posLit 5, negLit 86, posLit 28]
                            )
                            (
                              .leaf 114 [negLit 19, posLit 87, negLit 1917, posLit 5, negLit 96, negLit 86, posLit 28]
                            )
                        )
                    )
                    (
                      .split 14
                        (
                          .split 15
                            (
                              .split 86
                                (
                                  .split 1917
                                    (
                                      .leaf 103 [negLit 19, posLit 87, posLit 1917, negLit 96, posLit 5, posLit 86, negLit 28, posLit 14, posLit 15]
                                    )
                                    (
                                      .split 13
                                        (
                                          .leaf 131 [negLit 19, posLit 87, negLit 1917, posLit 5, negLit 96, posLit 86, negLit 28, posLit 14, posLit 15, posLit 13]
                                        )
                                        (
                                          .split 20
                                            (
                                              .split 4
                                                (
                                                  .leaf 227 [negLit 19, posLit 87, negLit 1917, posLit 5, negLit 96, posLit 86, negLit 28, posLit 14, posLit 15, negLit 13, posLit 20, posLit 4]
                                                )
                                                (
                                                  .leaf 226 [negLit 19, posLit 87, negLit 1917, posLit 5, negLit 96, posLit 86, negLit 28, posLit 14, posLit 15, negLit 13, posLit 20, negLit 4]
                                                )
                                            )
                                            (
                                              .leaf 198 [negLit 19, posLit 87, negLit 1917, posLit 5, negLit 96, posLit 86, negLit 28, posLit 14, posLit 15, negLit 13, negLit 20]
                                            )
                                        )
                                    )
                                )
                                (
                                  .split 13
                                    (
                                      .split 1917
                                        (
                                          .leaf 277 [negLit 19, posLit 87, posLit 1917, negLit 96, posLit 5, negLit 86, negLit 28, posLit 14, posLit 15, posLit 13]
                                        )
                                        (
                                          .split 20
                                            (
                                              .leaf 178 [negLit 19, posLit 87, negLit 1917, posLit 5, negLit 96, negLit 86, negLit 28, posLit 14, posLit 15, posLit 13, posLit 20]
                                            )
                                            (
                                              .leaf 177 [negLit 19, posLit 87, negLit 1917, posLit 5, negLit 96, negLit 86, negLit 28, posLit 14, posLit 15, posLit 13, negLit 20]
                                            )
                                        )
                                    )
                                    (
                                      .split 20
                                        (
                                          .split 4
                                            (
                                              .split 1917
                                                (
                                                  .leaf 250 [negLit 19, posLit 87, posLit 1917, negLit 96, posLit 5, negLit 86, negLit 28, posLit 14, posLit 15, negLit 13, posLit 20, posLit 4]
                                                )
                                                (
                                                  .leaf 224 [negLit 19, posLit 87, negLit 1917, posLit 5, negLit 96, negLit 86, negLit 28, posLit 14, posLit 15, negLit 13, posLit 20, posLit 4]
                                                )
                                            )
                                            (
                                              .split 1917
                                                (
                                                  .split 6
                                                    (
                                                      .leaf 253 [negLit 19, posLit 87, posLit 1917, negLit 96, posLit 5, negLit 86, negLit 28, posLit 14, posLit 15, negLit 13, posLit 20, negLit 4, posLit 6]
                                                    )
                                                    (
                                                      .leaf 252 [negLit 19, posLit 87, posLit 1917, negLit 96, posLit 5, negLit 86, negLit 28, posLit 14, posLit 15, negLit 13, posLit 20, negLit 4, negLit 6]
                                                    )
                                                )
                                                (
                                                  .split 67
                                                    (
                                                      .leaf 241 [negLit 19, posLit 87, negLit 1917, posLit 5, negLit 96, negLit 86, negLit 28, posLit 14, posLit 15, negLit 13, posLit 20, negLit 4, posLit 67]
                                                    )
                                                    (
                                                      .leaf 240 [negLit 19, posLit 87, negLit 1917, posLit 5, negLit 96, negLit 86, negLit 28, posLit 14, posLit 15, negLit 13, posLit 20, negLit 4, negLit 67]
                                                    )
                                                )
                                            )
                                        )
                                        (
                                          .split 1917
                                            (
                                              .leaf 244 [negLit 19, posLit 87, posLit 1917, negLit 96, posLit 5, negLit 86, negLit 28, posLit 14, posLit 15, negLit 13, negLit 20]
                                            )
                                            (
                                              .leaf 176 [negLit 19, posLit 87, negLit 1917, posLit 5, negLit 96, negLit 86, negLit 28, posLit 14, posLit 15, negLit 13, negLit 20]
                                            )
                                        )
                                    )
                                )
                            )
                            (
                              .split 86
                                (
                                  .split 1917
                                    (
                                      .leaf 104 [negLit 19, posLit 87, posLit 1917, negLit 96, posLit 5, posLit 86, negLit 28, posLit 14, negLit 15]
                                    )
                                    (
                                      .leaf 123 [negLit 19, posLit 87, negLit 1917, posLit 5, negLit 96, posLit 86, negLit 28, posLit 14, negLit 15]
                                    )
                                )
                                (
                                  .split 13
                                    (
                                      .split 1917
                                        (
                                          .leaf 278 [negLit 19, posLit 87, posLit 1917, negLit 96, posLit 5, negLit 86, negLit 28, posLit 14, negLit 15, posLit 13]
                                        )
                                        (
                                          .split 20
                                            (
                                              .leaf 175 [negLit 19, posLit 87, negLit 1917, posLit 5, negLit 96, negLit 86, negLit 28, posLit 14, negLit 15, posLit 13, posLit 20]
                                            )
                                            (
                                              .leaf 174 [negLit 19, posLit 87, negLit 1917, posLit 5, negLit 96, negLit 86, negLit 28, posLit 14, negLit 15, posLit 13, negLit 20]
                                            )
                                        )
                                    )
                                    (
                                      .split 20
                                        (
                                          .split 1917
                                            (
                                              .leaf 202 [negLit 19, posLit 87, posLit 1917, negLit 96, posLit 5, negLit 86, negLit 28, posLit 14, negLit 15, negLit 13, posLit 20]
                                            )
                                            (
                                              .leaf 173 [negLit 19, posLit 87, negLit 1917, posLit 5, negLit 96, negLit 86, negLit 28, posLit 14, negLit 15, negLit 13, posLit 20]
                                            )
                                        )
                                        (
                                          .split 1917
                                            (
                                              .leaf 201 [negLit 19, posLit 87, posLit 1917, negLit 96, posLit 5, negLit 86, negLit 28, posLit 14, negLit 15, negLit 13, negLit 20]
                                            )
                                            (
                                              .split 4
                                                (
                                                  .leaf 223 [negLit 19, posLit 87, negLit 1917, posLit 5, negLit 96, negLit 86, negLit 28, posLit 14, negLit 15, negLit 13, negLit 20, posLit 4]
                                                )
                                                (
                                                  .leaf 222 [negLit 19, posLit 87, negLit 1917, posLit 5, negLit 96, negLit 86, negLit 28, posLit 14, negLit 15, negLit 13, negLit 20, negLit 4]
                                                )
                                            )
                                        )
                                    )
                                )
                            )
                        )
                        (
                          .split 15
                            (
                              .split 13
                                (
                                  .split 20
                                    (
                                      .split 86
                                        (
                                          .split 1917
                                            (
                                              .leaf 246 [negLit 19, posLit 87, posLit 1917, negLit 96, posLit 5, posLit 86, negLit 28, negLit 14, posLit 15, posLit 13, posLit 20]
                                            )
                                            (
                                              .split 4
                                                (
                                                  .leaf 225 [negLit 19, posLit 87, negLit 1917, posLit 5, negLit 96, posLit 86, negLit 28, negLit 14, posLit 15, posLit 13, posLit 20, posLit 4]
                                                )
                                                (
                                                  .split 67
                                                    (
                                                      .leaf 243 [negLit 19, posLit 87, negLit 1917, posLit 5, negLit 96, posLit 86, negLit 28, negLit 14, posLit 15, posLit 13, posLit 20, negLit 4, posLit 67]
                                                    )
                                                    (
                                                      .leaf 242 [negLit 19, posLit 87, negLit 1917, posLit 5, negLit 96, posLit 86, negLit 28, negLit 14, posLit 15, posLit 13, posLit 20, negLit 4, negLit 67]
                                                    )
                                                )
                                            )
                                        )
                                        (
                                          .split 1917
                                            (
                                              .split 4
                                                (
                                                  .leaf 215 [negLit 19, posLit 87, posLit 1917, negLit 96, posLit 5, negLit 86, negLit 28, negLit 14, posLit 15, posLit 13, posLit 20, posLit 4]
                                                )
                                                (
                                                  .split 6
                                                    (
                                                      .leaf 266 [negLit 19, posLit 87, posLit 1917, negLit 96, posLit 5, negLit 86, negLit 28, negLit 14, posLit 15, posLit 13, posLit 20, negLit 4, posLit 6]
                                                    )
                                                    (
                                                      .leaf 265 [negLit 19, posLit 87, posLit 1917, negLit 96, posLit 5, negLit 86, negLit 28, negLit 14, posLit 15, posLit 13, posLit 20, negLit 4, negLit 6]
                                                    )
                                                )
                                            )
                                            (
                                              .leaf 187 [negLit 19, posLit 87, negLit 1917, posLit 5, negLit 96, negLit 86, negLit 28, negLit 14, posLit 15, posLit 13, posLit 20]
                                            )
                                        )
                                    )
                                    (
                                      .split 86
                                        (
                                          .split 1917
                                            (
                                              .leaf 245 [negLit 19, posLit 87, posLit 1917, negLit 96, posLit 5, posLit 86, negLit 28, negLit 14, posLit 15, posLit 13, negLit 20]
                                            )
                                            (
                                              .leaf 190 [negLit 19, posLit 87, negLit 1917, posLit 5, negLit 96, posLit 86, negLit 28, negLit 14, posLit 15, posLit 13, negLit 20]
                                            )
                                        )
                                        (
                                          .split 1917
                                            (
                                              .leaf 200 [negLit 19, posLit 87, posLit 1917, negLit 96, posLit 5, negLit 86, negLit 28, negLit 14, posLit 15, posLit 13, negLit 20]
                                            )
                                            (
                                              .leaf 186 [negLit 19, posLit 87, negLit 1917, posLit 5, negLit 96, negLit 86, negLit 28, negLit 14, posLit 15, posLit 13, negLit 20]
                                            )
                                        )
                                    )
                                )
                                (
                                  .split 86
                                    (
                                      .split 1917
                                        (
                                          .leaf 276 [negLit 19, posLit 87, posLit 1917, negLit 96, posLit 5, posLit 86, negLit 28, negLit 14, posLit 15, negLit 13]
                                        )
                                        (
                                          .leaf 132 [negLit 19, posLit 87, negLit 1917, posLit 5, negLit 96, posLit 86, negLit 28, negLit 14, posLit 15, negLit 13]
                                        )
                                    )
                                    (
                                      .split 1917
                                        (
                                          .leaf 279 [negLit 19, posLit 87, posLit 1917, negLit 96, posLit 5, negLit 86, negLit 28, negLit 14, posLit 15, negLit 13]
                                        )
                                        (
                                          .leaf 134 [negLit 19, posLit 87, negLit 1917, posLit 5, negLit 96, negLit 86, negLit 28, negLit 14, posLit 15, negLit 13]
                                        )
                                    )
                                )
                            )
                            (
                              .split 86
                                (
                                  .split 1917
                                    (
                                      .leaf 105 [negLit 19, posLit 87, posLit 1917, negLit 96, posLit 5, posLit 86, negLit 28, negLit 14, negLit 15]
                                    )
                                    (
                                      .split 13
                                        (
                                          .split 20
                                            (
                                              .leaf 189 [negLit 19, posLit 87, negLit 1917, posLit 5, negLit 96, posLit 86, negLit 28, negLit 14, negLit 15, posLit 13, posLit 20]
                                            )
                                            (
                                              .leaf 188 [negLit 19, posLit 87, negLit 1917, posLit 5, negLit 96, posLit 86, negLit 28, negLit 14, negLit 15, posLit 13, negLit 20]
                                            )
                                        )
                                        (
                                          .leaf 133 [negLit 19, posLit 87, negLit 1917, posLit 5, negLit 96, posLit 86, negLit 28, negLit 14, negLit 15, negLit 13]
                                        )
                                    )
                                )
                                (
                                  .split 13
                                    (
                                      .split 20
                                        (
                                          .split 1917
                                            (
                                              .leaf 199 [negLit 19, posLit 87, posLit 1917, negLit 96, posLit 5, negLit 86, negLit 28, negLit 14, negLit 15, posLit 13, posLit 20]
                                            )
                                            (
                                              .leaf 185 [negLit 19, posLit 87, negLit 1917, posLit 5, negLit 96, negLit 86, negLit 28, negLit 14, negLit 15, posLit 13, posLit 20]
                                            )
                                        )
                                        (
                                          .split 1917
                                            (
                                              .split 4
                                                (
                                                  .leaf 214 [negLit 19, posLit 87, posLit 1917, negLit 96, posLit 5, negLit 86, negLit 28, negLit 14, negLit 15, posLit 13, negLit 20, posLit 4]
                                                )
                                                (
                                                  .leaf 213 [negLit 19, posLit 87, posLit 1917, negLit 96, posLit 5, negLit 86, negLit 28, negLit 14, negLit 15, posLit 13, negLit 20, negLit 4]
                                                )
                                            )
                                            (
                                              .leaf 184 [negLit 19, posLit 87, negLit 1917, posLit 5, negLit 96, negLit 86, negLit 28, negLit 14, negLit 15, posLit 13, negLit 20]
                                            )
                                        )
                                    )
                                    (
                                      .split 1917
                                        (
                                          .leaf 280 [negLit 19, posLit 87, posLit 1917, negLit 96, posLit 5, negLit 86, negLit 28, negLit 14, negLit 15, negLit 13]
                                        )
                                        (
                                          .leaf 135 [negLit 19, posLit 87, negLit 1917, posLit 5, negLit 96, negLit 86, negLit 28, negLit 14, negLit 15, negLit 13]
                                        )
                                    )
                                )
                            )
                        )
                    )
                )
            )
            (
              .split 96
                (
                  .split 1917
                    (
                      .split 28
                        (
                          .split 13
                            (
                              .split 20
                                (
                                  .split 15
                                    (
                                      .split 6
                                        (
                                          .leaf 56 [negLit 19, posLit 87, posLit 1917, posLit 96, posLit 28, negLit 5, posLit 13, posLit 20, posLit 15, posLit 6]
                                        )
                                        (
                                          .leaf 57 [negLit 19, posLit 87, posLit 1917, posLit 96, posLit 28, negLit 5, posLit 13, posLit 20, posLit 15, negLit 6]
                                        )
                                    )
                                    (
                                      .leaf 58 [negLit 19, posLit 87, posLit 1917, posLit 96, posLit 28, negLit 5, posLit 13, posLit 20, negLit 15]
                                    )
                                )
                                (
                                  .leaf 59 [negLit 19, posLit 87, posLit 1917, posLit 96, posLit 28, negLit 5, posLit 13, negLit 20]
                                )
                            )
                            (
                              .leaf 55 [negLit 19, posLit 87, posLit 1917, posLit 96, posLit 28, negLit 5, negLit 13]
                            )
                        )
                        (
                          .split 86
                            (
                              .leaf 92 [negLit 19, posLit 87, posLit 1917, posLit 96, negLit 28, negLit 5, posLit 86]
                            )
                            (
                              .split 14
                                (
                                  .leaf 98 [negLit 19, posLit 87, posLit 1917, posLit 96, negLit 28, negLit 5, negLit 86, posLit 14]
                                )
                                (
                                  .split 15
                                    (
                                      .split 13
                                        (
                                          .split 20
                                            (
                                              .split 4
                                                (
                                                  .split 6
                                                    (
                                                      .leaf 255 [negLit 19, posLit 87, posLit 1917, posLit 96, negLit 28, negLit 5, negLit 86, negLit 14, posLit 15, posLit 13, posLit 20, posLit 4, posLit 6]
                                                    )
                                                    (
                                                      .leaf 254 [negLit 19, posLit 87, posLit 1917, posLit 96, negLit 28, negLit 5, negLit 86, negLit 14, posLit 15, posLit 13, posLit 20, posLit 4, negLit 6]
                                                    )
                                                )
                                                (
                                                  .leaf 251 [negLit 19, posLit 87, posLit 1917, posLit 96, negLit 28, negLit 5, negLit 86, negLit 14, posLit 15, posLit 13, posLit 20, negLit 4]
                                                )
                                            )
                                            (
                                              .leaf 247 [negLit 19, posLit 87, posLit 1917, posLit 96, negLit 28, negLit 5, negLit 86, negLit 14, posLit 15, posLit 13, negLit 20]
                                            )
                                        )
                                        (
                                          .leaf 275 [negLit 19, posLit 87, posLit 1917, posLit 96, negLit 28, negLit 5, negLit 86, negLit 14, posLit 15, negLit 13]
                                        )
                                    )
                                    (
                                      .leaf 102 [negLit 19, posLit 87, posLit 1917, posLit 96, negLit 28, negLit 5, negLit 86, negLit 14, negLit 15]
                                    )
                                )
                            )
                        )
                    )
                    (
                      .split 86
                        (
                          .leaf 90 [negLit 19, posLit 87, negLit 1917, negLit 5, posLit 96, posLit 86]
                        )
                        (
                          .split 14
                            (
                              .split 28
                                (
                                  .leaf 118 [negLit 19, posLit 87, negLit 1917, negLit 5, posLit 96, negLit 86, posLit 28, posLit 14]
                                )
                                (
                                  .leaf 119 [negLit 19, posLit 87, negLit 1917, negLit 5, posLit 96, negLit 86, negLit 28, posLit 14]
                                )
                            )
                            (
                              .split 15
                                (
                                  .split 13
                                    (
                                      .split 20
                                        (
                                          .split 28
                                            (
                                              .leaf 172 [negLit 19, posLit 87, negLit 1917, negLit 5, posLit 96, negLit 86, posLit 28, negLit 14, posLit 15, posLit 13, posLit 20]
                                            )
                                            (
                                              .split 4
                                                (
                                                  .split 67
                                                    (
                                                      .split 132
                                                        (
                                                          .leaf 260 [negLit 19, posLit 87, negLit 1917, negLit 5, posLit 96, negLit 86, negLit 28, negLit 14, posLit 15, posLit 13, posLit 20, posLit 4, posLit 67, posLit 132]
                                                        )
                                                        (
                                                          .leaf 259 [negLit 19, posLit 87, negLit 1917, negLit 5, posLit 96, negLit 86, negLit 28, negLit 14, posLit 15, posLit 13, posLit 20, posLit 4, posLit 67, negLit 132]
                                                        )
                                                    )
                                                    (
                                                      .split 132
                                                        (
                                                          .leaf 258 [negLit 19, posLit 87, negLit 1917, negLit 5, posLit 96, negLit 86, negLit 28, negLit 14, posLit 15, posLit 13, posLit 20, posLit 4, negLit 67, posLit 132]
                                                        )
                                                        (
                                                          .leaf 257 [negLit 19, posLit 87, negLit 1917, negLit 5, posLit 96, negLit 86, negLit 28, negLit 14, posLit 15, posLit 13, posLit 20, posLit 4, negLit 67, negLit 132]
                                                        )
                                                    )
                                                )
                                                (
                                                  .leaf 221 [negLit 19, posLit 87, negLit 1917, negLit 5, posLit 96, negLit 86, negLit 28, negLit 14, posLit 15, posLit 13, posLit 20, negLit 4]
                                                )
                                            )
                                        )
                                        (
                                          .split 28
                                            (
                                              .leaf 171 [negLit 19, posLit 87, negLit 1917, negLit 5, posLit 96, negLit 86, posLit 28, negLit 14, posLit 15, posLit 13, negLit 20]
                                            )
                                            (
                                              .leaf 197 [negLit 19, posLit 87, negLit 1917, negLit 5, posLit 96, negLit 86, negLit 28, negLit 14, posLit 15, posLit 13, negLit 20]
                                            )
                                        )
                                    )
                                    (
                                      .split 28
                                        (
                                          .split 20
                                            (
                                              .leaf 170 [negLit 19, posLit 87, negLit 1917, negLit 5, posLit 96, negLit 86, posLit 28, negLit 14, posLit 15, negLit 13, posLit 20]
                                            )
                                            (
                                              .leaf 169 [negLit 19, posLit 87, negLit 1917, negLit 5, posLit 96, negLit 86, posLit 28, negLit 14, posLit 15, negLit 13, negLit 20]
                                            )
                                        )
                                        (
                                          .leaf 136 [negLit 19, posLit 87, negLit 1917, negLit 5, posLit 96, negLit 86, negLit 28, negLit 14, posLit 15, negLit 13]
                                        )
                                    )
                                )
                                (
                                  .split 28
                                    (
                                      .leaf 124 [negLit 19, posLit 87, negLit 1917, negLit 5, posLit 96, negLit 86, posLit 28, negLit 14, negLit 15]
                                    )
                                    (
                                      .leaf 125 [negLit 19, posLit 87, negLit 1917, negLit 5, posLit 96, negLit 86, negLit 28, negLit 14, negLit 15]
                                    )
                                )
                            )
                        )
                    )
                )
                (
                  .split 28
                    (
                      .split 86
                        (
                          .split 1917
                            (
                              .leaf 95 [negLit 19, posLit 87, posLit 1917, negLit 96, negLit 5, posLit 86, posLit 28]
                            )
                            (
                              .leaf 115 [negLit 19, posLit 87, negLit 1917, negLit 5, negLit 96, posLit 86, posLit 28]
                            )
                        )
                        (
                          .split 1917
                            (
                              .leaf 96 [negLit 19, posLit 87, posLit 1917, negLit 96, negLit 5, negLit 86, posLit 28]
                            )
                            (
                              .leaf 116 [negLit 19, posLit 87, negLit 1917, negLit 5, negLit 96, negLit 86, posLit 28]
                            )
                        )
                    )
                    (
                      .split 14
                        (
                          .split 86
                            (
                              .split 1917
                                (
                                  .leaf 99 [negLit 19, posLit 87, posLit 1917, negLit 96, negLit 5, posLit 86, negLit 28, posLit 14]
                                )
                                (
                                  .leaf 120 [negLit 19, posLit 87, negLit 1917, negLit 5, negLit 96, posLit 86, negLit 28, posLit 14]
                                )
                            )
                            (
                              .split 1917
                                (
                                  .leaf 100 [negLit 19, posLit 87, posLit 1917, negLit 96, negLit 5, negLit 86, negLit 28, posLit 14]
                                )
                                (
                                  .leaf 121 [negLit 19, posLit 87, negLit 1917, negLit 5, negLit 96, negLit 86, negLit 28, posLit 14]
                                )
                            )
                        )
                        (
                          .split 15
                            (
                              .split 13
                                (
                                  .split 20
                                    (
                                      .split 86
                                        (
                                          .split 1917
                                            (
                                              .leaf 167 [negLit 19, posLit 87, posLit 1917, negLit 96, negLit 5, posLit 86, negLit 28, negLit 14, posLit 15, posLit 13, posLit 20]
                                            )
                                            (
                                              .leaf 196 [negLit 19, posLit 87, negLit 1917, negLit 5, negLit 96, posLit 86, negLit 28, negLit 14, posLit 15, posLit 13, posLit 20]
                                            )
                                        )
                                        (
                                          .split 4
                                            (
                                              .split 1917
                                                (
                                                  .split 6
                                                    (
                                                      .leaf 264 [negLit 19, posLit 87, posLit 1917, negLit 96, negLit 5, negLit 86, negLit 28, negLit 14, posLit 15, posLit 13, posLit 20, posLit 4, posLit 6]
                                                    )
                                                    (
                                                      .leaf 263 [negLit 19, posLit 87, posLit 1917, negLit 96, negLit 5, negLit 86, negLit 28, negLit 14, posLit 15, posLit 13, posLit 20, posLit 4, negLit 6]
                                                    )
                                                )
                                                (
                                                  .split 67
                                                    (
                                                      .leaf 239 [negLit 19, posLit 87, negLit 1917, negLit 5, negLit 96, negLit 86, negLit 28, negLit 14, posLit 15, posLit 13, posLit 20, posLit 4, posLit 67]
                                                    )
                                                    (
                                                      .split 132
                                                        (
                                                          .leaf 256 [negLit 19, posLit 87, negLit 1917, negLit 5, negLit 96, negLit 86, negLit 28, negLit 14, posLit 15, posLit 13, posLit 20, posLit 4, negLit 67, posLit 132]
                                                        )
                                                        (
                                                          .split 102
                                                            (
                                                              .leaf 262 [negLit 19, posLit 87, negLit 1917, negLit 5, negLit 96, negLit 86, negLit 28, negLit 14, posLit 15, posLit 13, posLit 20, posLit 4, negLit 67, negLit 132, posLit 102]
                                                            )
                                                            (
                                                              .leaf 261 [negLit 19, posLit 87, negLit 1917, negLit 5, negLit 96, negLit 86, negLit 28, negLit 14, posLit 15, posLit 13, posLit 20, posLit 4, negLit 67, negLit 132, negLit 102]
                                                            )
                                                        )
                                                    )
                                                )
                                            )
                                            (
                                              .split 1917
                                                (
                                                  .leaf 212 [negLit 19, posLit 87, posLit 1917, negLit 96, negLit 5, negLit 86, negLit 28, negLit 14, posLit 15, posLit 13, posLit 20, negLit 4]
                                                )
                                                (
                                                  .leaf 220 [negLit 19, posLit 87, negLit 1917, negLit 5, negLit 96, negLit 86, negLit 28, negLit 14, posLit 15, posLit 13, posLit 20, negLit 4]
                                                )
                                            )
                                        )
                                    )
                                    (
                                      .split 86
                                        (
                                          .split 1917
                                            (
                                              .leaf 168 [negLit 19, posLit 87, posLit 1917, negLit 96, negLit 5, posLit 86, negLit 28, negLit 14, posLit 15, posLit 13, negLit 20]
                                            )
                                            (
                                              .leaf 195 [negLit 19, posLit 87, negLit 1917, negLit 5, negLit 96, posLit 86, negLit 28, negLit 14, posLit 15, posLit 13, negLit 20]
                                            )
                                        )
                                        (
                                          .split 1917
                                            (
                                              .leaf 166 [negLit 19, posLit 87, posLit 1917, negLit 96, negLit 5, negLit 86, negLit 28, negLit 14, posLit 15, posLit 13, negLit 20]
                                            )
                                            (
                                              .leaf 194 [negLit 19, posLit 87, negLit 1917, negLit 5, negLit 96, negLit 86, negLit 28, negLit 14, posLit 15, posLit 13, negLit 20]
                                            )
                                        )
                                    )
                                )
                                (
                                  .split 86
                                    (
                                      .split 1917
                                        (
                                          .leaf 281 [negLit 19, posLit 87, posLit 1917, negLit 96, negLit 5, posLit 86, negLit 28, negLit 14, posLit 15, negLit 13]
                                        )
                                        (
                                          .leaf 137 [negLit 19, posLit 87, negLit 1917, negLit 5, negLit 96, posLit 86, negLit 28, negLit 14, posLit 15, negLit 13]
                                        )
                                    )
                                    (
                                      .split 1917
                                        (
                                          .leaf 282 [negLit 19, posLit 87, posLit 1917, negLit 96, negLit 5, negLit 86, negLit 28, negLit 14, posLit 15, negLit 13]
                                        )
                                        (
                                          .leaf 138 [negLit 19, posLit 87, negLit 1917, negLit 5, negLit 96, negLit 86, negLit 28, negLit 14, posLit 15, negLit 13]
                                        )
                                    )
                                )
                            )
                            (
                              .split 86
                                (
                                  .split 1917
                                    (
                                      .leaf 106 [negLit 19, posLit 87, posLit 1917, negLit 96, negLit 5, posLit 86, negLit 28, negLit 14, negLit 15]
                                    )
                                    (
                                      .leaf 126 [negLit 19, posLit 87, negLit 1917, negLit 5, negLit 96, posLit 86, negLit 28, negLit 14, negLit 15]
                                    )
                                )
                                (
                                  .split 1917
                                    (
                                      .leaf 107 [negLit 19, posLit 87, posLit 1917, negLit 96, negLit 5, negLit 86, negLit 28, negLit 14, negLit 15]
                                    )
                                    (
                                      .leaf 127 [negLit 19, posLit 87, negLit 1917, negLit 5, negLit 96, negLit 86, negLit 28, negLit 14, negLit 15]
                                    )
                                )
                            )
                        )
                    )
                )
            )
        )
        (
          .split 1917
            (
              .leaf 0 [negLit 19, negLit 87, posLit 1917]
            )
            (
              .leaf 1 [negLit 19, negLit 87, negLit 1917]
            )
        )
    )

/-- The exact 293-cube list extracted from `theta2610Tree293`. -/
def theta2610GlobalCubes293 : List (List Lit) := theta2610Tree293.leaves

set_option maxRecDepth 8192 in
theorem theta2610_293_cubes_count : theta2610GlobalCubes293.length = 293 := rfl

set_option maxRecDepth 8192 in
theorem theta2610_293_tree_exactPath : theta2610Tree293.exactPathAux [] = true := by decide

/-- **Theorem (Exact Tautology Cover of all 293 Cubes)**:
    Every truth assignment `a : Assign` satisfies at least one of the 293 cubes. -/
theorem theta2610_293_cubes_tautology_cover (a : Assign) :
    ∃ c ∈ theta2610GlobalCubes293, cubeSat a c = true :=
  theta2610Tree293.covers theta2610_293_tree_exactPath a

/-- **Theorem (Pairwise Disjointness of all 293 Cubes — all 42,778 pairs)**:
    No truth assignment satisfies two distinct cubes in `theta2610GlobalCubes293`. -/
theorem theta2610_293_cubes_pairwise_disjoint :
    ∀ (i j : Nat) (hi : i < theta2610GlobalCubes293.length) (hj : j < theta2610GlobalCubes293.length),
      i ≠ j → ∀ a : Assign,
      ¬ (cubeSat a theta2610GlobalCubes293[i] = true ∧ cubeSat a theta2610GlobalCubes293[j] = true) :=
  theta2610Tree293.pairwise_disjoint []
    (theta2610Tree293.exactPath_imp_wellFormed [] theta2610_293_tree_exactPath)

/-- **Global LRAT Composition for $\Theta(2,6,10)$ `rot1`**:
    If each of the 293 cubes appended to `baseDB` admits a verified LRAT refutation,
    then `baseDB` is globally unsatisfiable. -/
theorem theta2610_293_cubes_global_unsat_from_lrat
    (baseDB : ClauseDB)
    (hProofs : ∀ c ∈ theta2610GlobalCubes293,
      ∃ steps : List LratStep, checkLratProof (baseDB ++ cubeUnitClausesFrom (theta2610BaseCnfClauses + 1) c) steps = true) :
    ∀ a : Assign, dbEval a baseDB = false := by
  intro a
  cases hbase : dbEval a baseDB with
  | false => rfl
  | true =>
    exfalso
    obtain ⟨c, hc_mem, hc_sat⟩ := theta2610_293_cubes_tautology_cover a
    obtain ⟨steps, hchk⟩ := hProofs c hc_mem
    have hunsat := checkLratProof_sound (baseDB ++ cubeUnitClausesFrom (theta2610BaseCnfClauses + 1) c) steps hchk a
    rw [dbEval_append, hbase, dbEval_cubeUnitClausesFrom, hc_sat] at hunsat
    exact Bool.noConfusion hunsat


/-- Collect all `(leaf_idx, lits)` pairs in tree traversal order, preserving the original
    JSON partition index (`0..292`) for explicit certificate correspondence. -/
def CubeTree.indexedLeaves : CubeTree → List (Nat × List Lit)
  | .leaf idx lits => [(idx, lits)]
  | .split _ pos neg => pos.indexedLeaves ++ neg.indexedLeaves

/-- Explicit correspondence between tree traversal order and original `leaf_idx` (`0..292`)
    in `theta2610_lrat_293_of_293_COMPLETE.json`. -/
def theta2610IndexedLeaves293 : List (Nat × List Lit) := theta2610Tree293.indexedLeaves

set_option maxRecDepth 8192 in
theorem theta2610_indexed_leaves_map_snd :
    theta2610IndexedLeaves293.map Prod.snd = theta2610GlobalCubes293 := by
  decide

/-- Append a cube's unit clauses onto a `FastClauseDB` (matching the CLI leaf CNF construction). -/
def appendCubeUnitsFast (db : FastClauseDB) (c : List Lit) : FastClauseDB :=
  c.foldl (fun acc lit => acc.push (some [lit])) db

private theorem fastDbEval_push_unit {a : Assign} {db : FastClauseDB} {lit : Lit}
    (hdb : fastDbEval a db) (hlit : Lit.eval a lit = true) :
    fastDbEval a (db.push (some [lit])) := by
  intro id cl hget
  by_cases hlt : id < db.size
  · have hpush : (db.push (some [lit]))[id]? = db[id]? :=
      (Array.getElem?_push_lt hlt).trans (Array.getElem?_eq_getElem hlt).symm
    rw [hpush] at hget
    exact hdb id cl hget
  · by_cases heq : id = db.size
    · subst heq
      rw [Array.getElem?_push_size] at hget
      injection hget with hopt
      injection hopt with hcl
      subst hcl
      simp [Clause.eval, hlit]
    · have hgt : db.size < id := by omega
      have hnone : (db.push (some [lit]))[id]? = none := by
        apply Array.getElem?_eq_none
        simp
        omega
      rw [hnone] at hget
      cases hget

theorem fastDbEval_appendCubeUnitsFast {a : Assign} (db : FastClauseDB) (c : List Lit)
    (hdb : fastDbEval a db) (hc : cubeSat a c = true) :
    fastDbEval a (appendCubeUnitsFast db c) := by
  induction c generalizing db with
  | nil => exact hdb
  | cons lit rest ih =>
    simp only [cubeSat, List.all_cons, Bool.and_eq_true] at hc
    exact ih (db.push (some [lit])) (fastDbEval_push_unit hdb hc.1) hc.2

/-- **Global Semantic UNSAT Composition over `FastClauseDB`**:
    Directly composes `theta2610_293_cubes_tautology_cover` with semantic per-leaf UNSAT
    (the exact postcondition of `verifyLratBytesFast_sound` from `LratVerifyFast.lean`). -/
theorem theta2610_293_cubes_global_unsat_fast
    (baseDB : FastClauseDB)
    (hLeafUnsat : ∀ c ∈ theta2610GlobalCubes293,
      ∀ a : Assign, ¬ fastDbEval a (appendCubeUnitsFast baseDB c)) :
    ∀ a : Assign, ¬ fastDbEval a baseDB := by
  intro a hbase
  obtain ⟨c, hc_mem, hc_sat⟩ := theta2610_293_cubes_tautology_cover a
  exact hLeafUnsat c hc_mem a (fastDbEval_appendCubeUnitsFast baseDB c hbase hc_sat)

end Db666

import Db666Verify.Theta2610CubeCover293

/-!
# Theta288CubeCover34: Kernel-Verified 34-Leaf Partition & Global LRAT Composition

Formalizes the exact 34-leaf adaptive cube-and-conquer partition of $\Theta(2,8,8)$ `rot1`
from `theta288_34_cnf_lrat_manifest.json` (`Theta_2_8_8_rot1.cnf` + `12,435` audited `(T)`
odd-cycle parity cuts = `103,161` vars, `497,288` clauses) in pure Lean 4 core (`0 sorry`,
`0` custom axioms, `0 native_decide`, `0` warnings):

1. **Exact 34-Leaf Binary Decision Tree (`theta288Tree34`)**:
   Every leaf carries its exact manifest index (`0..33`) and literal list.
2. **Kernel-Verified Completeness & Pairwise Disjointness**:
   - `theta288_34_cubes_count`: `theta288GlobalCubes34.length = 34`.
   - `theta288_34_cubes_tautology_cover`: every assignment `a : Assign` satisfies at least
     one of the 34 cubes.
   - `theta288_34_cubes_pairwise_disjoint`: no assignment satisfies two distinct cubes
     (all `561` pairs proved disjoint by structural induction on `CubeTree`).
3. **Global LRAT Composition (`theta288_34_cubes_global_unsat_fast` / `_from_lrat`)**:
   Composes `theta288_34_cubes_tautology_cover` with per-leaf verified LRAT UNSAT proofs.
-/

namespace Db666

/-- Base CNF variable count for `Theta_2_8_8_rot1.cnf` + `12,435` `(T)` cuts (`p cnf 103161 497288`). -/
def theta288BaseCnfVars : Nat := 103161

/-- Augmented CNF clause count (`484,853` base + `12,435` audited universal `(T)` cuts). -/
def theta288BaseCnfClauses : Nat := 497288

/-- Exact 34-leaf binary decision tree matching `theta288_34_cnf_lrat_manifest.json`. -/
def theta288Tree34 : CubeTree :=
  .split 21
  (.split 104
    (.split 1928
      (.leaf 0 [posLit 21, posLit 104, posLit 1928])
      (.leaf 1 [posLit 21, posLit 104, negLit 1928]))
    (.split 1928
      (.leaf 2 [posLit 21, negLit 104, posLit 1928])
      (.leaf 3 [posLit 21, negLit 104, negLit 1928])))
  (.split 104
    (.split 1928
      (.split 111
        (.split 103
          (.split 78
            (.leaf 6 [negLit 21, posLit 104, posLit 1928, posLit 111, posLit 103, posLit 78])
            (.leaf 7 [negLit 21, posLit 104, posLit 1928, posLit 111, posLit 103, negLit 78]))
          (.split 78
            (.split 28
              (.split 14
                (.leaf 8 [negLit 21, posLit 104, posLit 1928, posLit 111, negLit 103, posLit 78, posLit 28, posLit 14])
                (.leaf 9 [negLit 21, posLit 104, posLit 1928, posLit 111, negLit 103, posLit 78, posLit 28, negLit 14]))
              (.split 14
                (.leaf 10 [negLit 21, posLit 104, posLit 1928, posLit 111, negLit 103, posLit 78, negLit 28, posLit 14])
                (.leaf 11 [negLit 21, posLit 104, posLit 1928, posLit 111, negLit 103, posLit 78, negLit 28, negLit 14])))
            (.split 28
              (.split 14
                (.leaf 12 [negLit 21, posLit 104, posLit 1928, posLit 111, negLit 103, negLit 78, posLit 28, posLit 14])
                (.leaf 13 [negLit 21, posLit 104, posLit 1928, posLit 111, negLit 103, negLit 78, posLit 28, negLit 14]))
              (.split 14
                (.leaf 14 [negLit 21, posLit 104, posLit 1928, posLit 111, negLit 103, negLit 78, negLit 28, posLit 14])
                (.leaf 15 [negLit 21, posLit 104, posLit 1928, posLit 111, negLit 103, negLit 78, negLit 28, negLit 14])))))
        (.split 103
          (.split 78
            (.leaf 16 [negLit 21, posLit 104, posLit 1928, negLit 111, posLit 103, posLit 78])
            (.leaf 17 [negLit 21, posLit 104, posLit 1928, negLit 111, posLit 103, negLit 78]))
          (.split 78
            (.leaf 18 [negLit 21, posLit 104, posLit 1928, negLit 111, negLit 103, posLit 78])
            (.leaf 19 [negLit 21, posLit 104, posLit 1928, negLit 111, negLit 103, negLit 78]))))
      (.split 111
        (.split 103
          (.split 78
            (.leaf 20 [negLit 21, posLit 104, negLit 1928, posLit 111, posLit 103, posLit 78])
            (.leaf 21 [negLit 21, posLit 104, negLit 1928, posLit 111, posLit 103, negLit 78]))
          (.split 78
            (.split 28
              (.split 14
                (.leaf 22 [negLit 21, posLit 104, negLit 1928, posLit 111, negLit 103, posLit 78, posLit 28, posLit 14])
                (.leaf 23 [negLit 21, posLit 104, negLit 1928, posLit 111, negLit 103, posLit 78, posLit 28, negLit 14]))
              (.split 14
                (.leaf 24 [negLit 21, posLit 104, negLit 1928, posLit 111, negLit 103, posLit 78, negLit 28, posLit 14])
                (.leaf 25 [negLit 21, posLit 104, negLit 1928, posLit 111, negLit 103, posLit 78, negLit 28, negLit 14])))
            (.split 28
              (.split 14
                (.leaf 26 [negLit 21, posLit 104, negLit 1928, posLit 111, negLit 103, negLit 78, posLit 28, posLit 14])
                (.leaf 27 [negLit 21, posLit 104, negLit 1928, posLit 111, negLit 103, negLit 78, posLit 28, negLit 14]))
              (.split 14
                (.leaf 28 [negLit 21, posLit 104, negLit 1928, posLit 111, negLit 103, negLit 78, negLit 28, posLit 14])
                (.leaf 29 [negLit 21, posLit 104, negLit 1928, posLit 111, negLit 103, negLit 78, negLit 28, negLit 14])))))
        (.split 103
          (.split 78
            (.leaf 30 [negLit 21, posLit 104, negLit 1928, negLit 111, posLit 103, posLit 78])
            (.leaf 31 [negLit 21, posLit 104, negLit 1928, negLit 111, posLit 103, negLit 78]))
          (.split 78
            (.leaf 32 [negLit 21, posLit 104, negLit 1928, negLit 111, negLit 103, posLit 78])
            (.leaf 33 [negLit 21, posLit 104, negLit 1928, negLit 111, negLit 103, negLit 78])))))
    (.split 1928
      (.leaf 4 [negLit 21, negLit 104, posLit 1928])
      (.leaf 5 [negLit 21, negLit 104, negLit 1928])))

/-- The exact 34-cube list extracted from `theta288Tree34`. -/
def theta288GlobalCubes34 : List (List Lit) := theta288Tree34.leaves

theorem theta288_34_cubes_count : theta288GlobalCubes34.length = 34 := rfl

theorem theta288_34_tree_exactPath : theta288Tree34.exactPathAux [] = true := by decide

theorem theta288_34_tree_wellFormed : theta288Tree34.wellFormedAux [] = true := by decide

/-- **Theorem (Exact Tautology Cover of all 34 Cubes)**:
    Every truth assignment `a : Assign` satisfies at least one of the 34 cubes. -/
theorem theta288_34_cubes_tautology_cover (a : Assign) :
    ∃ c ∈ theta288GlobalCubes34, cubeSat a c = true :=
  theta288Tree34.covers theta288_34_tree_exactPath a

/-- **Theorem (Pairwise Disjointness of all 34 Cubes — all 561 pairs)**:
    No truth assignment satisfies two distinct cubes in `theta288GlobalCubes34`. -/
theorem theta288_34_cubes_pairwise_disjoint :
    ∀ (i j : Nat) (hi : i < theta288GlobalCubes34.length) (hj : j < theta288GlobalCubes34.length),
      i ≠ j → ∀ a : Assign,
      ¬ (cubeSat a theta288GlobalCubes34[i] = true ∧ cubeSat a theta288GlobalCubes34[j] = true) :=
  theta288Tree34.pairwise_disjoint [] theta288_34_tree_wellFormed

/-- Explicit correspondence between tree traversal order and original `index` (`0..33`)
    in `theta288_34_cnf_lrat_manifest.json`. -/
def theta288IndexedLeaves34 : List (Nat × List Lit) := theta288Tree34.indexedLeaves

theorem theta288_indexed_leaves_map_snd :
    theta288IndexedLeaves34.map Prod.snd = theta288GlobalCubes34 := by
  decide

/-- **Global Semantic UNSAT Composition over `FastClauseDB` for $\Theta(2,8,8)$ `rot1`**:
    Directly composes `theta288_34_cubes_tautology_cover` with semantic per-leaf UNSAT
    (the exact postcondition of `verifyLratBytesFast_sound` from `LratVerifyFast.lean`). -/
theorem theta288_34_cubes_global_unsat_fast
    (baseDB : FastClauseDB)
    (hLeafUnsat : ∀ c ∈ theta288GlobalCubes34,
      ∀ a : Assign, ¬ fastDbEval a (appendCubeUnitsFast baseDB c)) :
    ∀ a : Assign, ¬ fastDbEval a baseDB := by
  intro a hbase
  obtain ⟨c, hc_mem, hc_sat⟩ := theta288_34_cubes_tautology_cover a
  exact hLeafUnsat c hc_mem a (fastDbEval_appendCubeUnitsFast baseDB c hbase hc_sat)

/-- **Global LRAT Composition over List `ClauseDB` for $\Theta(2,8,8)$ `rot1`**. -/
theorem theta288_34_cubes_global_unsat_from_lrat
    (baseDB : ClauseDB)
    (hProofs : ∀ c ∈ theta288GlobalCubes34,
      ∃ steps : List LratStep,
        checkLratProof (baseDB ++ cubeUnitClausesFrom (theta288BaseCnfClauses + 1) c) steps = true) :
    ∀ a : Assign, dbEval a baseDB = false := by
  intro a
  cases hbase : dbEval a baseDB with
  | false => rfl
  | true =>
    exfalso
    obtain ⟨c, hc_mem, hc_sat⟩ := theta288_34_cubes_tautology_cover a
    obtain ⟨steps, hchk⟩ := hProofs c hc_mem
    have hunsat := checkLratProof_sound (baseDB ++ cubeUnitClausesFrom (theta288BaseCnfClauses + 1) c) steps hchk a
    rw [dbEval_append, hbase, dbEval_cubeUnitClausesFrom, hc_sat] at hunsat
    exact Bool.noConfusion hunsat

end Db666

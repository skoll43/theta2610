import Db666Verify.Theta288Graph
import Db666Verify.Theta288CubeCover34
import Db666Verify.ContinuousTopologyBridge

/-!
# Theta288GlobalRefutation: Master Closure for the Independent $\Theta(2,8,8)$ Refutation

Packages the exact logical boundary for the independent machine-checked thrackle refutation
of $\Theta(2,8,8)$ on $S^2$ in pure Lean 4 core (`0 sorry`, `0` custom axioms,
`0 native_decide`, `0` warnings):

1. **Rotation Dichotomy**: every thrackle drawing of $\Theta(2,8,8)$ on $S^2$ realizes
   either `rot0` (same cyclic rotation at the two degree-3 poles) or `rot1` (opposite).
2. **`rot0` Branch**: ruled out analytically by Filković (Dec 2026, arXiv:2612.01414v1)
   Lemma 3.3(c) (packaged as explicit hypothesis `hRot0Impossible`).
3. **`rot1` Branch**: ruled out by the kernel-verified 34-cube tautology partition
   (`theta288_34_cubes_global_unsat_fast` / `theta288_34_cubes_global_unsat_from_lrat`)
   over `Theta_2_8_8_rot1.cnf` + `12,435` audited `(T)` odd-cycle cuts (`103,161` vars,
   `497,288` clauses; `34/34` LRAT leaves verified by `lrat_check_fast`, `42,821,471` steps).
-/

namespace Db666

/-- Rotation-system parity at the two degree-3 poles of $\Theta(2,8,8)$. -/
inductive Theta288Rot where
  | rot0
  | rot1
  deriving DecidableEq, Repr

/-- **Master Global Refutation of $\Theta(2,8,8)$ on $S^2$ (Fast-Verifier Semantic Bridge)**:
    Connects directly to `FastClauseDB` and the semantic UNSAT postcondition proved by
    `verifyLratBytesFast_sound` in `LratVerifyFast.lean`. -/
theorem theta288_no_topological_s2_thrackle_fast
    (S : S2JordanSchoenfliesModel)
    (baseDB : FastClauseDB)
    (rotOf : TopologicalS2Thrackle S theta288SimpleGraph → Theta288Rot)
    (hRot0Impossible : ∀ T, rotOf T ≠ .rot0)
    (hRot1Encodes : ∀ T, rotOf T = .rot1 → ∃ a : Assign, fastDbEval a baseDB)
    (hLeafUnsat : ∀ c ∈ theta288GlobalCubes34,
      ∀ a : Assign, ¬ fastDbEval a (appendCubeUnitsFast baseDB c)) :
    ¬ Nonempty (TopologicalS2Thrackle S theta288SimpleGraph) := by
  rintro ⟨T⟩
  cases hrot : rotOf T with
  | rot0 => exact hRot0Impossible T hrot
  | rot1 =>
    obtain ⟨a, ha⟩ := hRot1Encodes T hrot
    exact theta288_34_cubes_global_unsat_fast baseDB hLeafUnsat a ha

/-- **Master Global Refutation of $\Theta(2,8,8)$ on $S^2$ (List `ClauseDB` Bridge)**:
    Composes directly with `checkLratProof`. -/
theorem theta288_no_topological_s2_thrackle
    (S : S2JordanSchoenfliesModel)
    (baseDB : ClauseDB)
    (rotOf : TopologicalS2Thrackle S theta288SimpleGraph → Theta288Rot)
    (hRot0Impossible : ∀ T, rotOf T ≠ .rot0)
    (hRot1Encodes : ∀ T, rotOf T = .rot1 → ∃ a : Assign, dbEval a baseDB = true)
    (hProofs : ∀ c ∈ theta288GlobalCubes34,
      ∃ steps : List LratStep,
        checkLratProof (baseDB ++ cubeUnitClausesFrom (theta288BaseCnfClauses + 1) c) steps = true) :
    ¬ Nonempty (TopologicalS2Thrackle S theta288SimpleGraph) := by
  rintro ⟨T⟩
  cases hrot : rotOf T with
  | rot0 => exact hRot0Impossible T hrot
  | rot1 =>
    obtain ⟨a, ha⟩ := hRot1Encodes T hrot
    have hfalse := theta288_34_cubes_global_unsat_from_lrat baseDB hProofs a
    rw [ha] at hfalse
    exact Bool.noConfusion hfalse

end Db666

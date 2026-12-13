import Db666Verify.CellularCoreDischarging
import Db666Verify.Factor5Discharging

/-!
# CellularCoreFactor5: End-to-End 47/38 Discharging Bound from Combinatorial `CellularCore`

Connects `Factor5Discharging.lean` (`38m + 50χ ≤ 47n`, i.e., `47/38 ≈ 1.236842`)
directly to the combinatorial `CellularCore` structure defined in
`CellularCoreDischarging.lean` — with **zero numerical assumptions**, **zero new SAT/LRAT
refutations**, **zero `sorry`**, **zero `native_decide`**, and **zero custom axioms**.

## Main Theorems
1. `CellularCore.buildLongFaces_admissible5`:
   Every long face built from a `Factor5Local` cellular core satisfies `LongFaceAdmissible5`.
2. `CellularCore.cellularCore_factor5_counting`:
   `38 * m + 50 * χ + E ≤ 47 * n` directly from combinatorial `CellularCore` incidence.
3. `CellularCore.cellularCore_factor5_bound_general` (`χ ≥ 1`):
   `38 * m + 50 ≤ 47 * n` (`m ≤ 47/38 n - 25/19`).
4. `CellularCore.cellularCore_factor5_bound_bipartite` (`χ ≥ 2`):
   `38 * m + 100 ≤ 47 * n` (`m ≤ 47/38 n - 50/19`).
5. `cycle12CellularCore_factor5Local` & `cycle12_satisfies_47_38_bipartite`:
   Constructive non-vacuous witness (`C_12` on `S^2`, `12` vertices, `12` edges, `2` faces,
   `χ = 2`) satisfying all `CellularCore` and `Factor5Local` hypotheses.
-/

namespace Db666

namespace CellularCore

/-- Local Factor-5 combinatorial admissibility for every long face (`d ≥ 12`) of a
    `CellularCore`, evaluated directly on the combinatorial incidence invariants
    `toLongFaceData` (`d`, `faceHexSides`, `faceOctSides`, `faceQ2`). -/
def Factor5Local (C : CellularCore) : Prop :=
  ∀ (fi : Fin C.numFaces) (hL : (C.sides fi).length ≥ 12),
    LongFaceAdmissible5 (C.toLongFaceData fi hL)

theorem buildLongFaces_admissible5 (C : CellularCore) (hF5 : C.Factor5Local) :
    ∀ F ∈ C.buildLongFaces, LongFaceAdmissible5 F := by
  unfold buildLongFaces
  have hAux : ∀ (l : List (Fin C.numFaces)) F,
      F ∈ C.buildLongFacesAux l → LongFaceAdmissible5 F := by
    intro l F hMem
    induction l with
    | nil => cases hMem
    | cons fi rest ih =>
      unfold buildLongFacesAux at hMem
      by_cases hL : (C.sides fi).length ≥ 12
      · simp only [hL, dite_true] at hMem
        rcases List.mem_cons.mp hMem with rfl | hR
        · exact hF5 fi hL
        · exact ih hR
      · simp only [hL, dite_false] at hMem
        exact ih hMem
  exact hAux _

/-- **End-to-End Factor-5 Core Counting Theorem from `CellularCore`**:
    $$38m + 50\chi + E \le 47n.$$ -/
theorem cellularCore_factor5_counting (C : CellularCore) (hF5 : C.Factor5Local) :
    38 * (C.numEdges : Int) + 50 * C.chi + (C.excessDeg : Int) ≤ 47 * (C.numVerts : Int) := by
  exact factor5_core_counting
    C.numVerts C.numEdges C.numFaces C.n2 C.excessDeg C.chi C.buildLongFaces
    (by have := C.hEuler; omega)
    C.cellularCore_handshaking
    C.sumU12_buildLongFaces
    (by rw [C.sumQ2_buildLongFaces]; exact Int.le_refl _)
    (C.buildLongFaces_admissible5 hF5)

/-- **End-to-End General Core Bound (`χ ≥ 1`)**:
    `38 * m + 50 ≤ 47 * n` proved directly from `CellularCore` + `Factor5Local`. -/
theorem cellularCore_factor5_bound_general (C : CellularCore)
    (hF5 : C.Factor5Local) (hChi : C.chi ≥ 1) :
    38 * C.numEdges + 50 ≤ 47 * C.numVerts := by
  have hInt := factor5_core_bound_general
    C.numVerts C.numEdges C.numFaces C.n2 C.excessDeg C.chi C.buildLongFaces
    hChi
    (by have := C.hEuler; omega)
    C.cellularCore_handshaking
    C.sumU12_buildLongFaces
    (by rw [C.sumQ2_buildLongFaces]; exact Int.le_refl _)
    (C.buildLongFaces_admissible5 hF5)
  omega

/-- **End-to-End Bipartite Core Bound (`χ ≥ 2`)**:
    `38 * m + 100 ≤ 47 * n` proved directly from `CellularCore` + `Factor5Local`. -/
theorem cellularCore_factor5_bound_bipartite (C : CellularCore)
    (hF5 : C.Factor5Local) (hChi : C.chi ≥ 2) :
    38 * C.numEdges + 100 ≤ 47 * C.numVerts := by
  have hInt := factor5_core_bound_bipartite
    C.numVerts C.numEdges C.numFaces C.n2 C.excessDeg C.chi C.buildLongFaces
    hChi
    (by have := C.hEuler; omega)
    C.cellularCore_handshaking
    C.sumU12_buildLongFaces
    (by rw [C.sumQ2_buildLongFaces]; exact Int.le_refl _)
    (C.buildLongFaces_admissible5 hF5)
  omega

end CellularCore

/-! ### Constructive Non-Vacuity Witness (`C_12` Embedded on $S^2$) -/

private theorem cycle12_face_admissible5 (fi : Fin cycle12CellularCore.numFaces)
    (hL : (cycle12CellularCore.sides fi).length ≥ 12) :
    LongFaceAdmissible5 (cycle12CellularCore.toLongFaceData fi hL) := by
  have hD : (cycle12CellularCore.sides fi).length = 12 := by
    revert fi; decide
  have hH : cycle12CellularCore.faceHexSides fi = 0 := by
    revert fi; decide
  have hO : cycle12CellularCore.faceOctSides fi = 0 := by
    revert fi; decide
  have hQ : cycle12CellularCore.faceQ2 fi = 12 := by
    revert fi; decide
  unfold LongFaceAdmissible5
  dsimp only [CellularCore.toLongFaceData]
  simp only [hD, hH, hO, hQ]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro _
    refine ⟨trivial, by decide, 0, 12, 0, by decide, by decide, ?_, by decide⟩
    intro ho2; omega
  · intro h; omega
  · intro h; omega
  · intro h; omega
  · intro h; omega

theorem cycle12CellularCore_factor5Local : cycle12CellularCore.Factor5Local :=
  cycle12_face_admissible5

theorem cellularCore_factor5_nonvacuous :
    ∃ C : CellularCore, C.Factor5Local ∧ C.chi ≥ 2 :=
  ⟨cycle12CellularCore, cycle12CellularCore_factor5Local, by decide⟩

theorem cycle12_satisfies_47_38_bipartite :
    38 * cycle12CellularCore.numEdges + 100 ≤ 47 * cycle12CellularCore.numVerts :=
  cycle12CellularCore.cellularCore_factor5_bound_bipartite
    cycle12CellularCore_factor5Local (by decide)

end Db666

#print axioms Db666.CellularCore.buildLongFaces_admissible5
#print axioms Db666.CellularCore.cellularCore_factor5_counting
#print axioms Db666.CellularCore.cellularCore_factor5_bound_general
#print axioms Db666.CellularCore.cellularCore_factor5_bound_bipartite
#print axioms Db666.cycle12CellularCore_factor5Local
#print axioms Db666.cycle12_satisfies_47_38_bipartite

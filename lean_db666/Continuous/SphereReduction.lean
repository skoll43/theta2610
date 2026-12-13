import SphereRealization

/-!
# The sphere prefix and the remaining SAT obligations

The hypothesis for later clauses can use the drawing and its normalized
chart. It has access to the satisfying assignment already produced for K
and D2. It supplies only an extension for the remaining clauses.
-/

namespace Db666.D2Geometry

open KCompare KSignedSum ContinuousCrossingOrder

namespace SphereReduction

def nextVar : ℕ := max 1939 (prefixNext false (PairFamily.archivedCuts false))

def Covers (db : FastClauseDB) (rest : CNF) : Prop :=
  ∀ (i : ℕ) (c : Clause), db[i]? = some (some c) → c ∈ archivedPrefix ++ rest

def Leaves (db : FastClauseDB) : Prop :=
  ∀ c ∈ theta2610GlobalCubes293, ∀ a : Assign, ¬ fastDbEval a (appendCubeUnitsFast db c)

def ExtendsRest (a : Assign) (rest : CNF) : Prop :=
  ∀ g, Agrees 1939 a g → archivedPrefix.eval g = true →
    ∃ b, Agrees nextVar g b ∧ rest.eval b = true

theorem fast_model {db : FastClauseDB} {rest : CNF} {a : Assign}
    (cover : Covers db rest) (prefixModel : PrefixModel a) (ext : ExtendsRest a rest) :
    ∃ b, Agrees 1939 a b ∧ fastDbEval b db := by
  obtain ⟨g,fix,sat,below⟩ := prefixModel
  obtain ⟨b,keep,ok⟩ := ext g fix sat
  have bound : ClausesBelow nextVar archivedPrefix := below.mono (le_max_right ..)
  have all := (append_iff b archivedPrefix rest).mpr ⟨(bound.congr keep).trans sat,ok⟩
  have first : 1939 ≤ nextVar := le_max_left ..
  exact ⟨b,keep_next fix first keep,fun i c hi => clause_eval_of_mem all (cover i c hi)⟩

theorem exclude {db : FastClauseDB} {rest : CNF} {a : Assign}
    (cover : Covers db rest) (leaves : Leaves db)
    (prefixModel : PrefixModel a) (ext : ExtendsRest a rest) : False := by
  obtain ⟨b,_,sat⟩ := fast_model cover prefixModel ext
  exact theta2610_293_cubes_global_unsat_fast db leaves b sat

/-- No hypotheses on the stored pole permutation, chain traversal, or
K and D2 readings. Coverage, later clauses and leaf UNSAT are explicit. -/
theorem no_concrete (db : FastClauseDB) (rest : CNF)
    (cover : Covers db rest) (leaves : Leaves db)
    (tail : ∀ T : TopologicalS2Thrackle Concrete.model theta2610SimpleGraph,
      ∀ A : PlaneFamily (Concrete.parameters T),
      (A.system (Concrete.exactArcs T)).TurnPoles false →
      ExtendsRest (A.continuousPrimary (Concrete.exactArcs T) (Concrete.alternating A)) rest) :
    ¬ Nonempty (TopologicalS2Thrackle Concrete.model theta2610SimpleGraph) := by
  rintro ⟨T⟩
  obtain ⟨A,_,poles,sat⟩ := Concrete.theta_prefix T
  exact exclude cover leaves sat (tail T A poles)

/-- The remaining encoding work for the concrete sphere suffices for
every realization, without any additional checks on its abstract darts. -/
theorem no_realized {S : S2JordanSchoenfliesModel} (R : SphereRealization S)
    (db : FastClauseDB) (rest : CNF) (cover : Covers db rest) (leaves : Leaves db)
    (tail : ∀ T : TopologicalS2Thrackle Concrete.model theta2610SimpleGraph,
      ∀ A : PlaneFamily (Concrete.parameters T),
      (A.system (Concrete.exactArcs T)).TurnPoles false →
      ExtendsRest (A.continuousPrimary (Concrete.exactArcs T) (Concrete.alternating A)) rest) :
    ¬ Nonempty (TopologicalS2Thrackle S theta2610SimpleGraph) := by
  rintro ⟨T⟩
  exact no_concrete db rest cover leaves tail ⟨R.drawing T⟩

end SphereReduction
end Db666.D2Geometry

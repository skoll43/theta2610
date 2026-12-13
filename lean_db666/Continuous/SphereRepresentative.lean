import SphereReduction

/-!
# A reduction allowing a choice of drawing before the SAT extension

Symmetry and R-III can select representatives. Their justification
may therefore choose another drawing, and only that drawing has to
extend to the later clauses. When these clauses avoid all earlier
auxiliaries, agreement on the primary variables alone suffices.
-/

namespace Db666.D2Geometry.SphereReduction

open KCompare KSignedSum ContinuousCrossingOrder

def Separate (rest : CNF) : Prop :=
  ∀ c ∈ rest, ∀ l ∈ c, l.var < 1939 ∨ nextVar ≤ l.var

theorem splice {rest : CNF} (sep : Separate rest) {a b : Assign}
    (common : Agrees 1939 a b) (sat : rest.eval b = true) : ExtendsRest a rest := by
  intro g fix _
  let f : Assign := fun n => if n < nextVar then g n else b n
  refine ⟨f,fun i hi => ite_eq_left hi,?_⟩
  refine (EncoderCircuit.cnf_eval_congr f b rest ?_).trans sat
  intro c hc l hl
  dsimp only [f]
  split
  · rename_i lt
    have small := (sep c hc l hl).resolve_right (not_le.mpr lt)
    exact (fix _ small).trans (common _ small).symm
  · rfl

abbrev Drawing := TopologicalS2Thrackle Concrete.model theta2610SimpleGraph

/-- Any initial drawing gives at least one representative satisfying Q
in a chart normalized at pole 0. Neither prefix SAT nor a prescribed
order at pole 1 is part of this obligation. -/
def Selects (Q : Assign → Prop) : Prop :=
  Nonempty Drawing → ∃ U : Drawing, ∃ A : PlaneFamily (Concrete.parameters U),
    (A.system (Concrete.exactArcs U)).PoleTurn false 0 0 2 8 ∧
    Q (A.continuousPrimary (Concrete.exactArcs U) (Concrete.alternating A))

theorem select_all : Selects (fun _ => True) := by
  rintro ⟨T⟩
  obtain ⟨A,_,poles,_⟩ := Concrete.theta_prefix T
  exact ⟨T,A,poles.1,trivial⟩

theorem no_representative (db : FastClauseDB) (rest : CNF) (Q : Assign → Prop)
    (cover : Covers db rest) (leaves : Leaves db) (choose : Selects Q)
    (tail : ∀ a, Q a → ExtendsRest a rest) : ¬ Nonempty Drawing := by
  intro drawing
  obtain ⟨T,A,pole,good⟩ := choose drawing
  have sat := A.prefix_of_first (Concrete.exactArcs T) (Concrete.alternating A) pole
  exact exclude cover leaves sat.2 (tail _ good)

theorem no_separate (db : FastClauseDB) (rest : CNF) (Q : Assign → Prop)
    (cover : Covers db rest) (leaves : Leaves db) (choose : Selects Q)
    (sep : Separate rest) (tail : ∀ a, Q a → ∃ b, Agrees 1939 a b ∧ rest.eval b = true) :
    ¬ Nonempty Drawing := by
  apply no_representative db rest Q cover leaves choose
  intro a h
  obtain ⟨b,same,sat⟩ := tail a h
  exact splice sep same sat

end Db666.D2Geometry.SphereReduction

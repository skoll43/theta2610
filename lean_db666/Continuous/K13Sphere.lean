import K13Solution

/-!
# An unconditional implication for the concrete sphere

Use the same primary assignment as the smaller prefix. The two pole
orders were already derived there. Reversing the abstract permutation,
when necessary, changes neither the curves nor the crossing pattern.
-/

namespace Db666.D2Geometry

open ContinuousCrossingOrder KSignedSum K13

variable {S : S2JordanSchoenfliesModel} [TopologicalSpace S.Point]
variable {T : TopologicalS2Thrackle S theta2610SimpleGraph} {P : ParameterizedEdges T}

namespace PlaneFamily

variable (A : PlaneFamily P) (h : ExactArcs T)

theorem oriented_k13 (alt : A.Alternating h) (ori : (extractTheta2610PoleBits T).1 = false)
    (poles : (A.system h).TurnPoles false) (pre : PrefixModel (A.continuousPrimary h alt)) :
    K13.Model (A.continuousPrimary h alt) := by
  obtain ⟨R,rep,E,paths,_,⟨C⟩⟩ := A.regularize h alt zero_lt_one
  have actual : (A.system h).TurnPoles (extractTheta2610PoleBits T).1 := ori.symm ▸ poles
  have turns : E.Poles :=
    ⟨A.order_of_turn h rep paths actual.1,A.order_of_turn h rep paths actual.2⟩
  obtain ⟨_,_,_,_,_,marks⟩ := C.common_cuts R.exact turns
  obtain ⟨L⟩ := marked_chord_table R.exact marks
  rw [A.continuousPrimary_eq h alt rep paths C] at pre ⊢
  exact K13.from_table ori pre L

theorem k13_of_first (alt : A.Alternating h)
    (first : (A.system h).PoleTurn false 0 0 2 8) :
    (A.system h).TurnPoles false ∧ K13.Model (A.continuousPrimary h alt) := by
  obtain ⟨poles,pre⟩ := A.prefix_of_first h alt first
  refine ⟨poles,?_⟩
  cases ori : (extractTheta2610PoleBits T).1 with
  | false => exact A.oriented_k13 h alt ori poles pre
  | true =>
    have rev : (extractTheta2610PoleBits (reversed T)).1 = false := by
      rw [reversed_first,ori]; rfl
    exact A.reverseDarts.oriented_k13 h alt rev poles pre

end PlaneFamily

def GeometricK13 (P : ParameterizedEdges T) (h : ExactArcs T) : Prop :=
  ∃ A : PlaneFamily P, ∃ alt : A.Alternating h, (A.system h).TurnPoles false ∧
    K13.Model (A.continuousPrimary h alt)

theorem GeometricPrefix.k13 {h : ExactArcs T} (pre : GeometricPrefix P h) :
    GeometricK13 P h := by
  obtain ⟨A,alt,poles,_⟩ := pre
  exact ⟨A,alt,A.k13_of_first h alt poles.1⟩

theorem Concrete.theta_k13 (U : TopologicalS2Thrackle Concrete.model theta2610SimpleGraph) :
    GeometricK13 (Concrete.parameters U) (Concrete.exactArcs U) :=
  (Concrete.theta_prefix U).k13

theorem Concrete.theta_sat_k13 (U : TopologicalS2Thrackle Concrete.model theta2610SimpleGraph) :
    ∃ a : Assign, K13.fullPrefix.eval a = true := by
  obtain ⟨_,_,_,_,_,a,_,sat⟩ := Concrete.theta_k13 U
  exact ⟨a,sat⟩

theorem SphereRealization.theta_k13 {W : S2JordanSchoenfliesModel} (R : SphereRealization W)
    (U : TopologicalS2Thrackle W theta2610SimpleGraph) :
    letI := R.topology
    GeometricK13 (R.parameters U) (R.exact U) :=
  letI := R.topology
  (R.theta_prefix U).k13

namespace SphereReduction

/-- The remaining clauses may choose a representative. They need only
share the 1,938 primary values, as verified by the layout check. -/
theorem checked_k13 (db : FastClauseDB) (rest : CNF) (Q : Assign → Prop)
    (ok : K13.layout db rest = true) (leaves : Leaves db) (choose : Selects Q)
    (tail : ∀ a, Q a → ∃ b, Agrees 1939 a b ∧ rest.eval b = true) :
    ¬ Nonempty Drawing := by
  intro drawing
  obtain ⟨U,A,first,good⟩ := choose drawing
  have model := (A.k13_of_first (Concrete.exactArcs U) (Concrete.alternating A) first).2
  obtain ⟨_,keep,sat⟩ := tail _ good
  obtain ⟨g,_,all⟩ := K13.join ok model keep sat
  exact theta2610_293_cubes_global_unsat_fast db leaves g all

end SphereReduction
end Db666.D2Geometry

import SymChoice
import SymPrefix

/-!
# Selecting the symmetry representative before R-III

Record the initial choice as well as the bounded descent. The final
assignment agrees with all 1938 primary bits of the final chart.
-/

namespace Db666.ThetaSym

open D2Geometry SphereReduction Theta2610Encoder KSignedSum R3

variable {U V : Drawing} {A : Chart U} {B : Chart V}

def Ready (B : Chart V) : Prop :=
  Oriented B ∧ Normal (read B) ∧ Chosen (signs (read B))

def Reaches (A : Chart U) (B : Chart V) : Prop :=
  ∃ P Q n, (P = read A ∨ P = read (partner A)) ∧
    Moves P n Q ∧ n ≤ 508 ∧ signs (read B) = signs P ∧ Matches Q (read B)

theorem Ready.model (h : Ready B) : ThetaSym.Model (primaryAssign (read B)) := by
  have drawn : Drawn (read B) := ⟨V,B,h.1,Matches.refl _⟩
  exact (ThetaSym.model_iff drawn.k13).mpr h.2

theorem representative_of_move (move : LocalMove) (pole : Oriented A) :
    ∃ W : Drawing, ∃ C : Chart W, Reaches A C ∧ Ready C := by
  obtain ⟨V,B,first,chosen,origin⟩ := select A pole
  have start : Drawn (read B) := ⟨V,B,first,Matches.refl _⟩
  obtain ⟨Q,n,moves,bound,same,⟨W,C,endpole,m⟩,norm,_⟩ := R3.representative move start
  have eq : signs (read C) = signs (read B) := (congrArg bits m.primary.symm).trans same
  exact ⟨W,C,⟨_,Q,n,origin,moves,bound,eq,m⟩,endpole,m.normal norm,eq.symm ▸ chosen⟩

theorem ready_of_move (move : LocalMove) (U : Drawing) :
    ∃ V : Drawing, ∃ B : Chart V, Ready B := by
  obtain ⟨A,_,poles,_⟩ := Concrete.theta_k13 U
  obtain ⟨V,B,_,ready⟩ := representative_of_move move poles.1
  exact ⟨V,B,ready⟩

theorem sat_of_move (move : LocalMove) (U : Drawing) :
    ∃ a, ThetaSym.fullPrefix.eval a = true := by
  obtain ⟨_,_,ready⟩ := ready_of_move move U
  obtain ⟨_,_,a,_,sat⟩ := ready.model
  exact ⟨a,sat⟩

/-- If no further clauses are present, the layout comparison alone
transfers the model of the generated formula to the parser's database. -/
theorem base_of_move (move : LocalMove) (U : Drawing) {db : FastClauseDB}
    (ok : ThetaSym.layout db [] = true) : ∃ a, fastDbEval a db := by
  obtain ⟨_,B,ready⟩ := ready_of_move move U
  obtain ⟨g,_,sat⟩ := ThetaSym.join (g := primaryAssign (read B)) ok ready.model
    (fun _ _ => rfl) rfl
  exact ⟨g,sat⟩

end Db666.ThetaSym

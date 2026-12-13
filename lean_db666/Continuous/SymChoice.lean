import SymAction
import SymClauses

/-!
# Choice of one of the two oriented drawings

The ten rows are a truncated lexicographic test. We compute the sign
keys at both sets of indices from the actual primary enumeration.
After pole exchange with reflection, the two words are interchanged.
-/

namespace Db666.ThetaSym

open D2Geometry SphereReduction Theta2610Encoder R3

def other : Fin 10 → Edge := ![3,4,5,6,7,9,10,11,12,13]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem key_table : ∀ i : Fin 10,
    Cross 0 (other i) ∧
    signKeys[(left i).val]? = some (.sign 0 (other i)) ∧
    signKeys[(right i).val]? = some (.sign (revE 0) (revE (other i))) := by
  unfold Cross
  decide

private theorem read_key (P : Pattern) (i : Fin 132) (e f : Edge)
    (key : signKeys[i.val]? = some (.sign e f)) : signs P i = P.sgn e f := by
  have lt : i.val < signKeys.length := by rw [primary_counts.1]; exact i.isLt
  simp only [signs,primaryAssign,primaryKeys,List.getElem?_append_left lt,key]
  rfl

theorem read_left (P : Pattern) (i : Fin 10) :
    signs P (left i) = P.sgn (0 : Edge) (other i) :=
  read_key _ _ _ _ (key_table i).2.1

theorem read_right (P : Pattern) (i : Fin 10) :
    signs P (right i) = P.sgn (revE 0) (revE (other i)) :=
  read_key _ _ _ _ (key_table i).2.2

variable {U : Drawing}

theorem partner_left (A : Chart U) (i : Fin 10) :
    signs (read (partner A)) (left i) = !(signs (read A) (right i)) := by
  rw [read_left,read_right,partner_sign A (key_table i).1]

theorem partner_right (A : Chart U) (i : Fin 10) :
    signs (read (partner A)) (right i) = !(signs (read A) (left i)) := by
  rw [read_right,read_left,partner_sign A (rev_cross (key_table i).1),revE_revE,revE_revE]

def LexLE {n : Nat} (x y : Fin n → Bool) : Prop :=
  ∀ i, (∀ j, j < i → x j = y j) → x i = true → y i = true

theorem lex_total {n : Nat} (x y : Fin n → Bool) : LexLE x y ∨ LexLE y x := by
  by_contra! both
  unfold LexLE at both
  push Not at both
  obtain ⟨⟨i,pi,xi,yi⟩,j,pj,yj,xj⟩ := both
  rcases lt_trichotomy i j with lt | rfl | gt
  · exact yi ((pj i lt).trans xi)
  · exact xj xi
  · exact xj ((pi j gt).trans yj)

def word (s : SgnVec) : Fin 10 → Bool := s ∘ left

theorem chosen_iff (A : Chart U) : Chosen (signs (read A)) ↔
    LexLE (word (signs (read A))) (word (signs (read (partner A)))) := by
  simp only [Chosen,LexLE,word,Function.comp_apply,partner_left,Bool.not_eq_true']

theorem chosen_or_partner (A : Chart U) :
    Chosen (signs (read A)) ∨ Chosen (signs (read (partner A))) := by
  have eq : signs (read (partner (partner A))) = signs (read A) :=
    congrArg bits (partner_twice A).primary
  rw [chosen_iff,chosen_iff,eq]
  exact lex_total ..

theorem select (A : Chart U) (pole : Oriented A) :
    ∃ V : Drawing, ∃ B : Chart V, Oriented B ∧ Chosen (signs (read B)) ∧
      (read B = read A ∨ read B = read (partner A)) := by
  rcases chosen_or_partner A with h | h
  · exact ⟨U,A,pole,h,.inl rfl⟩
  · exact ⟨_,partner A,partner_oriented pole,h,.inr rfl⟩

theorem selects : Selects (fun a => Chosen (bits a)) := by
  intro nonempty
  obtain ⟨_,A,pole,_⟩ := select_all nonempty
  obtain ⟨V,B,first,h,_⟩ := select A pole
  exact ⟨V,B,first,h⟩

end Db666.ThetaSym

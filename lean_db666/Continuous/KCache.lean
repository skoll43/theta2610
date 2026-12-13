import KCompare

/-!
# K. A shared cache for all comparisons on all cut edges

Only nonempty definitions require an output variable. The key is
canonical, so both polarities of a comparison share one definition.
-/

namespace Db666.KCompare

open Theta2610Encoder KSignedSum

def Needs (mirror : Bool) (e : Edge) (p q : Label) : Prop :=
  (prec mirror e p q 0).2 ≠ []

def Demand (mirror : Bool) (use : Edge → Label → Label → Prop)
    (e : Edge) (k : Label × Label) : Prop :=
  ∃ p q, use e p q ∧ Valid e p ∧ Valid e q ∧ p ≠ q ∧ Needs mirror e p q ∧ key p q = k

def Fresh (mirror : Bool) (id : Edge → Label × Label → Nat)
    (use : Edge → Label → Label → Prop) : Prop :=
  (∀ e k, Demand mirror use e k → 1939 ≤ id e k) ∧
  ∀ e k f l, Demand mirror use e k → Demand mirror use f l →
    id e k = id f l → e = f ∧ k = l

private theorem canonical_ne (mirror : Bool) (e : Edge) (p q : Label) (i : Nat) :
    (canonical mirror e p q i).2 ≠ [] ↔
      theta2610SimpleGraph.mustCross e p.1 = true ∧
      theta2610SimpleGraph.mustCross e q.1 = true ∧ p.1 ≠ q.1 := by
  unfold canonical operand
  cases a : theta2610SimpleGraph.mustCross e p.1 <;>
    cases b : theta2610SimpleGraph.mustCross e q.1 <;> simp only [Bool.false_eq_true,
      ↓reduceIte, and_self, false_and, true_and]
  · unfold cornerPort
    split <;> split <;> simp [KPortOrder.prec]
  · unfold cornerPort
    split <;> simp [KPortOrder.prec]
  · unfold cornerPort
    split <;> simp [KPortOrder.prec]
  · by_cases h : p.1 = q.1 <;> simp [KPortOrder.prec, h, KPortOrder.bankCNF]

theorem prec_ne (mirror : Bool) (e : Edge) (p q : Label) (i : Nat) :
    (prec mirror e p q i).2 ≠ [] ↔
      theta2610SimpleGraph.mustCross e p.1 = true ∧
      theta2610SimpleGraph.mustCross e q.1 = true ∧ p.1 ≠ q.1 := by
  unfold prec
  split
  · exact (canonical_ne mirror e q p i).trans
      ⟨fun h => ⟨h.2.1, h.1, Ne.symm h.2.2⟩, fun h => ⟨h.2.1, h.1, Ne.symm h.2.2⟩⟩
  · exact canonical_ne mirror e p q i

theorem needs_iff (mirror : Bool) (e : Edge) (p q : Label) :
    Needs mirror e p q ↔ theta2610SimpleGraph.mustCross e p.1 = true ∧
      theta2610SimpleGraph.mustCross e q.1 = true ∧ p.1 ≠ q.1 :=
  prec_ne mirror e p q 0

theorem canonical_gate (mirror : Bool) (e : Edge) (p q : Label) (i : Nat)
    (ne : (canonical mirror e p q i).2 ≠ []) :
    (canonical mirror e p q i).1 = .inr ⟨i, true⟩ := by
  obtain ⟨left, right, diff⟩ := (canonical_ne mirror e p q i).mp ne
  simp [canonical, operand, left, right, KPortOrder.prec, diff]

/-- The definition clauses always belong to the canonical order,
even if the output literal was complemented. -/
theorem prec_clauses (mirror : Bool) (e : Edge) (p q : Label) (i : Nat) :
    (prec mirror e p q i).2 = (canonical mirror e (key p q).1 (key p q).2 i).2 := by
  unfold prec key
  split <;> rfl

private theorem canonical_sat (mirror : Bool) (i : Nat) {pat : Pattern} {fn : Assign}
    (keep : Agrees 1939 (primaryAssign pat) fn) {e : Edge} {p q : Label}
    (hp : Valid e p) (hq : Valid e q) (ne : p ≠ q)
    (output : fn i = KPortOrder.before (port mirror e pat p) (port mirror e pat q)) :
    (canonical mirror e p q i).2.eval fn = true := by
  by_cases empty : (canonical mirror e p q i).2 = []
  · rw [empty]
    rfl
  apply (canonical_iff mirror i keep hp hq ne).mpr
  rw [canonical_gate mirror e p q i empty]
  simpa [KPortOrder.eval, Lit.eval] using output

private theorem assign_values (mirror : Bool) (id : Edge → Label × Label → Nat)
    (use : Edge → Label → Label → Prop) (fresh : Fresh mirror id use)
    (base : Assign) (value : Edge → Label × Label → Bool) :
    ∃ fn : Assign, Agrees 1939 base fn ∧
      ∀ e k, Demand mirror use e k → fn (id e k) = value e k := by
  classical
  let fn : Assign := fun i => if i < 1939 then base i else
    decide (∃ e k, Demand mirror use e k ∧ id e k = i ∧ value e k = true)
  refine ⟨fn, fun i hi => ite_eq_left hi, ?_⟩
  intro e k need
  dsimp only [fn]
  rw [ite_eq_right (Nat.not_lt.mpr (fresh.1 e k need))]
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_eq]
  constructor
  · rintro ⟨f, l, need', eq, result⟩
    obtain ⟨rfl, rfl⟩ := fresh.2 f l e k need' need eq
    exact result
  · exact fun result => ⟨e, k, need, rfl, result⟩

theorem fill (mirror : Bool) (id : Edge → Label × Label → Nat)
    (use : Edge → Label → Label → Prop) (fresh : Fresh mirror id use) (pat : Pattern) :
    ∃ fn : Assign, Agrees 1939 (primaryAssign pat) fn ∧
      ∀ e p q, use e p q → Valid e p → Valid e q → p ≠ q →
        (prec mirror e p q (id e (key p q))).2.eval fn = true := by
  obtain ⟨fn, keep, out⟩ := assign_values mirror id use fresh (primaryAssign pat)
    (fun e k => KPortOrder.before (port mirror e pat k.1) (port mirror e pat k.2))
  refine ⟨fn, keep, ?_⟩
  intro e p q used hp hq ne
  by_cases needs : Needs mirror e p q
  · have val := out e (key p q) ⟨p, q, used, hp, hq, ne, needs, rfl⟩
    rw [prec_clauses]
    unfold key at val ⊢
    cases sw : swapped p q <;> simp only [sw, Bool.false_eq_true, ↓reduceIte] at val ⊢
    · exact canonical_sat mirror _ keep hp hq ne val
    · exact canonical_sat mirror _ keep hq hp ne.symm val
  · have empty : (prec mirror e p q (id e (key p q))).2 = [] := by
      apply Classical.byContradiction
      intro h
      exact needs ((needs_iff mirror e p q).mpr ((prec_ne mirror e p q _).mp h))
    rw [empty]
    rfl

end Db666.KCompare

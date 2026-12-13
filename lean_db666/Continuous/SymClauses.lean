import R3Sphere

/-!
# The ten sign comparisons at the end of the Θ2610 formula

Each row compares a sign with the complement of its partner.
On equality, two one-way implications force the next row to be enabled.
The last row has no successor and therefore needs just one clause.
-/

namespace Db666.ThetaSym

open KSignedSum

/-- DIMACS variables 19 down to 15 and then 28 down to 24. -/
def rhs (i : Fin 10) : Nat :=
  if i.val < 5 then 19 - i.val else 33 - i.val

def left (i : Fin 10) : Fin 132 := ⟨i.val, by omega⟩

def right (i : Fin 10) : Fin 132 := ⟨rhs i - 1, by unfold rhs; split <;> omega⟩

def Chosen (s : SgnVec) : Prop :=
  ∀ i : Fin 10, (∀ j : Fin 10, j < i → s (left j) = !(s (right j))) →
    s (left i) = true → s (right i) = false

private def guard (first : Nat) (i : Fin 10) : Clause :=
  if i.val = 0 then [] else [⟨first + (i.val - 1), false⟩]

private def row (first : Nat) (i : Fin 10) : CNF :=
  let x : Lit := ⟨(left i).val + 1, true⟩
  let y : Lit := ⟨(right i).val + 1, true⟩
  let z : Lit := ⟨first + i.val, true⟩
  let g := guard first i
  (g ++ [x.neg, y.neg]) ::
    (if i.val < 9 then [g ++ [x.neg, y, z], g ++ [x, y.neg, z]] else [])

def block (first : Nat) : CNF :=
  (List.finRange 10).flatMap (row first)

theorem block_length (first : Nat) : (block first).length = 28 := by rfl

theorem block_bound (first : Nat) (base : 1939 ≤ first) :
    K13.Below (first + 9) (block first) := by
  intro c hc
  obtain ⟨i, _, hi⟩ := List.mem_flatMap.mp hc
  have hg : ∀ l ∈ guard first i, l.var < first + 9 := by
    unfold guard
    split
    · simp
    · simp only [List.forall_mem_singleton]
      omega
  have hx : (left i).val + 1 < first + 9 := by omega
  have hy : (right i).val + 1 < first + 9 := by omega
  suffices K13.Below (first + 9) (row first i) from this c hi
  by_cases h : i.val < 9
  · have hz : first + i.val < first + 9 := by omega
    simp only [K13.Below, row, h, ↓reduceIte, Lit.neg, List.forall_mem_cons,
      List.forall_mem_append, hx, hy, hz]
    simpa using hg
  · simp only [K13.Below, row, h, ↓reduceIte, Lit.neg, List.forall_mem_cons,
      List.forall_mem_append, hx, hy]
    simpa using hg

private def enabled (first : Nat) (a : Assign) (i : Fin 10) : Prop :=
  i.val = 0 ∨ a (first + (i.val - 1)) = true

private theorem guard_iff (first : Nat) (i : Fin 10) (a : Assign) :
    (guard first i).eval a = false ↔ enabled first a i := by
  by_cases hi : i.val = 0 <;> simp [guard, enabled, hi, Clause.eval, Lit.eval]

private theorem row_iff (first : Nat) (i : Fin 10) (a : Assign) :
    (row first i).eval a = true ↔ (enabled first a i →
      (R3.bits a (left i) = true → R3.bits a (right i) = false) ∧
      (i.val < 9 → R3.bits a (left i) = !(R3.bits a (right i)) → a (first + i.val) = true)) := by
  rw [← guard_iff]
  by_cases h : i.val < 9 <;>
    simp only [row, h, ↓reduceIte, CNF.eval, Clause.eval, List.all_cons, List.all_nil,
      List.any_append, List.any_cons, List.any_nil, Lit.neg, Lit.eval, R3.bits] <;>
    cases (guard first i).any (Lit.eval a) <;> cases a ((left i).val + 1) <;>
    cases a ((right i).val + 1) <;> cases a (first + i.val) <;> decide

private theorem block_iff (first : Nat) (a : Assign) :
    (block first).eval a = true ↔ ∀ i : Fin 10, enabled first a i →
      (R3.bits a (left i) = true → R3.bits a (right i) = false) ∧
      (i.val < 9 → R3.bits a (left i) = !(R3.bits a (right i)) → a (first + i.val) = true) := by
  rw [block, blocks_iff]
  simp only [List.mem_finRange, forall_true_left, row_iff]

private def tied (s : SgnVec) (n : Nat) : Prop :=
  ∀ j : Fin 10, j.val < n → s (left j) = !(s (right j))

private theorem tied_succ (s : SgnVec) (i : Fin 10) :
    tied s (i.val + 1) ↔ tied s i.val ∧ s (left i) = !(s (right i)) := by
  constructor
  · intro h
    exact ⟨fun j hj => h j (by omega), h i (by omega)⟩
  · rintro ⟨prev, last⟩ j hj
    rcases lt_or_eq_of_le (Nat.le_of_lt_succ hj) with h | h
    · exact prev j h
    · rwa [Fin.ext h]

private theorem sound (first : Nat) (b : Assign) (sat : (block first).eval b = true) :
    Chosen (R3.bits b) := by
  have rows := (block_iff first b).mp sat
  have go (n : Nat) (hn : n < 10) (eqs : tied (R3.bits b) n) : enabled first b ⟨n, hn⟩ := by
    induction n with
    | zero => exact .inl rfl
    | succ n ih =>
      let j : Fin 10 := ⟨n, by omega⟩
      obtain ⟨prev, last⟩ := (tied_succ _ j).mp eqs
      have lt : j.val < 9 := by change n < 9; omega
      exact .inr ((rows j (ih j.isLt prev)).2 lt last)
  intro i eqs
  exact (rows i (go i.val i.isLt eqs)).1

/-- Project away the nine auxiliary variables. To extend a chosen vector,
set each auxiliary exactly when the comparisons up to its row are tied. -/
theorem projection (first : Nat) (base : 1939 ≤ first) (a : Assign) :
    (∃ b, Agrees first a b ∧ (block first).eval b = true) ↔ Chosen (R3.bits a) := by
  have keys (b : Assign) (keep : Agrees first a b) : R3.bits b = R3.bits a :=
    funext fun i => keep (i.val + 1) (by omega)
  constructor
  · rintro ⟨b, keep, sat⟩
    rw [← keys b keep]
    exact sound first b sat
  · intro chosen
    let dec (n : Nat) : Decidable (tied (R3.bits a) n) := by unfold tied; infer_instance
    let b : Assign := fun k =>
      if first ≤ k ∧ k < first + 9 then decide (tied (R3.bits a) (k - first + 1)) else a k
    have keep : Agrees first a b := fun i hi => ite_eq_right (by omega)
    have bit (n : Nat) (hn : n < 9) :
        b (first + n) = true ↔ tied (R3.bits a) (n + 1) := by
      have range : first ≤ first + n ∧ first + n < first + 9 := by omega
      simp only [b, ite_eq_left range, Nat.add_sub_cancel_left, decide_eq_true_eq]
    refine ⟨b, keep, (block_iff first b).mpr ?_⟩
    intro i hi
    rw [keys b keep]
    have eqs : tied (R3.bits a) i.val := by
      by_cases h : i.val = 0
      · intro j hj
        omega
      · have hprev := (bit (i.val - 1) (by omega)).mp (hi.resolve_left h)
        rwa [Nat.sub_add_cancel (by omega)] at hprev
    exact ⟨chosen i eqs, fun h last =>
      (bit i.val h).mpr ((tied_succ _ i).mpr ⟨eqs, last⟩)⟩

end Db666.ThetaSym

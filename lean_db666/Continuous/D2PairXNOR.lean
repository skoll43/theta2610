import D2PairGates

/-!
# D2-06. The signed product computed by _xnor_lits

Each false constant flips the final polarity. Each literal after the
first allocates one XOR gate and passes its negative output to the next
step. All-constant inputs, including the empty list, allocate no gates.
-/

namespace Db666.D2Geometry.PairXNOR

open KSignedSum D2Pair EncoderCircuit

def polarity : List Bit → Bool
  | [] => true
  | .const b :: xs => if b then polarity xs else !(polarity xs)
  | .lit _ :: xs => polarity xs

def literals : List Bit → List Lit
  | [] => []
  | .const _ :: xs => literals xs
  | .lit l :: xs => l :: literals xs

def chain : List Lit → Lit → Nat → Lit × List Gate
  | [], cur, _ => (cur, [])
  | x :: xs, cur, start =>
    let tail := chain xs ⟨start, false⟩ (start + 1)
    (tail.1, ⟨.xorGate, cur, x, start⟩ :: tail.2)

def build (items : List Bit) (start : Nat) : Bit × List Gate :=
  match literals items with
  | [] => (.const (polarity items), [])
  | x :: xs =>
    let result := chain xs x start
    (.lit (if polarity items then result.1 else result.1.neg), result.2)

theorem mem_literals (l : Lit) (items : List Bit) :
    l ∈ literals items ↔ Bit.lit l ∈ items := by
  induction items with
  | nil => simp [literals]
  | cons x xs ih => cases x <;> simp [literals, ih]

theorem literal_output (items : List Bit) (start : Nat) :
    (∃ l, (build items start).1 = .lit l) ↔ ∃ l, Bit.lit l ∈ items := by
  simp only [← mem_literals, build]
  cases literals items <;> simp

private theorem sign_not (b : Bool) : sign (!b) = -sign b := by
  cases b <;> rfl

theorem split_sign (fn : Assign) (items : List Bit) :
    (items.map fun b => sign (b.eval fn)).prod =
      sign (polarity items) * ((literals items).map fun l => sign (l.eval fn)).prod := by
  induction items with
  | nil => rfl
  | cons x xs ih =>
    rw [List.map_cons, List.prod_cons, ih]
    cases x with
    | lit l =>
      simp only [List.map_cons, List.prod_cons, Bit.eval, literals, polarity]
      exact Int.mul_left_comm ..
    | const b =>
      cases b <;> simp only [Bit.eval, literals, polarity, Bool.false_eq_true, ite_false,
        ite_true, sign_not] <;> simp [sign, Int.neg_mul]

theorem chain_sign (fn : Assign) (xs : List Lit) (cur : Lit) (start : Nat)
    (sat : Defined fn (chain xs cur start).2) :
    sign ((chain xs cur start).1.eval fn) =
      sign (cur.eval fn) * (xs.map fun l => sign (l.eval fn)).prod := by
  induction xs generalizing cur start with
  | nil => simp [chain]
  | cons x xs ih =>
    have gate : fn start = (cur.eval fn != x.eval fn) :=
      (gateClauses_iff ⟨.xorGate, cur, x, start⟩ fn).mp (sat _ (List.mem_cons_self ..))
    have tail : Defined fn (chain xs ⟨start, false⟩ (start + 1)).2 :=
      fun g hg => sat g (List.mem_cons_of_mem _ hg)
    rw [chain, List.map_cons, List.prod_cons]
    dsimp only
    rw [ih _ _ tail, ← Int.mul_assoc, ← sign_xnor]
    simp [Lit.eval, gate]

/-- This identity uses only satisfaction of the actual XOR clauses.
Literal variables may repeat with either polarity. -/
theorem sign_product (fn : Assign) (items : List Bit) (start : Nat)
    (sat : Defined fn (build items start).2) :
    sign ((build items start).1.eval fn) = (items.map fun b => sign (b.eval fn)).prod := by
  rw [split_sign]
  unfold build at sat ⊢
  cases h : literals items with
  | nil => simp [Bit.eval]
  | cons x xs =>
    rw [h] at sat
    have eq := chain_sign fn xs x start sat
    simp only [List.map_cons, List.prod_cons, Bit.eval, ← eq]
    cases polarity items <;>
      simp only [Bool.false_eq_true, ite_true, ite_false, lit_eval_neg, sign_not] <;> simp [sign]

theorem chain_valid (xs : List Lit) (cur : Lit) (start : Nat)
    (hc : cur.var < start) (hx : ∀ l ∈ xs, l.var < start) :
    let result := chain xs cur start
    Valid start result.2 ∧ nextLower start result.2 = start + xs.length ∧
      result.2.length = xs.length ∧ result.1.var < start + xs.length := by
  induction xs generalizing cur start with
  | nil => exact ⟨trivial, rfl, rfl, hc⟩
  | cons x xs ih =>
    have tail : ∀ l ∈ xs, l.var < start + 1 :=
      fun l hl => Nat.lt_succ_of_lt (hx l (List.mem_cons_of_mem _ hl))
    obtain ⟨valid, next, count, bound⟩ :=
      ih ⟨start, false⟩ (start + 1) (Nat.lt_succ_self _) tail
    refine ⟨⟨Nat.le_refl _, hc, hx x (List.mem_cons_self ..), valid⟩, ?_, ?_, ?_⟩
    all_goals simp only [chain, nextLower, List.length_cons, next, count] <;> omega

theorem valid (items : List Bit) (start : Nat) (low : ∀ b ∈ items, b.below start) :
    let result := build items start
    Valid start result.2 ∧ nextLower start result.2 = start + result.2.length ∧
      result.2.length = (literals items).length - 1 ∧
      result.1.below (start + result.2.length) := by
  have small : ∀ l ∈ literals items, l.var < start :=
    fun l hl => low (.lit l) ((mem_literals l items).mp hl)
  unfold build
  cases h : literals items with
  | nil => exact ⟨trivial, rfl, rfl, trivial⟩
  | cons x xs =>
    rw [h] at small
    obtain ⟨ok, next, count, bound⟩ :=
      chain_valid xs x start (small x (List.mem_cons_self ..))
        (fun l hl => small l (List.mem_cons_of_mem _ hl))
    refine ⟨ok, ?_, count, ?_⟩
    · simp only [count, next]
    · cases polarity items <;> simpa only [Bit.below, Bool.false_eq_true, ite_true, ite_false,
        Lit.neg, count] using bound

/-- Conservative extension, with all factors evaluated in the old model. -/
theorem extend_product (fn : Assign) (items : List Bit) (start : Nat)
    (low : ∀ b ∈ items, b.below start) :
    let result := build items start
    let b := EncoderCircuit.extend result.2 fn
    Agrees start fn b ∧ (clauses result.2).eval b = true ∧
      sign (result.1.eval b) = (items.map fun x => sign (x.eval fn)).prod := by
  intro result b
  have ok := (valid items start low).1
  have same : Agrees start fn b := extend_preserves_below result.2 start fn ok
  have sat : (clauses result.2).eval b = true := extend_satisfies result.2 start fn ok
  refine ⟨same, sat, (sign_product b items start ((defined_iff b _).mpr sat)).trans ?_⟩
  exact congrArg List.prod (List.map_congr_left fun x hx => congrArg sign (Bit.congr same (low x hx)))

/-- The specialization to three factors matches the pair encoder in
both its signed result and its ordered list of gates. -/
theorem pair_factors (deltaF deltaG : Bit) (sgn : Lit) (m₁ m₂ : Option Lit) (start : Nat) :
    let f := (pairCrossing deltaF deltaG sgn m₁ m₂ start).factors
    build [deltaF, deltaG, .lit sgn] f.xor₁ = (.lit f.pos, f.gates) := by
  rcases deltaF with (_ | _) | _ <;> rcases deltaG with (_ | _) | _ <;> rfl

end Db666.D2Geometry.PairXNOR

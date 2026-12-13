import D2SecondBatch

/-!
# D2-05. Allocation of variables for second-arm queries

The supplied indices may have gaps. A two-bank comparison between
distinct edges requires all three inputs to precede the cursor. Only
a cache miss for such a comparison consumes a fresh variable.
-/

namespace Db666.D2Geometry.SecondCache

open D2Incidence Theta2610Encoder KSignedSum

def inputsBelow (c : Cut theta2610SimpleGraph) (p : SecondCall) (n : ℕ) : Bool :=
  if p.gated then
    match p.a, p.b with
    | some a, some b => decide (a.var < n ∧ b.var < n ∧ (p.ord c).var < n)
    | _, _ => false
  else true

def scheduled (c : Cut theta2610SimpleGraph) (idx : Edge → Fin 18) :
    SecondCache → ℕ → Calls → Bool
  | _, _, [] => true
  | h, start, (p, n) :: xs =>
    let s := step h c idx p n
    decide (start ≤ n) && (inputsBelow c p n && scheduled c idx s.cache s.next xs)

variable {c : Cut theta2610SimpleGraph} {idx : Edge → Fin 18}
variable {h : SecondCache} {start n : ℕ} {xs : Calls} {p : SecondCall}

theorem scheduled_cons :
    scheduled c idx h start ((p, n) :: xs) = true ↔
    start ≤ n ∧ inputsBelow c p n = true ∧
      scheduled c idx (step h c idx p n).cache (step h c idx p n).next xs = true := by
  simp only [scheduled, Bool.and_eq_true, decide_eq_true_eq]

theorem step_le (c : Cut theta2610SimpleGraph) (idx : Edge → Fin 18)
    (h : SecondCache) (p : SecondCall) (n : ℕ) : n ≤ (step h c idx p n).next := by
  cases gate : p.gated <;> cases old : h p <;> simp [step, gate, old]

private theorem bounds {a b : Lit} (low : inputsBelow c p n = true)
    (gate : p.gated = true) (ha : p.a = some a) (hb : p.b = some b) :
    a.var < n ∧ b.var < n ∧ (p.ord c).var < n := by
  simpa [inputsBelow, gate, ha, hb] using low

theorem step_below (idx : Edge → Fin 18) (h : SecondCache) (low : inputsBelow c p n = true) :
    ∀ k ∈ (step h c idx p n).cnf, ∀ l ∈ k, l.var < (step h c idx p n).next := by
  cases gate : p.gated with
  | false => simp [direct c idx h gate]
  | true =>
    cases old : h p with
    | some j => simp [hit c idx gate old]
    | none =>
      obtain ⟨a, b, ha, hb, eq⟩ := (p.gate c idx gate n).2
      obtain ⟨la, lb, lo⟩ := bounds low gate ha hb
      simp [miss c idx gate old, eq, D2Intervals.bankCNF, Lit.neg,
        Nat.le_of_lt la, Nat.le_of_lt lb, Nat.le_of_lt lo]

theorem step_extend (idx : Edge → Fin 18) (h : SecondCache) (low : inputsBelow c p n = true)
    (fn : Assign) :
    ∃ g : Assign, (∀ i, i ∉ (if n < (step h c idx p n).next then [n] else []) → g i = fn i) ∧
      (step h c idx p n).cnf.eval g = true := by
  cases gate : p.gated with
  | false => exact ⟨fn, fun _ _ => rfl, by rw [direct c idx h gate]; rfl⟩
  | true =>
    cases old : h p with
    | some j => exact ⟨fn, fun _ _ => rfl, by rw [hit c idx gate old]; rfl⟩
    | none =>
      obtain ⟨a, b, ha, hb, eq⟩ := (p.gate c idx gate n).2
      obtain ⟨la, lb, lo⟩ := bounds low gate ha hb
      obtain ⟨g, keep, ok⟩ := D2Intervals.extend_bankCNF .e2 fn [] a b (p.ord c) n
        la.ne lb.ne lo.ne (by simp) rfl
      refine ⟨g, ?_⟩
      simpa [miss c idx gate old, eq] using And.intro keep ok

theorem fresh_ge (sch : scheduled c idx h start xs = true) {i : ℕ}
    (mem : i ∈ (run c idx h xs).fresh) : start ≤ i := by
  induction xs generalizing h start with
  | nil => simp [run] at mem
  | cons x xs ih =>
    obtain ⟨p, n⟩ := x
    obtain ⟨lo, _, rest⟩ := scheduled_cons.mp sch
    simp only [run, List.mem_append] at mem
    rcases mem with head | tail
    · split at head
      · exact (List.mem_singleton.mp head).symm ▸ lo
      · contradiction
    · exact lo.trans ((step_le c idx h p n).trans (ih rest tail))

theorem fresh_sorted (sch : scheduled c idx h start xs = true) :
    (run c idx h xs).fresh.Pairwise (· < ·) := by
  induction xs generalizing h start with
  | nil => exact List.Pairwise.nil
  | cons x xs ih =>
    obtain ⟨p, n⟩ := x
    obtain ⟨_, _, rest⟩ := scheduled_cons.mp sch
    simp only [run]
    split
    · rename_i lt
      exact List.pairwise_cons.mpr ⟨fun _ mem => lt.trans_le (fresh_ge rest mem), ih rest⟩
    · exact ih rest

theorem run_extend (sch : scheduled c idx h start xs = true) (fn : Assign) :
    ∃ g : Assign, (∀ i, i ∉ (run c idx h xs).fresh → g i = fn i) ∧
      (run c idx h xs).cnf.eval g = true := by
  induction xs generalizing h start fn with
  | nil => exact ⟨fn, fun _ _ => rfl, rfl⟩
  | cons x xs ih =>
    obtain ⟨p, n⟩ := x
    obtain ⟨_, low, tail⟩ := scheduled_cons.mp sch
    obtain ⟨a, agree, ok⟩ := step_extend idx h low fn
    obtain ⟨g, keep, rest⟩ := ih tail a
    refine ⟨g, ?_, ?_⟩
    · intro i hi
      simp only [run, List.mem_append, not_or] at hi
      exact (keep i hi.2).trans (agree i hi.1)
    · simp only [run, append_iff]
      refine ⟨(EncoderCircuit.cnf_eval_congr g a _ ?_).trans ok, rest⟩
      intro k hk l hl
      exact keep _ fun mem => (step_below idx h low k hk l hl).not_ge (fresh_ge tail mem)

theorem run_preserves (sch : scheduled c idx h start xs = true) (fn : Assign) (old : CNF)
    (disjoint : ∀ k ∈ old, ∀ l ∈ k, l.var ∉ (run c idx h xs).fresh)
    (sat : old.eval fn = true) :
    ∃ g : Assign, Agrees start fn g ∧ (∀ i, i ∉ (run c idx h xs).fresh → g i = fn i) ∧
      old.eval g = true ∧ (run c idx h xs).cnf.eval g = true := by
  obtain ⟨g, keep, ok⟩ := run_extend sch fn
  exact ⟨g, fun i hi => keep i (fun mem => hi.not_ge (fresh_ge sch mem)), keep,
    (EncoderCircuit.cnf_eval_congr g fn old
      (fun k hk l hl => keep _ (disjoint k hk l hl))).trans sat, ok⟩

theorem run_preserves_below (sch : scheduled c idx h start xs = true) (fn : Assign) (old : CNF)
    (below : ∀ k ∈ old, ∀ l ∈ k, l.var < start) (sat : old.eval fn = true) :
    ∃ g : Assign, Agrees start fn g ∧ (∀ i, i ∉ (run c idx h xs).fresh → g i = fn i) ∧
      old.eval g = true ∧ (run c idx h xs).cnf.eval g = true :=
  run_preserves sch fn old (fun k hk l hl mem => (below k hk l hl).not_ge (fresh_ge sch mem)) sat

end Db666.D2Geometry.SecondCache

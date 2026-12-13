import D2SecondCache

/-!
# D2-05. A sequence of queries on the second arm of one cut

Each row records the original call, the effective variable number and
the returned bit. A cache hit reuses the original number even if the
encoder has advanced the cursor since the first call.
-/

namespace Db666.D2Geometry

open D2Incidence Theta2610Encoder KSignedSum

structure SecondBatch where
  rows : List (SecondCall × ℕ × Bit)
  cnf : CNF
  fresh : List ℕ
  finalCache : SecondCache

namespace SecondCache

abbrev Calls := List (SecondCall × ℕ)

def run (c : Cut theta2610SimpleGraph) (idx : Edge → Fin 18) : SecondCache → Calls → SecondBatch
  | h, [] => ⟨[], [], [], h⟩
  | h, (p, n) :: xs =>
    let s := step h c idx p n
    let rest := run c idx s.cache xs
    ⟨(p, s.effective, s.out) :: rest.rows, s.cnf ++ rest.cnf,
      (if n < s.next then [n] else []) ++ rest.fresh, rest.finalCache⟩

section Shape

variable (c : Cut theta2610SimpleGraph) (idx : Edge → Fin 18)

theorem run_keys (h : SecondCache) (xs : Calls) :
    (run c idx h xs).rows.map Prod.fst = xs.map Prod.fst := by
  induction xs generalizing h with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨p, n⟩ := x
    simp only [run, List.map_cons, ih]

/-- Exactly six clauses per allocation. Cache hits and direct answers
contribute neither a variable nor a clause. -/
theorem run_length (h : SecondCache) (xs : Calls) :
    (run c idx h xs).cnf.length = 6 * (run c idx h xs).fresh.length := by
  induction xs generalizing h with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨p, n⟩ := x
    have size : (step h c idx p n).cnf.length =
        6 * (if n < (step h c idx p n).next then [n] else []).length := by
      cases gate : p.gated with
      | false => simp [direct c idx h gate]
      | true =>
        cases old : h p with
        | none => simp [miss c idx gate old, SecondCall.cnf_length, gate]
        | some j => simp [hit c idx gate old]
    simp only [run, List.length_append, size, ih, Nat.mul_add]

theorem persists (xs : Calls) {h : SecondCache} {p : SecondCall} {j : ℕ}
    (found : h p = some j) : (run c idx h xs).finalCache p = some j := by
  induction xs generalizing h with
  | nil => exact found
  | cons x xs ih =>
    obtain ⟨q, n⟩ := x
    simp only [run]
    apply ih
    by_cases eq : p = q
    · subst q
      cases gate : p.gated <;> simp [step, gate, found]
    · rw [other c idx h n eq]
      exact found

end Shape

section Cache

variable {c : Cut theta2610SimpleGraph} {idx : Edge → Fin 18} {h : SecondCache} {xs : Calls}
variable {p : SecondCall} {j k : ℕ} {out out' : Bit}

theorem run_output (mem : (p, j, out) ∈ (run c idx h xs).rows) :
    out = p.bit c idx j := by
  induction xs generalizing h with
  | nil => simp [run] at mem
  | cons x xs ih =>
    obtain ⟨q, n⟩ := x
    simp only [run, List.mem_cons] at mem
    rcases mem with eq | mem
    · cases eq
      exact output c idx h p n
    · exact ih mem

theorem run_stores (gate : p.gated = true) (mem : (p, j, out) ∈ (run c idx h xs).rows) :
    (run c idx h xs).finalCache p = some j := by
  induction xs generalizing h with
  | nil => simp [run] at mem
  | cons x xs ih =>
    obtain ⟨q, n⟩ := x
    simp only [run, List.mem_cons] at mem ⊢
    rcases mem with eq | mem
    · cases eq
      exact persists c idx xs (stores c idx h gate n)
    · exact ih mem

theorem same_effective (gate : p.gated = true) (left : (p, j, out) ∈ (run c idx h xs).rows)
    (right : (p, k, out') ∈ (run c idx h xs).rows) : j = k :=
  Option.some.inj ((run_stores gate left).symm.trans (run_stores gate right))

theorem same_literal (gate : p.gated = true) (left : (p, j, out) ∈ (run c idx h xs).rows)
    (right : (p, k, out') ∈ (run c idx h xs).rows) : out = out' := by
  rw [run_output left, run_output right, same_effective gate left right]

/-- Direct answers also repeat exactly, though they need not use the
same cursor. No assumptions on the initial cache are needed here. -/
theorem repeat_output (left : (p, j, out) ∈ (run c idx h xs).rows)
    (right : (p, k, out') ∈ (run c idx h xs).rows) : out = out' := by
  cases gate : p.gated with
  | true => exact same_literal gate left right
  | false =>
    rw [run_output left, run_output right, (p.direct c idx gate j).2, (p.direct c idx gate k).2]

end Cache

variable {c : Cut theta2610SimpleGraph} {fn : Assign} {h : SecondCache}
variable (idx : Edge → Fin 18) {xs : Calls}

theorem run_good (good : Good c fn h) (ok : (run c idx h xs).cnf.eval fn = true) :
    Good c fn (run c idx h xs).finalCache := by
  induction xs generalizing h with
  | nil => exact good
  | cons x xs ih =>
    obtain ⟨p, n⟩ := x
    simp only [run, append_iff] at ok
    exact ih (good.update idx ok.1) ok.2

/-- The emitted clauses are equivalent to all row specifications,
including specifications recovered from the initial or updated cache. -/
theorem run_iff (good : Good c fn h) :
    (run c idx h xs).cnf.eval fn = true ↔
      ∀ p j out, (p, j, out) ∈ (run c idx h xs).rows →
        (p.cnf c j).eval fn = true ∧ out = p.bit c idx j := by
  induction xs generalizing h with
  | nil => simp [run, CNF.eval]
  | cons x xs ih =>
    obtain ⟨p, n⟩ := x
    simp only [run, append_iff, List.mem_cons]
    constructor
    · rintro ⟨ok, rest⟩ q j out (eq | mem)
      · cases eq
        exact ⟨(step_iff idx good p n).mp ok, output c idx h p n⟩
      · exact (ih (good.update idx ok)).mp rest q j out mem
    · intro all
      have ok := (step_iff idx good p n).mpr (all p _ _ (.inl rfl)).1
      exact ⟨ok, (ih (good.update idx ok)).mpr
        (fun q j out mem => all q j out (.inr mem))⟩

end SecondCache
end Db666.D2Geometry

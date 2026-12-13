import D2MeetCache

/-!
# D2-03. A sequence of calls in one cut

Each call records the cursor supplied by the encoder. Other operations
may reserve variables between calls. The list of outputs retains repeated
keys and the final cache associates each such key with a single literal.
-/

namespace Db666.D2Geometry

open D2Incidence Theta2610Encoder KSignedSum

structure MeetBatch where
  rows : List (MeetInput × Bit)
  cnf : CNF
  fresh : List ℕ
  finalCache : MeetCache

namespace MeetCache

abbrev Calls := List (MeetInput × ℕ)

def allocated (cache : MeetCache) (p : MeetInput) (n : ℕ) : List ℕ :=
  if n < (step cache p n).next then [n] else []

def run : MeetCache → Calls → MeetBatch
  | h, [] => ⟨[],[],[],h⟩
  | h, (p,n) :: xs =>
    let s := step h p n
    let rest := run s.cache xs
    ⟨(p,s.out) :: rest.rows, s.cnf ++ rest.cnf, allocated h p n ++ rest.fresh, rest.finalCache⟩

/-- All queries in the list concern the current cut. -/
def Local (c : Cut theta2610SimpleGraph) (xs : Calls) : Prop :=
  ∀ p n, (p,n) ∈ xs → p.q.c = c

variable {c : Cut theta2610SimpleGraph} {fn : Assign}
variable {cache : MeetCache} {xs : Calls} {p : MeetInput} {n : ℕ}

theorem allocated_iff (i : ℕ) :
    i ∈ allocated cache p n ↔ cache p.key = none ∧ p.q.mode = .mid ∧ i = n := by
  cases eq : cache p.key with
  | some b => simp [allocated, hit eq]
  | none => by_cases m : p.q.mode = .mid <;> simp [allocated, miss eq, MeetInput.next, m]

theorem run_length (cache : MeetCache) (xs : Calls) :
    (run cache xs).cnf.length = 4 * (run cache xs).fresh.length := by
  induction xs generalizing cache with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨p,n⟩ := x
    have size : (step cache p n).cnf.length = 4 * (allocated cache p n).length := by
      cases eq : cache p.key with
      | some b => simp [allocated, hit eq]
      | none =>
        by_cases m : p.q.mode = .mid <;>
          simp [allocated, miss eq, MeetInput.cnf_length, MeetInput.next, m]
    simp only [run, List.length_append, size, ih, Nat.mul_add]

theorem run_keys (cache : MeetCache) (xs : Calls) :
    (run cache xs).rows.map Prod.fst = xs.map Prod.fst := by
  induction xs generalizing cache with
  | nil => rfl
  | cons x xs ih => obtain ⟨p,n⟩ := x; simp [run,ih]

theorem persists (xs : Calls) {k : Edge × Edge} {b : Bit} (found : cache k = some b) :
    (run cache xs).finalCache k = some b := by
  induction xs generalizing cache with
  | nil => exact found
  | cons x xs ih =>
    obtain ⟨p,n⟩ := x
    simp only [run]
    apply ih
    by_cases eq : k = p.key
    · subst k
      rw [hit found]
      exact found
    · rw [other cache p n eq]
      exact found

theorem run_stores {b : Bit} (mem : (p,b) ∈ (run cache xs).rows) :
    (run cache xs).finalCache p.key = some b := by
  induction xs generalizing cache with
  | nil => simp [run] at mem
  | cons x xs ih =>
    obtain ⟨q,m⟩ := x
    simp only [run, List.mem_cons] at mem ⊢
    rcases mem with eq | mem
    · cases eq
      exact persists xs (stores cache p m)
    · exact ih mem

theorem same_literal {q : MeetInput} {b d : Bit}
    (h : (p,b) ∈ (run cache xs).rows) (k : (q,d) ∈ (run cache xs).rows)
    (eq : p.key = q.key) : b = d := by
  have u := run_stores h
  rw [eq,run_stores k] at u
  exact (Option.some.inj u).symm

theorem run_iff (h : Good c fn cache) (hc : Local c xs) :
    (run cache xs).cnf.eval fn = true ↔
      ∀ p b, (p,b) ∈ (run cache xs).rows → b.eval fn = p.value fn := by
  induction xs generalizing cache with
  | nil => simp [run,CNF.eval]
  | cons x xs ih =>
    obtain ⟨p,n⟩ := x
    have head := hc p n List.mem_cons_self
    have tail : Local c xs := fun q m mem => hc q m (List.mem_cons_of_mem _ mem)
    simp only [run, append_iff, step_iff h head, List.mem_cons]
    constructor
    · rintro ⟨ok,rest⟩ q b (eq | mem)
      · cases eq; exact ok
      · exact (ih (h.step_ok head ok) tail).mp rest q b mem
    · intro all
      have ok := all p (step cache p n).out (.inl rfl)
      exact ⟨ok,(ih (h.step_ok head ok) tail).mpr (fun q b mem => all q b (.inr mem))⟩

theorem run_good (h : Good c fn cache) (hc : Local c xs)
    (ok : (run cache xs).cnf.eval fn = true) : Good c fn (run cache xs).finalCache := by
  induction xs generalizing cache with
  | nil => exact h
  | cons x xs ih =>
    obtain ⟨p,n⟩ := x
    have head := hc p n List.mem_cons_self
    simp only [run, append_iff, step_iff h head] at ok
    exact ih (h.step_ok head ok.1) (fun q m mem => hc q m (List.mem_cons_of_mem _ mem)) ok.2

end MeetCache
end Db666.D2Geometry

import D2ChordGates
import D2ChordInputs

/-!
# D2-02. Consecutive allocation for lists of chords

Only a chord with two interior contacts needs fresh outputs. The list
of allocated offsets records the starting index even for a chord with
no gates, so evaluation can use the same lookup in every mode.
-/

namespace Db666.D2Geometry.ChordInput

open KSignedSum

def bits (q : ChordInput) (first : ℕ) : ChordBits :=
  chordBits q.mode q.s₁ q.s₂ q.ord ⟨first, true⟩ ⟨first + 1, true⟩

def cnf (q : ChordInput) (first : ℕ) : CNF :=
  chordCNF q.mode q.s₁ q.s₂ q.ord ⟨first, true⟩ ⟨first + 1, true⟩

def next (q : ChordInput) (first : ℕ) : ℕ :=
  if q.mode = .mid then first + 2 else first

theorem le_next (q : ChordInput) (first : ℕ) : first ≤ q.next first := by
  unfold next
  split <;> omega

theorem cnf_iff (q : ChordInput) (first : ℕ) (g : Assign) :
    (q.cnf first).eval g = true ↔
      (q.bits first).eval g = D2Chord.chords q.mode (q.s₁.eval g) (q.s₂.eval g) (q.ord.eval g) :=
  chordCNF_iff ..

def batchCNF : List ChordInput → ℕ → CNF
  | [], _ => []
  | q :: qs, first => q.cnf first ++ batchCNF qs (q.next first)

def alloc : List ChordInput → ℕ → List (ChordInput × ℕ)
  | [], _ => []
  | q :: qs, first => (q, first) :: alloc qs (q.next first)

theorem batch_iff (qs : List ChordInput) (first : ℕ) (g : Assign) :
    (batchCNF qs first).eval g = true ↔ ∀ q n, (q, n) ∈ alloc qs first → (q.cnf n).eval g = true := by
  induction qs generalizing first with
  | nil => simp [batchCNF, alloc, CNF.eval]
  | cons q qs ih =>
    rw [batchCNF, append_iff, ih, alloc]
    constructor
    · rintro ⟨head, tail⟩ p n mem
      rcases List.mem_cons.mp mem with eq | mem
      · cases eq
        exact head
      · exact tail p n mem
    · exact fun all => ⟨all q first List.mem_cons_self,
        fun p n mem => all p n (List.mem_cons_of_mem _ mem)⟩

variable {qs : List ChordInput} {q : ChordInput} {first n m : ℕ}

theorem mem_alloc : (∃ n, (q, n) ∈ alloc qs first) ↔ q ∈ qs := by
  induction qs generalizing first with
  | nil => simp [alloc]
  | cons p qs ih => simp [alloc, exists_or, ih]

theorem alloc_unique (nd : qs.Nodup) (hn : (q, n) ∈ alloc qs first)
    (hm : (q, m) ∈ alloc qs first) : n = m := by
  induction qs generalizing first with
  | nil => simp [alloc] at hn
  | cons p qs ih =>
    obtain ⟨not_mem, tail⟩ := List.nodup_cons.mp nd
    simp only [alloc, List.mem_cons, Prod.mk.injEq] at hn hm
    rcases hn with ⟨eq, h⟩ | hn <;> rcases hm with ⟨eq', h'⟩ | hm
    · exact h.trans h'.symm
    · exact (not_mem (eq ▸ mem_alloc.mp ⟨m, hm⟩)).elim
    · exact (not_mem (eq' ▸ mem_alloc.mp ⟨n, hn⟩)).elim
    · exact ih tail hn hm

/-- Number of fresh variables reserved by this list. -/
def usage (qs : List ChordInput) : ℕ :=
  2 * qs.countP (fun q => decide (q.mode = .mid))

theorem usage_cons (q : ChordInput) (qs : List ChordInput) (first : ℕ) :
    first + usage (q :: qs) = q.next first + usage qs := by
  simp only [usage, List.countP_cons, decide_eq_true_eq, next]
  split <;> omega

theorem alloc_append (left right : List ChordInput) (first : ℕ) :
    alloc (left ++ right) first =
      alloc left first ++ alloc right (first + usage left) := by
  induction left generalizing first with
  | nil => simp [alloc, usage]
  | cons q left ih => rw [List.cons_append, alloc, alloc, ih, usage_cons, List.cons_append]

theorem batch_append (left right : List ChordInput) (first : ℕ) :
    batchCNF (left ++ right) first =
      batchCNF left first ++ batchCNF right (first + usage left) := by
  induction left generalizing first with
  | nil => simp [batchCNF, usage]
  | cons q left ih => rw [List.cons_append, batchCNF, batchCNF, ih, usage_cons, List.append_assoc]

theorem alloc_bound (hn : (q, n) ∈ alloc qs first) :
    first ≤ n ∧ q.next n ≤ first + usage qs := by
  induction qs generalizing first with
  | nil => simp [alloc] at hn
  | cons p qs ih =>
    rw [usage_cons]
    rcases List.mem_cons.mp hn with eq | mem
    · cases eq
      exact ⟨le_rfl, Nat.le_add_right ..⟩
    · obtain ⟨lo, hi⟩ := ih mem
      exact ⟨(p.le_next first).trans lo, hi⟩

theorem cnf_below (q : ChordInput) (first : ℕ) (base : 1939 ≤ first) :
    ∀ c ∈ q.cnf first, ∀ l ∈ c, l.var < q.next first := by
  apply chordCNF_below
  intro mid
  obtain ⟨s, t, o⟩ := q.fresh base mid
  rw [next, ite_eq_left mid]
  exact ⟨Nat.lt_add_right _ s, Nat.lt_add_right _ t, Nat.lt_add_right _ o,
    show first < first + 2 by omega, show first + 1 < first + 2 by omega⟩

/-- This also bounds the primary signs used directly in a corner mode,
where the defining CNF is empty. -/
theorem bits_below (q : ChordInput) (first : ℕ) (base : 1939 ≤ first) :
    (∀ l ∈ (q.bits first).t1, l.var < q.next first) ∧
    (∀ l ∈ (q.bits first).t2, l.var < q.next first) ∧
    (q.bits first).delta.below (q.next first) := by
  have used := q.used_below base
  cases mode : q.mode <;>
    simp [mode, bits, chordBits, next, Bit.below, Lit.neg] at used ⊢
  all_goals omega

theorem batch_below (qs : List ChordInput) (first : ℕ) (base : 1939 ≤ first) :
    ∀ c ∈ batchCNF qs first, ∀ l ∈ c, l.var < first + usage qs := by
  induction qs generalizing first with
  | nil => simp [batchCNF]
  | cons q qs ih =>
    rw [batchCNF, usage_cons]
    intro c hc l hl
    rcases List.mem_append.mp hc with h | h
    · exact Nat.lt_add_right _ (q.cnf_below first base c h l hl)
    · exact ih _ (base.trans (q.le_next first)) c h l hl

/-- Extend the initial assignment once for the entire list. Later
outputs preserve all clauses already satisfied by the prefix. -/
theorem batch_extend (qs : List ChordInput) (first : ℕ) (base : 1939 ≤ first) (fn : Assign) :
    ∃ g : Assign, Agrees first fn g ∧ (batchCNF qs first).eval g = true := by
  induction qs generalizing first fn with
  | nil => exact ⟨fn, fun _ _ => rfl, rfl⟩
  | cons q qs ih =>
    obtain ⟨a, keep, head⟩ := chordCNF_extend q.mode q.s₁ q.s₂ q.ord first fn (q.fresh base)
    obtain ⟨g, same, tail⟩ := ih _ (base.trans (q.le_next first)) a
    refine ⟨g, fun i hi => (same i (hi.trans_le (q.le_next first))).trans (keep i hi), ?_⟩
    rw [batchCNF, append_iff]
    exact ⟨(EncoderCircuit.cnf_eval_congr g a (q.cnf first)
      (fun c hc l hl => same _ (q.cnf_below first base c hc l hl))).trans head, tail⟩

end Db666.D2Geometry.ChordInput

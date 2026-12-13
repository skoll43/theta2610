import D2ChordBatch

/-!
# D2-02. Exact size and ownership of the fresh variables

Each interior row advances the starting index by two and emits two
four-clause XOR definitions. The fresh intervals partition the whole
allocated range, including when the same chord occurs more than once.
-/

namespace Db666.D2Geometry.ChordInput

open KSignedSum

theorem cnf_length (q : ChordInput) (first : ℕ) :
    (q.cnf first).length = if q.mode = .mid then 8 else 0 := by
  unfold cnf
  cases q.mode <;> rfl

theorem off_mid (q : ChordInput) (first : ℕ) (h : q.mode ≠ .mid) :
    q.next first = first ∧ q.cnf first = [] := by
  exact ⟨ite_eq_right h, List.length_eq_zero_iff.mp
    ((q.cnf_length first).trans (ite_eq_right h))⟩

theorem batch_length (qs : List ChordInput) (first : ℕ) :
    (batchCNF qs first).length = 4 * usage qs := by
  induction qs generalizing first with
  | nil => simp [batchCNF, usage]
  | cons q qs ih =>
    rw [batchCNF, List.length_append, cnf_length, ih]
    have step := usage_cons q qs first
    unfold next at step
    split
    · rw [ite_eq_left ‹q.mode = .mid›] at step
      omega
    · rw [ite_eq_right ‹¬q.mode = .mid›] at step
      omega

/-- A variable has exactly one allocating row. The offset is part
of the row identity, so no distinctness of the input list is needed. -/
theorem alloc_owner {qs : List ChordInput} {first n : ℕ}
    (lo : first ≤ n) (hi : n < first + usage qs) :
    ∃! a : ChordInput × ℕ, a ∈ alloc qs first ∧ a.1.mode = .mid ∧
      a.2 ≤ n ∧ n < a.2 + 2 := by
  induction qs generalizing first with
  | nil => simp [usage, lo.not_gt] at hi
  | cons q qs ih =>
    rw [usage_cons] at hi
    rw [alloc]
    by_cases head : n < q.next first
    · have mid : q.mode = .mid := by
        by_contra off
        rw [(q.off_mid first off).1] at head
        exact lo.not_gt head
      have bound : n < first + 2 := by simpa [next, mid] using head
      refine ⟨(q, first), ⟨List.mem_cons_self, mid, lo, bound⟩, ?_⟩
      rintro ⟨p, k⟩ ⟨mem, _, lower, _⟩
      rcases List.mem_cons.mp mem with eq | tail
      · exact eq
      · exact (head.not_ge ((alloc_bound tail).1.trans lower)).elim
    · have later := le_of_not_gt head
      obtain ⟨a, ⟨mem, mid, lower, upper⟩, unique⟩ := ih later hi
      refine ⟨a, ⟨List.mem_cons_of_mem _ mem, mid, lower, upper⟩, ?_⟩
      rintro b ⟨hb, bm, bl, bu⟩
      rcases List.mem_cons.mp hb with rfl | tail
      · change q.mode = .mid at bm
        rw [next, ite_eq_left bm] at later
        exact (later.not_gt bu).elim
      · exact unique b ⟨tail, bm, bl, bu⟩

theorem batch_preserves (qs : List ChordInput) (first : ℕ) (base : 1939 ≤ first)
    (fn : Assign) (old : CNF) (below : ∀ c ∈ old, ∀ l ∈ c, l.var < first)
    (sat : old.eval fn = true) :
    ∃ g : Assign, Agrees first fn g ∧ old.eval g = true ∧ (batchCNF qs first).eval g = true := by
  obtain ⟨g, keep, gates⟩ := batch_extend qs first base fn
  exact ⟨g, keep, (EncoderCircuit.cnf_eval_congr g fn old
    (fun c hc l hl => keep _ (below c hc l hl))).trans sat, gates⟩

end Db666.D2Geometry.ChordInput

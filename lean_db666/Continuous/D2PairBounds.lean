import D2PairStep

/-!
# D2-06. Literal bounds for the clauses of a chord pair

Every emitted literal uses an index below the final allocation cursor.
The gate trace controls the newly allocated outputs. The direct signed
equation adds no variables, including when its inputs are constants.
-/

namespace Db666.D2Geometry

open KSignedSum D2Pair EncoderCircuit

def PairQueries.Below (x : PairQueries) : Prop :=
  (∀ k ∈ x.cnf, ∀ l ∈ k, l.var < x.state.next) ∧
    x.left.below x.state.next ∧ x.right.below x.state.next

def PairOutput.Below (y : PairOutput) : Prop :=
  ∀ k ∈ y.cnf, ∀ l ∈ k, l.var < y.state.next

variable {start : ℕ}

/-- A valid gate sequence can skip identifiers. Its actual next cursor
is still an upper bound on the support of all its clauses. -/
theorem gate_clauses_below {gs : List Gate} (ok : Valid start gs) :
    start ≤ nextLower start gs ∧
      ∀ k ∈ clauses gs, ∀ l ∈ k, l.var < nextLower start gs := by
  induction gs generalizing start with
  | nil => simp [nextLower, clauses]
  | cons g gs ih =>
    obtain ⟨le, left, right, valid⟩ := ok
    obtain ⟨h, bound⟩ := ih valid
    have out : g.output < nextLower (g.output + 1) gs := h
    rw [clauses, nextLower, List.forall_mem_append]
    refine ⟨le.trans out.le, ?_, bound⟩
    cases kind : g.kind <;> simp [gateClauses, kind, pythonAnd, tseitinXor2, Lit.neg,
      out, left.trans out, right.trans out]

private theorem bit_mono {b : Bit} {n : ℕ} (low : b.below start) (le : start ≤ n) :
    b.below n := by
  cases b with
  | const => trivial
  | lit => exact Nat.lt_of_lt_of_le low le

private theorem bit_neg {b : Bit} (low : b.below start) : b.neg.below start := by
  cases b <;> exact low

private theorem emit_below {g : Clause} {bs : List Bit}
    (guard : ∀ l ∈ g, l.var < start) (low : ∀ b ∈ bs, b.below start) :
    ∀ k ∈ emit g bs, ∀ l ∈ k, l.var < start := by
  induction bs generalizing g with
  | nil => simpa [emit] using guard
  | cons b bs ih =>
    obtain ⟨hb, tail⟩ := List.forall_mem_cons.mp low
    rcases b with ⟨_ | _⟩ | l
    · exact ih guard tail
    · simp [emit]
    · apply ih _ tail
      rw [List.forall_mem_append]
      exact ⟨guard, by simpa using (show l.var < start from hb)⟩

private theorem rhs_below {g : Clause} {left right : Bit} (v : ℤ)
    (guard : ∀ l ∈ g, l.var < start) (dl : left.below start) (dr : right.below start) :
    ∀ k ∈ rhs g v left right, ∀ l ∈ k, l.var < start := by
  unfold rhs
  split_ifs
  · exact List.forall_mem_append.mpr
      ⟨emit_below guard (by simp [dl]), emit_below guard (by simp [bit_neg dr])⟩
  · exact List.forall_mem_append.mpr
      ⟨emit_below guard (by simp [bit_neg dl]), emit_below guard (by simp [dr])⟩
  · exact List.forall_mem_append.mpr
      ⟨emit_below guard (by simp [bit_neg dl, dr]), emit_below guard (by simp [dl, bit_neg dr])⟩
  · simpa using guard

private theorem choices_below {t : Term} (low : t.below start) :
    ∀ row ∈ choices t, ∀ l ∈ row.1, l.var < start := by
  rcases t with ⟨_ | l, pos⟩ <;> simp_all [choices, Term.below, Lit.neg]

private theorem rows_below {ts : List Term} (low : ∀ t ∈ ts, t.below start) :
    ∀ row ∈ rows ts, ∀ l ∈ row.1, l.var < start := by
  induction ts with
  | nil => simp [rows]
  | cons t ts ih =>
    obtain ⟨first, rest⟩ := List.forall_mem_cons.mp low
    intro row h
    obtain ⟨⟨g, v⟩, choice, inTail⟩ := List.mem_flatMap.mp h
    obtain ⟨⟨h, w⟩, prior, rfl⟩ := List.mem_map.mp inTail
    exact List.forall_mem_append.mpr ⟨choices_below first _ choice, ih rest _ prior⟩

/-- The guard, activation literals, signs and side indicators suffice to
bound every row of the direct encoding. -/
theorem direct_below {g : Clause} {ts : List Term} {left right : Bit}
    (guard : ∀ l ∈ g, l.var < start) (low : ∀ t ∈ ts, t.below start)
    (dl : left.below start) (dr : right.below start) :
    ∀ k ∈ direct g ts left right, ∀ l ∈ k, l.var < start := by
  intro k hk
  obtain ⟨⟨h, v⟩, row, clause⟩ := List.mem_flatMap.mp hk
  exact rhs_below v (List.forall_mem_append.mpr ⟨guard, rows_below low _ row⟩) dl dr k clause

variable {δ ε : Bit} {s : Lit} {m₁ m₂ : Option Lit}

private theorem factor_below (δ ε : Bit) (ds : s.var < start) :
    let f : Factors := ⟨δ, ε, s, start, start + 1⟩
    f.pos.var < start + f.gates.length := by
  rcases δ with ⟨_ | _⟩ | x <;> rcases ε with ⟨_ | _⟩ | y
  all_goals first | exact ds | exact Nat.lt_succ_self start | exact Nat.lt_succ_self (start + 1)

theorem pairCrossing_term_below (δ ε : Bit) (ds : s.var < start)
    (dm₁ : ∀ l ∈ m₁, l.var < start) (dm₂ : ∀ l ∈ m₂, l.var < start) :
    let c := pairCrossing δ ε s m₁ m₂ start
    c.term.below (start + (c.andGates ++ c.factors.gates).length) := by
  intro c
  have le := Nat.le_add_right start (c.andGates ++ c.factors.gates).length
  refine ⟨?_, ?_⟩
  · rw [List.length_append, ← Nat.add_assoc]
    cases m₁ <;> cases m₂ <;>
      first | exact factor_below δ ε ds | exact factor_below δ ε (Nat.lt_succ_of_lt ds)
  · intro l hl
    cases m₁ <;> cases m₂
    · contradiction
    · exact (dm₂ l hl).trans_le le
    · exact (dm₁ l hl).trans_le le
    · obtain rfl : (⟨start, true⟩ : Lit) = l := Option.some.inj hl
      rw [List.length_append, ← Nat.add_assoc]
      exact (Nat.lt_succ_self start).trans_le (Nat.le_add_right _ _)

namespace PairQueries.Below

variable {x : PairQueries}

private theorem finish (low : x.Below) {cross : Option Crossing}
    (valid : Valid x.state.next (Pair.mk x.left cross).gates)
    (alloc : nextLower x.state.next (Pair.mk x.left cross).gates =
      x.state.next + (Pair.mk x.left cross).gates.length)
    (terms : ∀ c ∈ cross, c.term.below (x.state.next + (Pair.mk x.left cross).gates.length)) :
    (x.finish cross).Below := by
  have gates := gate_clauses_below valid
  rw [alloc] at gates
  obtain ⟨le, bounds⟩ := gates
  unfold PairOutput.Below PairQueries.finish
  simp only [List.forall_mem_append]
  refine ⟨⟨fun k hk l hl => (low.1 k hk l hl).trans_le le, bounds⟩, ?_⟩
  apply direct_below (by simp) _ (bit_mono low.2.1 le) (bit_mono low.2.2 le)
  intro t ht
  obtain ⟨c, hc, rfl⟩ := List.mem_map.mp ht
  exact terms c (Option.mem_toList.mp hc)

theorem independent (low : x.Below) (df : δ.below x.state.next) (dg : ε.below x.state.next)
    (ds : s.var < x.state.next) (dm₁ : ∀ l ∈ m₁, l.var < x.state.next)
    (dm₂ : ∀ l ∈ m₂, l.var < x.state.next) :
    (x.finish (some (pairCrossing δ ε s m₁ m₂ x.state.next))).Below := by
  apply finish low (cross := some (pairCrossing δ ε s m₁ m₂ x.state.next))
    (pairCrossing_valid df dg ds dm₁ dm₂)
    (pairCrossing_alloc δ ε s m₁ m₂ x.state.next).1
  intro c hc
  obtain rfl := Option.some.inj hc
  exact pairCrossing_term_below δ ε ds dm₁ dm₂

theorem dependent (low : x.Below) : (x.finish none).Below :=
  finish low trivial rfl (by simp)

end PairQueries.Below
end Db666.D2Geometry

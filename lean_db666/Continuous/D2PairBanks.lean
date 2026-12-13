import D2SecondTheta

/-!
# D2-06. Caches of the two boundary comparisons

A valid cache records the satisfaction of each stored definition and
bounds every variable in it. This allows the two arm caches to survive
extensions made by each other or by the crossing and parity gates.
-/

namespace Db666.D2Geometry

open D2Incidence Theta2610Encoder KSignedSum D2Orientation

private theorem pair_order_bound {e f g : Edge}
    (hf : theta2610SimpleGraph.mustCross e f = true)
    (hg : theta2610SimpleGraph.mustCross e g = true)
    (ne : f ≠ g) (forward : Bool) : (ordAlong e forward f g).var < 1939 := by
  cases forward
  · exact order_bound hg hf ne.symm
  · exact order_bound hf hg ne

private theorem direct_below (s : D2Intervals.Side) (same : Bool) (i j : Fin 18)
    {a b : Option Lit} (o : Lit) (z : ℕ) {start : ℕ}
    (ha : ∀ l ∈ a, l.var < start) (hb : ∀ l ∈ b, l.var < start)
    (gate : (a.isSome && b.isSome && !same) = false) :
    (D2Intervals.query s same i j a b o ⟨z,true⟩).1.below start := by
  cases a <;> cases b <;> cases same <;>
    simp [D2Intervals.query, Bit.below, Lit.neg] at ha hb gate ⊢ <;> assumption

namespace FirstCache

def Ready (c : Cut theta2610SimpleGraph) (fn : Assign) (n : ℕ) (h : FirstCache) : Prop :=
  Good c fn h ∧ ∀ p j, h p = some j → j < n ∧ ∀ k ∈ p.cnf c j, ∀ l ∈ k, l.var < n

theorem ready_empty (c : Cut theta2610SimpleGraph) (fn : Assign) (n : ℕ) :
    Ready c fn n empty := ⟨good_empty c fn, by simp [empty]⟩

variable {c : Cut theta2610SimpleGraph} {fn : Assign} {h : FirstCache}

theorem Ready.lift {n N : ℕ} {g : Assign} (ok : Ready c fn n h)
    (keep : Agrees n fn g) (le : n ≤ N) : Ready c g N h := by
  constructor
  · intro p j mem
    obtain ⟨gate, sat⟩ := ok.1 p j mem
    exact ⟨gate, (EncoderCircuit.cnf_eval_congr g fn _ (fun k hk l hl =>
      keep _ ((ok.2 p j mem).2 k hk l hl))).trans sat⟩
  · intro p j mem
    obtain ⟨lo, low⟩ := ok.2 p j mem
    exact ⟨lo.trans_le le, fun k hk l hl => (low k hk l hl).trans_le le⟩

variable {start : ℕ}

theorem Ready.advance (ok : Ready c fn start h) {p : FirstCall}
    (low : inputsBelow c p start = true)
    (ha : ∀ l ∈ p.a, l.var < start) (hb : ∀ l ∈ p.b, l.var < start)
    (idx : Edge → Fin 18) :
    let s := step h c idx p start
    ∃ g : Assign, Agrees start fn g ∧ Ready c g s.next s.cache ∧ s.cnf.eval g = true ∧
      (∀ k ∈ s.cnf, ∀ l ∈ k, l.var < s.next) ∧ s.out.below s.next ∧
      (p.cnf c s.effective).eval g = true := by
  obtain ⟨g, stable, sat⟩ := step_extend idx h low fn
  have keep : Agrees start fn g := by
    intro i hi
    apply stable
    split
    · exact fun mem => hi.ne (List.mem_singleton.mp mem)
    · simp
  have le := step_le c idx h p start
  have old := ok.lift keep le
  have bound := step_below idx h low
  have now : Ready c g (step h c idx p start).next (step h c idx p start).cache := by
    refine ⟨Good.update idx old.1 sat, ?_⟩
    intro k j mem
    by_cases eq : k = p
    · subst k
      cases gate : p.gated with
      | false =>
        rw [direct c idx h gate] at mem
        exact old.2 p j mem
      | true =>
        cases saved : h p with
        | some val =>
          rw [hit c idx gate saved] at mem
          exact old.2 p j mem
        | none =>
          rw [miss c idx gate saved] at mem bound ⊢
          have eq : start = j := Option.some.inj (by simpa using mem)
          subst j
          exact ⟨Nat.lt_succ_self _, bound⟩
    · rw [other c idx h start eq] at mem
      exact old.2 k j mem
  refine ⟨g, keep, now, sat, bound, ?_, (step_iff idx old.1 p start).mp sat⟩
  cases gate : p.gated with
  | true =>
    rw [output, (p.gate c idx gate _).1]
    exact (now.2 p _ (stores c idx h gate start)).1
  | false =>
    rw [direct c idx h gate]
    exact direct_below .e1 (decide (p.g = p.f)) (idx p.f) (idx p.g) (p.ord c) start ha hb
      (by simpa [FirstCall.gated] using gate)

private theorem cross_of_bit {q : ChordInput} {n : ℕ} {a : Lit}
    (hq : q.c = c) (ha : (q.bits n).t1 = some a) :
    theta2610SimpleGraph.mustCross c.e1 q.f = true := by
  subst c
  refine (theta2610SimpleGraph.mustCross_symm q.c.e1 q.f).trans ?_
  apply q.first_crossing
  cases m : q.mode <;> simp [ChordInput.bits, chordBits, m] at ha ⊢

theorem Ready.pair (ok : Ready c fn start h) {q d : ChordInput} {n m : ℕ}
    (hq : q.c = c) (hd : d.c = c) (ne : q.f ≠ d.f) (loq : 1939 ≤ n) (lod : 1939 ≤ m)
    (bq : q.next n ≤ start) (bd : d.next m ≤ start) (idx : Edge → Fin 18) :
    let p := FirstCall.pair q n d m
    let s := step h c idx p start
    ∃ g : Assign, Agrees start fn g ∧ Ready c g s.next s.cache ∧ s.cnf.eval g = true ∧
      (∀ k ∈ s.cnf, ∀ l ∈ k, l.var < s.next) ∧ s.out.below s.next ∧
      (p.cnf c s.effective).eval g = true := by
  let p := FirstCall.pair q n d m
  have lowq : ∀ l ∈ p.a, l.var < start :=
    fun l hl => ((q.bits_below n loq).1 l hl).trans_le bq
  have lowd : ∀ l ∈ p.b, l.var < start :=
    fun l hl => ((d.bits_below m lod).1 l hl).trans_le bd
  refine ok.advance (p := p) ?_ lowq lowd idx
  cases gate : p.gated with
  | false => simp [inputsBelow, gate]
  | true =>
    obtain ⟨a, b, ha, hb, _⟩ := p.gate_iff.mp gate
    have h₁ := cross_of_bit (n := n) hq ha
    have h₂ := cross_of_bit (n := m) hd hb
    have ord : (p.ord c).var < start :=
      (pair_order_bound h₁ h₂ ne _).trans_le (loq.trans ((q.le_next n).trans bq))
    simp [inputsBelow, gate, ha, hb, lowq a ha, lowd b hb, ord]

end FirstCache

namespace SecondCache

def Ready (c : Cut theta2610SimpleGraph) (fn : Assign) (n : ℕ) (h : SecondCache) : Prop :=
  Good c fn h ∧ ∀ p j, h p = some j → j < n ∧ ∀ k ∈ p.cnf c j, ∀ l ∈ k, l.var < n

theorem ready_empty (c : Cut theta2610SimpleGraph) (fn : Assign) (n : ℕ) :
    Ready c fn n empty := ⟨good_empty c fn, by simp [empty]⟩

variable {c : Cut theta2610SimpleGraph} {fn : Assign} {h : SecondCache}

theorem Ready.lift {n N : ℕ} {g : Assign} (ok : Ready c fn n h)
    (keep : Agrees n fn g) (le : n ≤ N) : Ready c g N h := by
  constructor
  · intro p j mem
    obtain ⟨gate, sat⟩ := ok.1 p j mem
    exact ⟨gate, (EncoderCircuit.cnf_eval_congr g fn _ (fun k hk l hl =>
      keep _ ((ok.2 p j mem).2 k hk l hl))).trans sat⟩
  · intro p j mem
    obtain ⟨lo, low⟩ := ok.2 p j mem
    exact ⟨lo.trans_le le, fun k hk l hl => (low k hk l hl).trans_le le⟩

variable {start : ℕ}

theorem Ready.advance (ok : Ready c fn start h) {p : SecondCall}
    (low : inputsBelow c p start = true)
    (ha : ∀ l ∈ p.a, l.var < start) (hb : ∀ l ∈ p.b, l.var < start)
    (idx : Edge → Fin 18) :
    let s := step h c idx p start
    ∃ g : Assign, Agrees start fn g ∧ Ready c g s.next s.cache ∧ s.cnf.eval g = true ∧
      (∀ k ∈ s.cnf, ∀ l ∈ k, l.var < s.next) ∧ s.out.below s.next ∧
      (p.cnf c s.effective).eval g = true := by
  obtain ⟨g, stable, sat⟩ := step_extend idx h low fn
  have keep : Agrees start fn g := by
    intro i hi
    apply stable
    split
    · exact fun mem => hi.ne (List.mem_singleton.mp mem)
    · simp
  have le := step_le c idx h p start
  have old := ok.lift keep le
  have bound := step_below idx h low
  have now : Ready c g (step h c idx p start).next (step h c idx p start).cache := by
    refine ⟨Good.update idx old.1 sat, ?_⟩
    intro k j mem
    by_cases eq : k = p
    · subst k
      cases gate : p.gated with
      | false =>
        rw [direct c idx h gate] at mem
        exact old.2 p j mem
      | true =>
        cases saved : h p with
        | some val =>
          rw [hit c idx gate saved] at mem
          exact old.2 p j mem
        | none =>
          rw [miss c idx gate saved] at mem bound ⊢
          have eq : start = j := Option.some.inj (by simpa using mem)
          subst j
          exact ⟨Nat.lt_succ_self _, bound⟩
    · rw [other c idx h start eq] at mem
      exact old.2 k j mem
  refine ⟨g, keep, now, sat, bound, ?_, (step_iff idx old.1 p start).mp sat⟩
  cases gate : p.gated with
  | true =>
    rw [output, (p.gate c idx gate _).1]
    exact (now.2 p _ (stores c idx h gate start)).1
  | false =>
    rw [direct c idx h gate]
    exact direct_below .e2 (decide (p.g = p.f)) (idx p.f) (idx p.g) (p.ord c) start ha hb
      (by simpa [SecondCall.gated] using gate)

private theorem cross_of_bit {q : ChordInput} {n : ℕ} {a : Lit}
    (hq : q.c = c) (ha : (q.bits n).t2 = some a) :
    theta2610SimpleGraph.mustCross c.e2 q.f = true := by
  subst c
  refine (theta2610SimpleGraph.mustCross_symm q.c.e2 q.f).trans ?_
  apply q.second_crossing
  cases m : q.mode <;> simp [ChordInput.bits, chordBits, m] at ha ⊢

theorem Ready.pair (ok : Ready c fn start h) {q d : ChordInput} {n m : ℕ}
    (hq : q.c = c) (hd : d.c = c) (ne : q.f ≠ d.f) (loq : 1939 ≤ n) (lod : 1939 ≤ m)
    (bq : q.next n ≤ start) (bd : d.next m ≤ start) (idx : Edge → Fin 18) :
    let p := SecondCall.pair q n d m
    let s := step h c idx p start
    ∃ g : Assign, Agrees start fn g ∧ Ready c g s.next s.cache ∧ s.cnf.eval g = true ∧
      (∀ k ∈ s.cnf, ∀ l ∈ k, l.var < s.next) ∧ s.out.below s.next ∧
      (p.cnf c s.effective).eval g = true := by
  let p := SecondCall.pair q n d m
  have lowq : ∀ l ∈ p.a, l.var < start :=
    fun l hl => ((q.bits_below n loq).2.1 l hl).trans_le bq
  have lowd : ∀ l ∈ p.b, l.var < start :=
    fun l hl => ((d.bits_below m lod).2.1 l hl).trans_le bd
  refine ok.advance (p := p) ?_ lowq lowd idx
  cases gate : p.gated with
  | false => simp [inputsBelow, gate]
  | true =>
    obtain ⟨a, b, ha, hb, _⟩ := p.gate_iff.mp gate
    have h₁ := cross_of_bit (n := n) hq ha
    have h₂ := cross_of_bit (n := m) hd hb
    have ord : (p.ord c).var < start :=
      (pair_order_bound h₂ h₁ ne.symm _).trans_le (loq.trans ((q.le_next n).trans bq))
    simp [inputsBelow, gate, ha, hb, lowq a ha, lowd b hb, ord]

end SecondCache

end Db666.D2Geometry

import D2SecondTheta

/-!
# D2-06. Reusing directed chord queries across pair constraints

The cache records both the meanings and the bounds of stored bits.
The constant false is reserved for the case without an independent
crossing. It cannot be the literal returned by a directed query, even
when that literal evaluates to false.
-/

namespace Db666.D2Geometry.MeetCache

open D2Incidence Theta2610Encoder KSignedSum

def Ready (c : Cut theta2610SimpleGraph) (fn : Assign) (n : ℕ) (h : MeetCache) : Prop :=
  Good c fn h ∧ ∀ k b, h k = some b → b.below n ∧ b ≠ .const false

theorem ready_empty (c : Cut theta2610SimpleGraph) (fn : Assign) (n : ℕ) :
    Ready c fn n empty :=
  ⟨good_empty c fn, by simp [empty]⟩

variable {c : Cut theta2610SimpleGraph} {fn : Assign} {n : ℕ} {h : MeetCache}
variable {g : Assign} {N : ℕ}

/-- Only the order literals used in the selected branch need to agree. -/
theorem value_congr (p : MeetInput) (base : 1939 ≤ n) (keep : Agrees n fn g) :
    p.value g = p.value fn := by
  have stable {l : Lit} (lo : l.var < 1939) : l.eval g = l.eval fn := by
    rw [Lit.eval, Lit.eval, keep _ (lo.trans_le base)]
  unfold MeetInput.value
  cases mode : p.q.mode with
  | v1v2 _ => rfl
  | v1Tail => exact stable (p.second_below (.inl mode)).2
  | v1Head => exact stable (p.second_below (.inr (.inl mode))).1
  | v2Head => exact stable (p.first_below (.inl mode)).1
  | v2Tail => exact stable (p.first_below (.inr (.inl mode))).2
  | mid =>
    rw [stable (p.first_below (.inr (.inr mode))).1,
      stable (p.second_below (.inr (.inr mode))).1]
    rfl

theorem Ready.lift (ok : Ready c fn n h) (base : 1939 ≤ n) (keep : Agrees n fn g) (le : n ≤ N) :
    Ready c g N h := by
  constructor
  · intro p cut b found
    rw [Bit.congr keep (ok.2 _ _ found).1, ok.1 p cut b found, value_congr p base keep]
  · intro k b found
    obtain ⟨low, ne⟩ := ok.2 k b found
    refine ⟨?_, ne⟩
    cases b with
    | const _ => trivial
    | lit l => exact lt_of_lt_of_le (show l.var < n from low) le

private theorem valid_out (ok : Ready c fn n h) (base : 1939 ≤ n) (p : MeetInput) :
    (step h p n).out.below (step h p n).next ∧ (step h p n).out ≠ .const false := by
  cases found : h p.key with
  | some b =>
    rw [hit found]
    exact ok.2 p.key b found
  | none =>
    rw [miss found]
    refine ⟨p.bit_below base, ?_⟩
    change p.bit n ≠ .const false
    unfold MeetInput.bit
    cases p.q.mode <;> simp [meetBit]

theorem Ready.issue (ok : Ready c fn n h) (base : 1939 ≤ n) (p : MeetInput)
    (cut : p.q.c = c) :
    let s := step h p n
    ∃ g : Assign, Agrees n fn g ∧ Ready c g s.next s.cache ∧ s.cnf.eval g = true ∧
      (∀ k ∈ s.cnf, ∀ l ∈ k, l.var < s.next) ∧ s.out.below s.next ∧
      s.out ≠ .const false ∧ s.out.eval g = p.value g := by
  obtain ⟨g, fix, sat⟩ := step_extend h p base fn
  have keep : Agrees n fn g := by
    intro i hi
    exact fix i (fun mem => hi.ne ((allocated_iff i).mp mem).2.2)
  have old := ok.lift base keep (step_le h p n)
  have value := (step_iff old.1 cut n).mp sat
  have valid := valid_out ok base p
  refine ⟨g, keep, ⟨old.1.step_ok cut value, ?_⟩, sat, step_below h p base,
    valid.1, valid.2, value⟩
  intro k b found
  by_cases eq : k = p.key
  · subst k
    rw [stores] at found
    exact Option.some.inj found ▸ valid
  · rw [other h p n eq] at found
    exact old.2 k b found

end Db666.D2Geometry.MeetCache

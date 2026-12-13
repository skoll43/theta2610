import D2MeetCases
import D2MeetInputs

/-!
# D2-03. The literal returned by a first call to meets_chord(g,f)

The two directions of a comparison are separate arguments. Signed
order literals can be reused directly, including in a reversed test.
-/

namespace Db666.D2Geometry

open D2Incidence Theta2610Encoder KSignedSum

def meetBit (m : D2Chord.Mode) (a b c d z : Lit) : Bit :=
  match m with
  | .v1v2 _ => .const true
  | .v1Tail => .lit d
  | .v1Head => .lit c
  | .v2Head => .lit a
  | .v2Tail => .lit b
  | .mid => .lit z

def meetCNF (m : D2Chord.Mode) (a c z : Lit) : CNF :=
  if m = .mid then tseitinXor2 a c z else []

theorem meetCNF_iff (m : D2Chord.Mode) (a b c d z : Lit) (fn : Assign) :
    (meetCNF m a c z).eval fn = true ↔
    (meetBit m a b c d z).eval fn = meetsBy m (a.eval fn) (b.eval fn) (c.eval fn) (d.eval fn) := by
  cases m <;> simp [meetCNF, meetBit, Bit.eval, meetsBy, tseitin_xor2_iff] <;> rfl

namespace MeetInput

variable (p : MeetInput)

def bit (n : ℕ) : Bit := meetBit p.q.mode p.a p.b p.c p.d ⟨n,true⟩
def cnf (n : ℕ) : CNF := meetCNF p.q.mode p.a p.c ⟨n,true⟩
def next (n : ℕ) : ℕ := if p.q.mode = .mid then n+1 else n
def value (fn : Assign) : Bool :=
  meetsBy p.q.mode (p.a.eval fn) (p.b.eval fn) (p.c.eval fn) (p.d.eval fn)

theorem cnf_iff (n : ℕ) (fn : Assign) :
    (p.cnf n).eval fn = true ↔ (p.bit n).eval fn = p.value fn :=
  meetCNF_iff ..

theorem le_next (n : ℕ) : n ≤ p.next n := by unfold next; split <;> omega

theorem cnf_length (n : ℕ) : (p.cnf n).length = 4 * (p.next n - n) := by
  unfold cnf meetCNF next
  split <;> simp [tseitinXor2]

theorem bit_below {n : ℕ} (base : 1939 ≤ n) : (p.bit n).below (p.next n) := by
  unfold bit next
  cases h : p.q.mode with
  | v1v2 _ => trivial
  | v1Tail => exact (p.second_below (.inl h)).2.trans_le base
  | v1Head => exact (p.second_below (.inr (.inl h))).1.trans_le base
  | v2Head => exact (p.first_below (.inl h)).1.trans_le base
  | v2Tail => exact (p.first_below (.inr (.inl h))).2.trans_le base
  | mid => exact Nat.lt_succ_self n

theorem cnf_below {n : ℕ} (base : 1939 ≤ n) :
    ∀ k ∈ p.cnf n, ∀ l ∈ k, l.var < p.next n := by
  unfold cnf meetCNF next
  split
  · rename_i h
    have a := (p.first_below (.inr (.inr h))).1.trans_le base
    have c := (p.second_below (.inr (.inr h))).1.trans_le base
    simp [tseitinXor2, Lit.neg, a.le, c.le]
  · simp

/-- Only the variable allocated by this call, if any, may change. -/
theorem gates_extend (n : ℕ) (base : 1939 ≤ n) (fn : Assign) :
    ∃ g : Assign, (∀ i, i ≠ n ∨ p.q.mode ≠ .mid → g i = fn i) ∧ (p.cnf n).eval g = true := by
  by_cases h : p.q.mode = .mid
  · let g : Assign := fun i => if i = n then p.a.eval fn != p.c.eval fn else fn i
    have keep (l : Lit) (lt : l.var < 1939) : l.eval g = l.eval fn := by
      simp [Lit.eval,g,(lt.trans_le base).ne]
    refine ⟨g,fun i hi => ite_eq_right (hi.resolve_right (not_not.mpr h)),?_⟩
    rw [cnf, meetCNF, ite_eq_left h, tseitin_xor2_iff,
      keep p.a (p.first_below (.inr (.inr h))).1, keep p.c (p.second_below (.inr (.inr h))).1]
    simp [Lit.eval,g]
  · exact ⟨fn,fun _ _ => rfl,by simp [cnf,meetCNF,h,CNF.eval]⟩

end MeetInput

end Db666.D2Geometry

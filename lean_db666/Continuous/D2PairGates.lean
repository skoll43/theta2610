import Db666Verify.D2Pair
import Db666Verify.KGroupedSum

/-!
# D2-06. Emitting the gates and signed equation of one chord pair

The two boundary queries and both directed membership queries have
already been resolved. Their outputs and the orientation factors lie
below the first fresh variable. The signed trace is read entirely from
that previous assignment, before evaluating any gates of the pair.
-/

namespace Db666.D2Geometry

open KSignedSum D2Pair EncoderCircuit

/-- An AND is needed only for two syntactic literals. The first XOR
immediately follows the AND when it is present. -/
def pairCrossing (deltaF deltaG : Bit) (sgn : Lit) (m₁ m₂ : Option Lit)
    (start : Nat) : Crossing :=
  let next := start + (if m₁.isSome && m₂.isSome then 1 else 0)
  ⟨⟨deltaF, deltaG, sgn, next, next + 1⟩, m₁, m₂, start⟩

variable {fn : Assign} {start : Nat} {deltaF deltaG left right : Bit}
variable {sgn : Lit} {m₁ m₂ : Option Lit}

theorem pairCrossing_valid (df : deltaF.below start) (dg : deltaG.below start)
    (ds : sgn.var < start) (dm₁ : ∀ l ∈ m₁, l.var < start) (dm₂ : ∀ l ∈ m₂, l.var < start) :
    let c := pairCrossing deltaF deltaG sgn m₁ m₂ start
    Valid start (c.andGates ++ c.factors.gates) := by
  cases m₁ <;> cases m₂ <;> cases deltaF <;> cases deltaG <;>
    simp [pairCrossing, Bit.below, Crossing.andGates, Factors.gates, Valid] at *
  all_goals repeat' first | omega | exact Nat.le_refl _ | exact Nat.lt_succ_self _ | constructor

theorem pairCrossing_alloc (deltaF deltaG : Bit) (sgn : Lit) (m₁ m₂ : Option Lit)
    (start : Nat) :
    let c := pairCrossing deltaF deltaG sgn m₁ m₂ start
    let gs := c.andGates ++ c.factors.gates
    nextLower start gs = start + gs.length ∧ gs.length ≤ 3 := by
  cases m₁ <;> cases m₂ <;> cases deltaF <;> cases deltaG <;>
    simp [pairCrossing, Crossing.andGates, Factors.gates, nextLower]

private theorem hit_preserved {b : Assign} (same : Agrees start fn b)
    {m : Option Lit} (low : ∀ l ∈ m, l.var < start) : hit b m = hit fn m := by
  cases m with
  | none => rfl
  | some l => exact Bit.congr (x := .lit l) same (low l rfl)

/-- Changing values at unreserved IDs cannot change the geometric event.
No equation about these new values is needed. -/
theorem pairCrossing_events {b : Assign} (same : Agrees start fn b)
    (df : deltaF.below start) (dg : deltaG.below start) (ds : sgn.var < start)
    (dm₁ : ∀ l ∈ m₁, l.var < start) (dm₂ : ∀ l ∈ m₂, l.var < start) :
    let c := pairCrossing deltaF deltaG sgn m₁ m₂ start
    c.events b = c.events fn := by
  have signEq : sgn.eval b = sgn.eval fn := Bit.congr (x := .lit sgn) same ds
  simp only [Crossing.events, pairCrossing, Factors.product, hit_preserved same dm₁,
    hit_preserved same dm₂, Bit.congr same df, Bit.congr same dg, signEq]
  rfl

/-- All old clauses keep their previous truth values, whether true or false. -/
theorem pair_prefix {b : Assign} (same : Agrees start fn b) (old : CNF)
    (low : ∀ cl ∈ old, ∀ l ∈ cl, l.var < start) : old.eval b = old.eval fn :=
  cnf_eval_congr _ _ _ fun cl hc l hl => same _ (low cl hc l hl)

theorem extend_pair (df : deltaF.below start) (dg : deltaG.below start)
    (ds : sgn.var < start) (dm₁ : ∀ l ∈ m₁, l.var < start) (dm₂ : ∀ l ∈ m₂, l.var < start)
    (dl : left.below start) (dr : right.below start)
    (trace : SideTrace (left.eval fn) ((pairCrossing deltaF deltaG sgn m₁ m₂ start).events fn)
      (right.eval fn)) :
    let p : Pair := ⟨left, some (pairCrossing deltaF deltaG sgn m₁ m₂ start)⟩
    let b := EncoderCircuit.extend p.gates fn
    Agrees start fn b ∧ Defined b p.gates ∧ (clauses p.gates).eval b = true ∧
      (p.emit [] right).eval b = true := by
  intro p b
  have valid : Valid start p.gates := pairCrossing_valid df dg ds dm₁ dm₂
  have same : Agrees start fn b := extend_preserves_below p.gates start fn valid
  have sat : (clauses p.gates).eval b = true := extend_satisfies p.gates start fn valid
  have defs := (defined_iff b p.gates).mpr sat
  refine ⟨same, defs, sat, chord_chord b p right defs ?_⟩
  change SideTrace (left.eval b) ((pairCrossing deltaF deltaG sgn m₁ m₂ start).events b)
    (right.eval b)
  rw [Bit.congr same dl, Bit.congr same dr, pairCrossing_events same df dg ds dm₁ dm₂]
  exact trace

/-- Adjacent parents require neither a sign query nor any auxiliary gates.
The assignment is unchanged everywhere, including above the cursor. -/
theorem extend_pair_dependent (start : Nat)
    (trace : SideTrace (left.eval fn) [] (right.eval fn)) :
    let p : Pair := ⟨left, none⟩
    let b := EncoderCircuit.extend p.gates fn
    Agrees start fn b ∧ Defined b p.gates ∧ (clauses p.gates).eval b = true ∧
      (p.emit [] right).eval b = true := by
  intro p b
  have defs : Defined b p.gates := (defined_iff b p.gates).mpr rfl
  exact ⟨fun _ _ => rfl, defs, rfl, chord_chord b p right defs trace⟩

end Db666.D2Geometry

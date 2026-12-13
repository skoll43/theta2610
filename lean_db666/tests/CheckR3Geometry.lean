import R3PatchOrder

/-! Small independent kernel regressions for the R-III layer. -/

namespace Db666.CheckR3

open R3 Theta2610Encoder

private def t : Triple := ⟨0,3,5⟩

theorem first_triple : t.Valid ∧ ¬ (Triple.mk 0 3 4).Valid := by
  unfold Triple.Valid Cross t
  decide

theorem first_sides :
    (others 0 3 5).length = 12 ∧ (others 3 0 5).length = 13 ∧
    (others 5 0 3).length = 13 ∧ (4 : Edge) ∈ others 0 3 5 ∧
    (4 : Edge) ∉ others 3 0 5 ∧ (4 : Edge) ∉ others 5 0 3 := by decide

theorem selected :
    Affected t 0 3 5 ∧ Affected t 3 5 0 ∧ Affected t 5 0 3 ∧
    ¬ Affected t 0 3 4 ∧ ¬ Affected t 4 0 5 ∧ ¬ Affected t 5 3 3 := by decide

theorem transpositions :
    perm t 0 3 = 5 ∧ perm t 0 5 = 3 ∧ perm t 3 5 = 0 ∧
    perm t 5 0 = 3 ∧ perm t 0 4 = 4 ∧ perm t 4 3 = 3 := by decide

private def toy : Request := ⟨[(⟨133,true⟩,⟨146,false⟩)], ⟨134,true⟩⟩
private def on (xs : List Nat) : Assign := fun n => xs.contains n
private def yes (n : Nat) : Lit := ⟨n,true⟩
private def no (n : Nat) : Lit := ⟨n,false⟩

theorem numbering :
    compile [toy,⟨[],no 3⟩,toy] 83783 =
      (83785, [[no 83783,no 133,yes 146], [no 83783,yes 133,no 146],
               [yes 83783,yes 134], [no 3],
               [no 83784,no 133,yes 146], [no 83784,yes 133,no 146],
               [yes 83784,yes 134]]) := by decide

/-- Inputs 133 and -146 differ. The blocker may be unused when the goal is true. -/
theorem optional :
    (toy.emit 83783).eval (on [134]) = true ∧
    (toy.emit 83783).eval (on [134,83783]) = true := by decide

theorem blocker_needed :
    (toy.emit 83783).eval (on []) = false ∧
    (toy.emit 83783).eval (on [83783]) = true := by decide

/-- With equal signed inputs, even a true goal cannot excuse a false witness. -/
theorem false_witness :
    (toy.emit 83783).eval (on [133,83783]) = false ∧
    (toy.emit 83783).eval (on [133,134,83783]) = false ∧
    (toy.emit 83783).eval (on [133,134]) = true := by decide

open Template Template.Strand

theorem model_order :
    Exterior.clock false up middle < Exterior.clock false up down ∧
    Exterior.clock true up down < Exterior.clock true up middle := by
  simp only [Exterior.clock, Exterior.slot_strict.lt_iff_lt, ← abscissa_strict.lt_iff_lt,
    abscissa_time]
  norm_num [meetX, phase]

#print axioms first_triple
#print axioms first_sides
#print axioms selected
#print axioms transpositions
#print axioms numbering
#print axioms optional
#print axioms blocker_needed
#print axioms false_witness
#print axioms model_order

end Db666.CheckR3

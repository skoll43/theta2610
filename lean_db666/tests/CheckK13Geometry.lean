import K13Sphere
import K13Counts

/-! Small kernel regressions that require no instance of a spherical drawing. -/

namespace Db666.CheckK13

open K13

theorem pole_order :
    ((List.finRange 3).map (spoke false), (List.finRange 3).map (spoke true)) =
      ([0,8,2],[1,7,17]) ∧
    ((List.finRange 3).map (tip false), (List.finRange 3).map (tip true)) =
      ([2,8,3],[2,7,16]) ∧ outward false = true ∧ outward true = false := by decide

theorem bank_return :
    (Spot.mk 1 (.bank 0 true)).slot = 29 ∧
    (Spot.mk 1 (.bank 13 true)).slot = 42 ∧
    (Spot.mk 1 .corner).slot = 43 ∧
    (Spot.mk 1 (.bank 13 false)).slot = 44 ∧
    (Spot.mk 1 (.bank 0 false)).slot = 57 := by decide

theorem omitted_arm :
    inArc ⟨0,.corner⟩ ⟨2,.corner⟩ ⟨1,.bank 13 false⟩ = true ∧
    inArc ⟨0,.corner⟩ ⟨1,.corner⟩ ⟨2,.bank 0 true⟩ = false ∧
    inArc ⟨1,.corner⟩ ⟨2,.corner⟩ ⟨0,.corner⟩ = false := by decide

theorem opposite_banks :
    inArc ⟨0,.bank 4 true⟩ ⟨1,.bank 2 true⟩ ⟨0,.bank 4 false⟩ = true ∧
    inArc ⟨0,.bank 4 false⟩ ⟨1,.bank 2 true⟩ ⟨0,.bank 4 true⟩ = false := by decide

private def bit (i : Nat) := E.input ⟨i,true⟩
private def falseSides : Sides := fun _ _ _ _ _ => false
private def row : Equation :=
  ⟨[bit 1,bit 2], .const true, .const false, some (bit 3,bit 4)⟩

theorem two_guards (a : Assign) :
    row.Holds a falseSides ↔ (a 1 = false → a 2 = false → a 3 = true ∧ a 4 = true) := by
  simp [row, Equation.Holds, Equation.value, bit, E.eval, Lit.eval, B.eval, D2Pair.sign]
  cases a 1 <;> cases a 2 <;> cases a 3 <;> cases a 4 <;> decide

theorem sharing :
    let x := E.xor (bit 1) (bit 2)
    let r := compile [.get x,.get x.neg,.fresh x,.get x] (Pool.start 1939)
    r.pool.next = 1941 ∧ r.cnf.length = 8 ∧ r.pool.lit x.neg = ⟨1940,false⟩ := by
  simp [compile, instruction, fetch, bit, request, skip, seqC, issue, Pool.start, Pool.add,
    Pool.lit, Pool.named, define, EncoderCircuit.gateClauses, tseitinXor2, Lit.neg]

theorem side_scope :
    let one := E.side false 1 0 1 5
    let two := E.side false 1 0 1 6
    let r := compile [.get one,.get two,.get one] (Pool.start 1939)
    r.pool.next = 1941 ∧ r.cnf = [] ∧ r.pool.lit one = ⟨1939,true⟩ ∧
      r.pool.lit two = ⟨1940,true⟩ := by
  simp [compile, instruction, fetch, request, skip, seqC, issue, Pool.start, Pool.add,
    Pool.lit, Pool.named, define]
  rw [Std.HashMap.getElem_insert]
  simp

#print axioms pole_order
#print axioms bank_return
#print axioms omitted_arm
#print axioms opposite_banks
#print axioms two_guards
#print axioms sharing
#print axioms side_scope

end Db666.CheckK13

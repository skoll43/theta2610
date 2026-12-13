import Db666Verify.D2Intervals
import Db666Verify.D2Boundary
import Db666Verify.D2Orientation

/-!
# D2-04. The first endpoint block of the boundary

Exercise the turn from stretch 7 to stretch 0, both directions along the
banks, signed literals, and the exact domain of the same-edge shortcut.
The guard examples use the signed-sum clauses emitted by the consumer.
-/

namespace Db666.CheckD2FirstGeometry

open D2Intervals D2Orientation Theta2610Encoder KSignedSum

/-- Put stretch 0 at the origin. The third mark now has the smallest
linear coordinate, yet the corner still lies strictly between the banks. -/
theorem seam (i j k : Fin 18) :
    let p := D2Boundary.rotate 36 (position .e1 ⟨some false, i⟩)
    let q := D2Boundary.rotate 36 (position .e1 ⟨none, j⟩)
    let r := D2Boundary.rotate 36 (position .e1 ⟨some true, k⟩)
    p.val / 18 = 6 ∧ q.val / 18 = 7 ∧ r.val / 18 = 0 ∧ r < p ∧ p < q ∧
      cwStrictBetween 144 p.val q.val r.val = true := by
  dsimp only
  rw [D2Boundary.cwStrictBetween_rotate]
  have steps : (position .e1 ⟨some false, i⟩).val < (position .e1 ⟨some true, k⟩).val := by
    simp only [position]
    omega
  rw [KPortOrder.cwStrictBetween_of_lt _ _ _ steps]
  simp [D2Boundary.rotate, position, Fin.lt_def]
  rw [show (36 : Fin (8 * 18)).val = 36 by rfl]
  grind

variable {n : Nat} (x₂ : Port n)

theorem across_corner (i j k : Fin n) :
    inArc ⟨some false, i⟩ x₂ .e1 ⟨none, j⟩ = true ∧
    inArc ⟨none, j⟩ x₂ .e1 ⟨some true, k⟩ = true ∧
    inArc ⟨some true, k⟩ x₂ .e1 ⟨none, j⟩ = false ∧
    inArc ⟨none, j⟩ x₂ .e1 ⟨some false, i⟩ = false := by
  simp [inArc_eq_ordered, endpoint, ordered, position]
  grind

/-- Strict comparisons include ties. The corner and bank 0 follow
increasing rank, whereas bank 6 follows decreasing rank. -/
theorem within_stretch (i j : Fin n) :
    (inArc ⟨some false, i⟩ x₂ .e1 ⟨some false, j⟩ = true ↔ j < i) ∧
    (inArc ⟨none, i⟩ x₂ .e1 ⟨none, j⟩ = true ↔ i < j) ∧
    (inArc ⟨some true, i⟩ x₂ .e1 ⟨some true, j⟩ = true ↔ i < j) := by
  simp [inArc_eq_ordered, endpoint, ordered, position, Fin.lt_def]
  grind

/-- Two negative input literals and a negative output literal. In the
underlying assignment the value of z complements geometric membership. -/
theorem negative_output (fn : Assign) (a b o z : Lit) (i j : Fin n) (ne : i ≠ j)
    (order : o.eval fn = decide (i.val < j.val)) :
    let call := query .e1 false i j (some a.neg) (some b.neg) o z.neg
    call.1 = .lit z.neg ∧ call.2.length = 6 ∧
    (call.2.eval fn = true ↔ z.eval fn =
      !inArc ⟨some (!a.eval fn), i⟩ x₂ .e1 ⟨some (!b.eval fn), j⟩) := by
  refine ⟨rfl, rfl, ?_⟩
  have eq := bankCNF_iff_inArc fn .e1 a.neg b.neg o z.neg
    ⟨some (a.neg.eval fn), i⟩ x₂ i j rfl ne order
  rw [lit_eval_neg, lit_eval_neg, lit_eval_neg] at eq
  exact eq.trans (by cases z.eval fn <;> simp)

/-- For the opposite port the caller reads the negated literal directly.
The unused order and output literals can be arbitrary. -/
theorem opposite_port (fn : Assign) (a o z : Lit) (i : Fin n) :
    let call := query .e1 true i i (some a) (some a.neg) o z
    call = (.lit a.neg, []) ∧ call.1.eval fn =
      inArc ⟨some (a.eval fn), i⟩ x₂ .e1 ⟨some (a.neg.eval fn), i⟩ := by
  have valid : ValidBanks true (⟨some (a.eval fn), i⟩ : Port n) ⟨some (a.neg.eval fn), i⟩ := by
    simp [ValidBanks, lit_eval_neg]
  refine ⟨rfl, ?_⟩
  rw [← value_eq_inArc _ _ .e1 true _ valid]
  exact lit_eval_neg _ _

/-- For both possible bases and each incident or middle leg the first
guard is active exactly when the query and the endpoint are distinct. -/
theorem active_iff_distinct (leg : Leg) (head sign : Bool) (i : Fin n) :
    let x : Port n := ⟨some (endpointBank .e1 leg head sign), i⟩
    let q : Port n := ⟨some (queryBank head sign), i⟩
    guardBit .e1 leg head = false ↔ x ≠ q := by
  rcases leg with _ | (_ | _) <;> cases head <;> cases sign <;>
    simp [guardBit, endpointBank, queryBank]

/-- A tail call in middle mode with order and sign both false revisits
the very same point on stretch 6. The shortcut returns true here. -/
theorem coincident_counterexample (i : Fin n) :
    let x : Port n := ⟨some (endpointBank .e1 (.mid false) false false), i⟩
    let q : Port n := ⟨some (queryBank false false), i⟩
    guardBit .e1 (.mid false) false = true ∧ q = x ∧ ¬ValidBanks true x q ∧
      value .e1 true x q = true ∧ inArc x x₂ .e1 q = false := by
  refine ⟨rfl, rfl, fun h => h.2 rfl, rfl, ?_⟩
  exact Bool.eq_false_iff.mpr fun h => (Fin.lt_irrefl i) (((within_stretch x₂ i i).1).mp h)

/-- In the actual guarded sum, replace the same-edge shortcut by the
strict geometric answer. This works even in the coincident case above,
since the guard then disables the equation. -/
theorem mid_consumer (fn : Assign) (a o s z : Lit) (head : Bool) (i : Fin n)
    (terms : List Term) (rhsBit : Bit)
    (bank : a.eval fn = endpointBank .e1 (.mid (o.eval fn)) head (s.eval fn)) :
    let g : Clause := [if head then o else o.neg]
    let b := if head then s.neg else s
    let call := query .e1 true i i (some a) (some b) o z
    let inside := inArc ⟨some (a.eval fn), i⟩ x₂ .e1 ⟨some (b.eval fn), i⟩
    (direct g terms call.1 rhsBit).eval fn =
      (direct g terms (.const inside) rhsBit).eval fn := by
  have guard : Clause.eval fn [if head then o else o.neg] =
      guardBit .e1 (.mid (o.eval fn)) head := by
    cases head <;> simp [Clause.eval, guardBit, lit_eval_neg]
  have side : (if head then s.neg else s).eval fn = queryBank head (s.eval fn) := by
    cases head <;> simp [queryBank, lit_eval_neg]
  dsimp only
  rw [Bool.eq_iff_iff, direct_iff, direct_iff, guard]
  by_cases active : guardBit .e1 (.mid (o.eval fn)) head = false
  · have valid := active_valid .e1 (.mid (o.eval fn)) head (s.eval fn) i active
    rw [bank, side, ← value_eq_inArc _ _ .e1 true _ valid]
    simp only [query, ite_true, Bit.eval, lit_eval_neg, bank, value, endpoint]
  · simp [active]

/-- The signed equation with no terms and second bit false requires a
false first bit when the guard is active. The six bank clauses define z
for both values of the guard. -/
theorem guarded_definition (fn : Assign) (a b o z : Lit) (g : Clause)
    (i j : Fin n) (ne : i ≠ j) (order : o.eval fn = decide (i.val < j.val)) :
    let call := query .e1 false i j (some a) (some b) o z
    let inside := inArc ⟨some (a.eval fn), i⟩ x₂ .e1 ⟨some (b.eval fn), j⟩
    (call.2 ++ direct g [] call.1 (.const false)).eval fn = true ↔
      z.eval fn = inside ∧ (g.eval fn = false → inside = false) := by
  change (bankCNF .e1 a b o z ++ direct g [] (.lit z) (.const false)).eval fn = true ↔ _
  rw [append_iff, bankCNF_iff_inArc fn .e1 a b o z ⟨some (a.eval fn), i⟩ x₂ i j rfl ne order,
    direct_iff]
  apply and_congr_right
  intro eq
  simp only [Bit.eval, ← eq]
  cases z.eval fn <;> simp

/-- A true guard cannot excuse a wrong output, even when the two bank
literals share a variable with opposite polarities. -/
theorem inactive_still_checks (fn : Assign) (a o z : Lit) (g : Clause)
    (off : g.eval fn = true) (wrong : z.eval fn = a.eval fn) :
    (direct g [] (.lit z) (.const false)).eval fn = true ∧
    (bankCNF .e1 a a.neg o z ++ direct g [] (.lit z) (.const false)).eval fn = false := by
  constructor
  · rw [direct_iff]
    simp [off]
  · apply Bool.eq_false_iff.mpr
    rw [Ne, append_iff, bankCNF_iff, lit_eval_neg, wrong]
    cases a.eval fn <;> simp [bankValue]

/-- On Θ(2,6,10), edges 3 and 4 meet at vertex 4. Both cross edge 0,
so the six clauses apply to them in either orientation of edge 0. -/
theorem adjacent_residuals (P : Pattern) (fn : Assign) (keep : Agrees 1939 (primaryAssign P) fn)
    (forward : Bool) (x₂ : Port 18) (a b z : Lit) :
    theta2610SimpleGraph.edgesAdj (3 : Edge) (4 : Edge) = true ∧
    theta2610SimpleGraph.mustCross (3 : Edge) (4 : Edge) = false ∧
    ((bankCNF .e1 a b (ordAlong 0 forward 3 4) z).eval fn = true ↔
      z.eval fn = inArc ⟨some (a.eval fn), rankAlong P 0 forward 3 (by decide)⟩ x₂ .e1
        ⟨some (b.eval fn), rankAlong P 0 forward 4 (by decide)⟩) := by
  refine ⟨by decide, by decide, ?_⟩
  exact bankClauses_iff (e := 0) (f := 3) (g := 4) keep .e1 forward (by decide) (by decide)
    (by decide) _ x₂ a b z rfl

#print axioms seam
#print axioms across_corner
#print axioms within_stretch
#print axioms negative_output
#print axioms opposite_port
#print axioms active_iff_distinct
#print axioms coincident_counterexample
#print axioms mid_consumer
#print axioms guarded_definition
#print axioms inactive_still_checks
#print axioms adjacent_residuals

end Db666.CheckD2FirstGeometry

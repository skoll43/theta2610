import SphereCells

/-!
# Crossing parity after splitting legs at edge zero

For independent edges a crossing lies on exactly one leg of each edge.
A single leg contains it automatically. On a split edge the two order
comparisons are complementary.
-/

namespace Db666.D2Geometry.PoleParity

open KCompare Theta2610Encoder KSignedSum

private theorem group_congr (i : Edge) {f g : Label → Bool}
    (eq : ∀ v, f (i,v) = g (i,v)) : parity (group i) f = parity (group i) g := by
  unfold group
  split <;> simp [parity, eq]

private theorem masked (p : Pattern) (i j : Edge) (hj : j ≠ 0)
    (cross : theta2610SimpleGraph.mustCross i j = true) (b : Bool) :
    parity (group i) (fun x => b && (meetsLeg 0 j x).eval (primaryAssign p)) = b := by
  unfold group
  rw [theta2610SimpleGraph.mustCross_symm (0 : Edge) i]
  by_cases cut : theta2610SimpleGraph.mustCross i (0 : Edge) = true
  · have ne : head i ≠ tail i := (theta2610SimpleGraph.no_loops i).symm
    simp [cut, parity, meetsLeg, atTail, ne, Bit.eval,
      orderLiteral_eval p i j 0 cross cut hj, orderLiteral_eval p i 0 j cut cross hj.symm,
      p.crossOrder_swap i (0 : Edge) j cut cross hj.symm]
    cases b <;> cases p.crossOrder i j (0 : Edge) <;> rfl
  · simp [cut, parity, meetsLeg, Bit.eval]

theorem hits (p : Pattern) (i j : Edge) (hi : i ≠ 0) (hj : j ≠ 0) :
    (parity (group i) fun x => parity (group j) (hit p x)) =
      theta2610SimpleGraph.mustCross i j := by
  by_cases cross : theta2610SimpleGraph.mustCross i j = true
  · have rev := (theta2610SimpleGraph.mustCross_symm j i).trans cross
    rw [cross]
    refine Eq.trans (group_congr i ?_) (masked p i j hj cross true)
    intro v
    refine Eq.trans (group_congr j ?_) (masked p j i hi rev _)
    intro w
    simp [hit, cross]
  · unfold group
    split <;> split <;> simp [parity, hit, Bool.eq_false_iff.mpr cross]

end Db666.D2Geometry.PoleParity

import SphereBridge
import D2FiniteCounterexample

/-!
Finite checks for the parity argument at the two poles and the reversal
of rotations. None of the checks requires a drawing of Θ(2,6,10).
-/

namespace Db666.CheckSphere

open D2Geometry D2Geometry.PoleParity Theta2610Encoder

private def pairs (xs ys : List Edge) (f : Edge → Edge → Bool) : List (Edge × Edge) :=
  xs.flatMap fun i => (ys.filter (f i)).map fun j => (i,j)

/-- Among the two long paths the endpoint pairs are the only exceptions.
The shared edge 1 adds five crossings on one side and nine on the other. -/
theorem crossing_count :
    pairs longSix.tail longTen.tail (fun i j => !required i j) = [(2,8),(7,17)] ∧
    (pairs longSix.tail longTen.tail required).length = 6 * 10 - 1 - 1 ∧
    (longSix.tail.filter fun i => required i 1).length = 5 ∧
    (longTen.tail.filter (required 1)).length = 9 ∧
    count required = 58 + 5 + 9 ∧ count required = 72 := by decide

theorem bank_count :
    pairs longSix longTen banks =
      [(1,8),(1,9),(1,10),(1,11),(1,12),(1,13),(1,14),(1,15),(1,16),(1,17),
       (3,1),(4,1),(5,1),(6,1),(7,1)] ∧ count banks = 15 := by decide

private def rowBits (f : Edge → Edge → Bool) :=
  longSix.map fun i => parity longTen (fun j => f i j ^^ required i j)

/-- Dropping the corner comparison at (1,8) destroys the sole odd row. -/
theorem odd_row :
    rowBits banks = [true,false,false,false,false,false,false] ∧
    rowBits (fun i j => banks i j && !(i == 1 && j == 8)) = List.replicate 7 false := by decide

/-- Both enumerations use each leg once. Their only shared label is (1,1). -/
theorem shared_label :
    let a := six.flatMap spread
    let b := ten.flatMap spread
    a.length = 12 ∧ b.length = 20 ∧ a.Nodup ∧ b.Nodup ∧
      (a.filter fun x => b.contains x) = [anchor] ∧
      (longSix.flatMap group).Perm a ∧ (longTen.flatMap group).Perm b := by
  exact ⟨by decide, by decide, by decide, by decide, by decide, group_six, group_ten⟩

-- At the common pole the crossing bits vanish. Check the remaining
-- rectangle parity and the open cyclic interval by independent formulas.
private def readPole (xs : List Edge) : Bool × Bool :=
  let a := xs.idxOf anchor.1
  let b := xs.idxOf left.1
  let c := xs.idxOf right.1
  (decide (a < c) ^^ (decide (b < a) ^^ decide (b < c)), cwStrictBetween 72 a c b)

theorem pole_orders :
    readPole [1,17,7] = (true,true) ∧ readPole [1,7,17] = (false,false) ∧
    readPole (D2ThetaRotation.rotation false 1) = (true,true) ∧
    readPole (D2ThetaRotation.rotation true 1) = (false,false) ∧
    readPole [17,7,1] = (true,true) := by decide

/-- Inverting both pole cycles inverts the whole permutation. Inverting
just the first fails at the reference dart 3 of the second pole. -/
theorem both_poles :
    (∀ m : Bool, ∀ d : Fin 36,
      (thetaPoleRotation (!m) m)[(thetaPoleRotation m (!m))[d.val]!]! = d.val) ∧
    (thetaPoleRotation true true)[(thetaPoleRotation false true)[3]!]! ≠ 3 := by decide

set_option maxRecDepth 8192 in
theorem pentagram :
    let f : Fin 30 → Fin 30 := c5PentagramThrackle.sigma
    let g : Fin 30 → Fin 30 := (reversed c5PentagramThrackle).sigma
    f 1 = 15 ∧ g 1 = 16 ∧ (∀ d, g (f d) = d) ∧
      mapVEF (finToArr f) = (10,15,7) ∧ mapVEF (finToArr g) = (10,15,7) := by
  exact ⟨rfl, rfl, c5PentagramThrackle.sigma_left_inv, by decide, by decide⟩

/-- Euler characteristic two on the finite witness does not supply the
continuous hypotheses of the sphere bridge. -/
theorem finite_obstruction (τ : TopologicalSpace c5S2Model.Point) :
    letI := τ
    IsEmpty (c5S2Model.Point ≃ₜ D2Plane.Sphere) ∧
      IsEmpty (ContinuousCrossingOrder.ParameterizedEdges c5PentagramThrackle) :=
  ⟨c5_no_sphere_chart τ, c5_no_parameterized_edges τ⟩

#print axioms crossing_count
#print axioms bank_count
#print axioms odd_row
#print axioms shared_label
#print axioms pole_orders
#print axioms both_poles
#print axioms pentagram
#print axioms finite_obstruction

end Db666.CheckSphere

import KReading
import KMeets

/-! Regression checks for the oriented cuts in Θ(2,6,10). -/

namespace Db666.CheckKGeometry

open D2Geometry D2Incidence ContinuousCrossingOrder Theta2610Encoder KCompare

/-- Both cuts start the scan at the edge of the length-two path. -/
theorem reflected_corners :
    (corner false 0 0, corner true 0 0, corner false 1 1, corner true 1 1) =
      ([8, 2], [2, 8], [7, 17], [17, 7]) := by decide

/-- The tail and head comparisons are constants even when the label order
requires a reversed cache lookup. -/
theorem corner_comparisons :
    ∀ m : Bool, prec m 0 (8,8) (2,3) 1939 = (.inl (!m), []) ∧
      prec m 1 (7,7) (17,16) 1939 = (.inl (!m), []) := by decide

/-- The first and last crossing ranks straddle opposite corners. -/
theorem bank_extremes :
    let left := fun i => (KPortOrder.Port.bank i true : Port).slot.val
    let right := fun i => (KPortOrder.Port.bank i false : Port).slot.val
    cwStrictBetween 72 (left 17) (cornerPort false 1 7).slot.val (right 17) = true ∧
    cwStrictBetween 72 (right 0) (cornerPort false 0 8).slot.val (left 0) = true ∧
    left 0 < left 17 ∧ right 17 < right 0 := by decide

/-- The two legs of edge 4 use complementary signs and allocate no gate. -/
theorem opposite_legs :
    prec false 0 (4,4) (4,5) 1939 = (.inr ⟨2,false⟩, []) ∧
    prec false 0 (4,5) (4,4) 1939 = (.inr ⟨2,true⟩, []) := by decide

set_option maxRecDepth 4096 in
/-- Distinct crossing edges use one six-clause gate in either query order. -/
theorem distinct_crossings :
    let fwd := prec false 0 (4,4) (10,10) 1939
    let rev := prec false 0 (10,10) (4,4) 1939
    fwd.1 = .inr ⟨1939,true⟩ ∧ rev.1 = .inr ⟨1939,false⟩ ∧
    fwd.2.length = 6 ∧ rev.2 = fwd.2 := by decide

private def signalOf : KSignedSum.Bit → KPortOrder.Signal
  | .const b => .inl b
  | .lit l => .inr l

set_option maxRecDepth 4096 in
/-- Order variable 517 distinguishes the legs of edge 4 at its crossing
with edge 10. The only leg of the cut-adjacent edge 2 always qualifies. -/
theorem leg_membership :
    signalOf (meetsLeg 0 10 (4,4)) = .inr ⟨517,false⟩ ∧
    signalOf (meetsLeg 0 10 (4,5)) = .inr ⟨517,true⟩ ∧
    signalOf (meetsLeg 0 10 (2,3)) = .inl true := by decide

/-- Cutting edge 4 leaves both full pole triples available to K1. -/
theorem pole_order {S : S2JordanSchoenfliesModel} [TopologicalSpace S.Point]
    {T : TopologicalS2Thrackle S theta2610SimpleGraph} {P : ParameterizedEdges T}
    {D : PlanarDrawing P} {r : ℝ} (B : D.KAdapted (4 : Edge) r)
    (ex : ExactArcs T) (poles : D.Poles) (C : CrossBlocks D)
    (v : Fin 17) (pole : v = 0 ∨ v = 1) :
    let n := (legs (extractTheta2610PoleBits T).1 v).length
    let s := slot (extractTheta2610PoleBits T).1 4
      (P.toCrossingPattern C.frames.sign C.frames.antisymm) v
    n = 3 ∧ ∀ i j k : Fin n, i < j → j < k →
      cwStrictBetween 72 (s i).val (s j).val (s k).val = true := by
  intro n s
  have off : KStar.offCut theta2610SimpleGraph (4 : Edge) v = true := by
    rcases pole with rfl | rfl <;> decide
  exact ⟨by simp [n, legs, D2ThetaRotation.rotation_length, pole],
    B.rotation_slots ex poles C v off⟩

#print axioms reflected_corners
#print axioms corner_comparisons
#print axioms bank_extremes
#print axioms opposite_legs
#print axioms distinct_crossings
#print axioms leg_membership
#print axioms pole_order

end Db666.CheckKGeometry

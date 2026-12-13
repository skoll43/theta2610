import LBase
import LDTwo

/-! Exclude whole cubes directly using consequences of the K and D2 blocks.
No clause IDs and no file input occur in this part of the reduction. -/

namespace Db666.ThetaT.LBatch

def blocked (p : Item) : Bool := starBlocked p.2 || dTwoBlocked p.2

def liveTree : List Item := theta2610IndexedLeaves293.filter fun p => !blocked p

theorem not_blocked {a : Assign} (sat : ThetaSym.fullPrefix.eval a = true)
    (p : Item) (hc : cubeSat a p.2 = true) : blocked p = false := by
  rw [blocked, star_not_blocked sat hc, dTwo_not_blocked sat hc]
  rfl

theorem direct_cover {a : Assign} (sat : ThetaSym.fullPrefix.eval a = true) :
    ∃ p ∈ liveTree, cubeSat a p.2 = true :=
  semantic_cover (P := blocked) sat not_blocked

set_option maxRecDepth 16384 in
set_option maxHeartbeats 6000000 in
theorem direct_count :
    (theta2610IndexedLeaves293.filter blocked).length = 81 ∧ liveTree.length = 212 ∧
    (theta2610IndexedLeaves293.all fun p =>
      !(starBlocked p.2 && dTwoBlocked p.2)) = true := by decide +kernel

end Db666.ThetaT.LBatch

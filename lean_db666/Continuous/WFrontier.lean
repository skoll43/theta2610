import WSeed
import QFrontier

/-! The leaf is identified by the original index and its full ordered cube. -/

namespace Db666.ThetaT.LBatch.W

def remaining : List Item := Q.remaining.filter (fun p => p != item)

set_option maxRecDepth 65536
set_option maxHeartbeats 40000000

theorem partition :
    item.1 = 23 ∧ item ∈ Q.remaining ∧ item.2.length = 7 ∧
    remaining.length = 171 ∧ (remaining.map Prod.fst).Nodup ∧
    23 ∉ remaining.map Prod.fst ∧
    remaining = Q.remaining.filter (fun p => p.1 != 23) := by
  decide +kernel

theorem both_removed :
    remaining = pending.filter (fun p => p.1 != 277 && p.1 != 23) := by
  decide +kernel

theorem excluded_count : theta2610IndexedLeaves293.length - remaining.length = 122 := by
  decide +kernel

theorem primary : (item.2.all fun l => decide (l.var < 1939)) = true := by decide +kernel

theorem keep_cube {a b : Assign} (same : KSignedSum.Agrees 1939 a b)
    (h : cubeSat a item.2 = true) : cubeSat b item.2 = true := by
  apply List.all_eq_true.mpr
  intro l hl
  have lo := of_decide_eq_true (List.all_eq_true.mp primary l hl)
  simpa only [Lit.eval,same _ lo] using List.all_eq_true.mp h l hl

theorem narrow {a : Assign} (prev : ∃ p ∈ Q.remaining, cubeSat a p.2 = true)
    (bad : ¬ cubeSat a item.2 = true) : ∃ p ∈ remaining, cubeSat a p.2 = true := by
  obtain ⟨p,mem,h⟩ := prev
  have ne : p ≠ item := fun eq => bad (eq ▸ h)
  exact ⟨p, List.mem_filter.mpr ⟨mem,bne_iff_ne.mpr ne⟩, h⟩

def accepted (ws : List TCutWitness) (files : Files) : Bool :=
  verifyAllTCuts graphs ws &&
    remaining.all (fun p => leafOK (generated ws) p.2 (files p.1))

end Db666.ThetaT.LBatch.W

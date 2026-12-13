import LProjection
import LDPos
import LOPos
import LClaw
import LIndexed
import LRefs

/-!
# One-based positions and the independent three-spoke assignment

The first 324141 clauses of the full formula use the original indexing.
For the last 39232 rows only symmetry clauses are requested. The separate
historical indexing theorem identifies the remaining position check for
the old array-based interface.
-/

namespace Db666.ThetaT.LBatch

open Theta2610Encoder KCompare KSignedSum D2Geometry

set_option maxHeartbeats 60000000
set_option maxRecDepth 65536

theorem order_match : orderSource = oRows := beq_iff_eq.mp (by decide +kernel)
theorem pair_match : pairSource = dRows := beq_iff_eq.mp (by decide +kernel)
theorem spoke_match : spokeSource = clawRows := beq_iff_eq.mp (by decide +kernel)

/-- Keep the generator symbolic until its two endpoints are known. -/
private def Chain (k : FamilyOutput) (d : Nat → PairFamily.Output) : Prop :=
  Span (orderCNF ++ k.cnf ++ (d k.next).cnf) 0 324141
    (orderSource ++ cutSource ++ pairSource) ∧ (d k.next).next = 63593

private theorem chain (k : FamilyOutput) (d : Nat → PairFamily.Output)
    (hk : Span k.cnf 15288 249455 cutSource ∧ k.next = 49771)
    (hd : Span (d 49771).cnf 249455 324141 dRows ∧ (d 49771).next = 63593) :
    Chain k d := by
  unfold Chain
  rw [hk.2,order_match,pair_match]
  exact ⟨(oPos.append hk.1).append hd.1,hd.2⟩

-- Specialize this identity only after reducing the projection on abstract cuts.
private theorem next_eq (m : Bool) (cuts : List PairFamily.ThetaCut) :
    prefixNext m cuts = (PairFamily.run m cuts (family m).next).next := rfl

theorem initial_blocks
    (k : Span (family false).cnf 15288 249455 cutSource ∧ (family false).next = 49771) :
    Span archivedPrefix 0 324141 (orderSource ++ cutSource ++ pairSource) ∧
      prefixNext false (PairFamily.archivedCuts false) = 63593 := by
  have out := chain (family false) (PairFamily.run false (PairFamily.archivedCuts false)) k dPos
  exact ⟨out.1, (next_eq false (PairFamily.archivedCuts false)).trans out.2⟩

/-- If literal clause IDs in the original full array are desired, only the
K₁,₃ block and the end of its variable allocation still need comparison. -/
theorem historical_index
    (preRows : Span archivedPrefix 0 324141 (orderSource ++ cutSource ++ pairSource))
    (pos : Span K13.added 324141 445549 spokeSource)
    (cursor : K13.afterK13 = 83783) : inputsOK = true := by
  have r3 : Span R3.added 445549 484753 [] :=
    ⟨congrArg (· + 445549) R3.added_counts.2,fun _ h => (List.not_mem_nil h).elim⟩
  have sym : Span ThetaSym.added 484753 484781 symSource := by
    rw [ThetaSym.added, R3.added_counts.1, cursor]
    exact sym_pos
  apply inputsOK_of_span (((preRows.append pos).append r3).append sym)
  intro c hc
  have sub := (List.isSublist_iff_sublist.mp (List.all_eq_true.mp references c hc)).subset
  rw [← tri_eq]
  simpa only [sourceRows,List.append_nil,List.append_assoc] using sub

end Db666.ThetaT.LBatch

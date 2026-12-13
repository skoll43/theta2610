import LRefs

/-! Size and strict ordering of the source index, counting repeated uses separately. -/

namespace Db666.ThetaT.LBatch

set_option maxHeartbeats 60000000
set_option maxRecDepth 65536

private def ordered (i : Nat) : ClauseDB → Bool
  | [] => true
  | r :: rs => decide (i < r.1) && ordered r.1 rs

private theorem ordered_lt {rs : ClauseDB} {i : Nat} (ok : ordered i rs = true) :
    (∀ r ∈ rs, i < r.1) ∧ (rs.map Prod.fst).Pairwise (· < ·) := by
  induction rs generalizing i with
  | nil => simp
  | cons r rs ih =>
    obtain ⟨lt,tail⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨low,pairs⟩ := ih tail
    have h : i < r.1 := of_decide_eq_true lt
    refine ⟨List.forall_mem_cons.mpr ⟨h,fun s hs => h.trans (low s hs)⟩,?_⟩
    rw [List.map_cons,List.pairwise_cons]
    exact ⟨List.forall_mem_map.mpr low,pairs⟩

theorem increasing : (sourceRows.map Prod.fst).Pairwise (· < ·) :=
  (ordered_lt (rs := sourceRows) (i := 0) (by decide +kernel)).2

theorem source_unique : (sourceRows.map Prod.fst).Nodup :=
  increasing.imp Nat.ne_of_lt

theorem source_sizes :
    orderSource.length = 565 ∧ cutSource.length = 7785 ∧ pairSource.length = 4951 ∧
    spokeSource.length = 1584 ∧ symSource.length = 16 ∧ triSource.length = 6 ∧
    sourceRows.length = 14907 := by
  decide +kernel

theorem reference_count : (certificates.map fun c => c.table.length).sum = 47952 := by
  decide +kernel

end Db666.ThetaT.LBatch

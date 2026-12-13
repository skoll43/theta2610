import LBatch
import LRows

/-!
# Transferring local refutations to a second extension of the primaries

The original assignment still satisfies the whole geometric model.
Only the auxiliary variables of the refutation may be reassigned. The
cube of a certified leaf is unchanged because all its literals are primary.
-/

namespace Db666.ThetaT.LBatch

open KSignedSum

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
theorem primary_units :
    (certificates.all fun c => c.item.2.all fun l => decide (l.var < 1939)) = true := by
  decide +kernel

theorem Certificate.small_of_rows {c : Certificate} {a : Assign}
    (rows : dbEval a c.table = true) (hc : cubeSat a c.item.2 = true) :
    dbEval a c.small = true := by
  apply List.all_eq_true.mpr
  intro p hp
  obtain ⟨⟨cl,i⟩,mem,rfl⟩ := List.mem_map.mp hp
  change cl.eval a = true
  have m : cl ∈ c.table.map Prod.snd ++ c.item.2.map (fun l => [l]) := by
    rw [(List.mem_zipIdx mem).2.2]
    exact List.getElem_mem _
  rcases List.mem_append.mp m with l | r
  · obtain ⟨row,h,rfl⟩ := List.mem_map.mp l
    exact List.all_eq_true.mp rows row h
  · obtain ⟨lit,h,rfl⟩ := List.mem_map.mp r
    simpa only [Clause.eval, List.any_cons, List.any_nil, Bool.or_false] using
      List.all_eq_true.mp hc lit h

theorem Certificate.excludes_rows {c : Certificate} {a b : Assign} {db : ClauseDB}
    (valid : c.valid = true) (refs : c.table.isSublist db = true)
    (prim : (c.item.2.all fun l => decide (l.var < 1939)) = true)
    (sat : dbEval b db = true) (same : Agrees 1939 a b) : ¬ cubeSat a c.item.2 = true := by
  intro hc
  have ht : dbEval b c.table = true := List.all_eq_true.mpr fun r hr =>
    List.all_eq_true.mp sat r ((List.isSublist_iff_sublist.mp refs).subset hr)
  refine LRup.check_sound _ _ valid b (small_of_rows ht ?_)
  apply List.all_eq_true.mpr
  intro l hl
  have lo := of_decide_eq_true (List.all_eq_true.mp prim l hl)
  simpa only [Lit.eval,same _ lo] using List.all_eq_true.mp hc l hl

theorem transfer {a b : Assign}
    (refs : certificates.all (fun c => c.table.isSublist sourceRows) = true)
    (base : ThetaSym.fullPrefix.eval a = true) (sat : dbEval b sourceRows = true)
    (same : Agrees 1939 a b) :
    ∃ p ∈ pending, cubeSat a p.2 = true := by
  obtain ⟨item,h,hc⟩ := direct_cover base
  have uncovered : covered certificates item = false := by
    apply Bool.eq_false_iff.mpr
    intro bad
    obtain ⟨cert,mem,eq⟩ := List.any_eq_true.mp bad
    have sameItem : cert.item = item := beq_iff_eq.mp eq
    subst item
    exact Certificate.excludes_rows (c := cert) (List.all_eq_true.mp checked _ mem)
      (List.all_eq_true.mp refs _ mem) (List.all_eq_true.mp primary_units _ mem) sat same hc
  exact ⟨item,List.mem_filter.mpr ⟨h,by simp [uncovered]⟩,hc⟩

end Db666.ThetaT.LBatch

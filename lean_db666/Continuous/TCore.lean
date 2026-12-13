import TCoreData

/-!
# A kernel check for the 83 one-step refutations

The table stores original clause IDs. The sparse checker uses local IDs
starting at one, then the units in the order of the actual tree leaf.
Every missing or rejected trace keeps the leaf in the list of obligations.
-/

namespace Db666.ThetaT.Core

def present (db : FastClauseDB) : Bool :=
  table.all fun entry => db[entry.1]? == some (some entry.2)

def small (c : List Lit) : ClauseDB :=
  (((table.map Prod.snd) ++ c.map (fun l => [l])).zipIdx 1).map Prod.swap

def proved (item : Nat × List Lit) : Bool :=
  match traces.find? (fun p => p.1 == item.1) with
  | none => false
  | some p => runLratConflict (small item.2) [] p.2

def left : List (Nat × List Lit) :=
  theta2610IndexedLeaves293.filter fun item => !proved item

theorem small_sat {db : FastClauseDB} {a : Assign} {c : List Lit}
    (ok : present db = true) (sat : fastDbEval a db) (hc : cubeSat a c = true) :
    dbEval a (small c) = true := by
  apply List.all_eq_true.mpr
  intro p hp
  obtain ⟨⟨cl,i⟩,mem,rfl⟩ := List.mem_map.mp hp
  change cl.eval a = true
  have m : cl ∈ table.map Prod.snd ++ c.map (fun l => [l]) := by
    rw [(List.mem_zipIdx mem).2.2]
    exact List.getElem_mem _
  rcases List.mem_append.mp m with l | r
  · obtain ⟨entry,h,rfl⟩ := List.mem_map.mp l
    exact sat _ _ (beq_iff_eq.mp (List.all_eq_true.mp ok entry h))
  · obtain ⟨lit,h,rfl⟩ := List.mem_map.mp r
    have ht := List.all_eq_true.mp hc lit h
    simpa only [Clause.eval, List.any_cons, List.any_nil, Bool.or_false] using ht

theorem proved_sound {item : Nat × List Lit} (h : proved item = true)
    (a : Assign) (sat : dbEval a (small item.2) = true) : False := by
  unfold proved at h
  split at h
  · contradiction
  · exact runLratConflict_sound _ [] _ h a sat (by simp)

theorem suffices_left {db : FastClauseDB} (ok : present db = true)
    (rest : ∀ item ∈ left, ∀ a, ¬ fastDbEval a (appendCubeUnitsFast db item.2)) :
    ∀ a, ¬ fastDbEval a db := by
  intro a sat
  obtain ⟨c,mem,hc⟩ := theta2610_293_cubes_tautology_cover a
  rw [← theta2610_indexed_leaves_map_snd] at mem
  obtain ⟨item,hi,rfl⟩ := List.mem_map.mp mem
  cases hp : proved item with
  | true => exact proved_sound hp a (small_sat ok sat hc)
  | false =>
    exact rest item (List.mem_filter.mpr ⟨hi,by simp [hp]⟩) a
      (fastDbEval_appendCubeUnitsFast _ _ sat hc)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
theorem checked_count : table.length = 75 ∧ traces.length = 83 ∧
    (theta2610IndexedLeaves293.filter proved).length = 83 ∧
    traces.all (fun p => (theta2610IndexedLeaves293.filter proved).any (·.1 == p.1)) = true ∧
    left.length = 210 := by decide +kernel

end Db666.ThetaT.Core

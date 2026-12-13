import LInput
import LStar

/-!
# Combining semantic exclusions and local refutations

The cover is always the one proved in Lean. A certificate removes a case
only when both its original tree index and its full ordered cube match.
-/

namespace Db666.ThetaT.LBatch

abbrev Batch := List Certificate

def covered (certs : Batch) (item : Item) : Bool :=
  certs.any fun cert => cert.item == item

def present (certs : Batch) (db : FastClauseDB) : Bool :=
  certs.all (Certificate.present db)

def remaining (keep : List Item) (certs : Batch) : List Item :=
  keep.filter fun p => !(covered certs p)

theorem unrefuted {db : FastClauseDB} {a : Assign} {item : Item} {certs : Batch}
    (checked : certs.all Certificate.valid = true)
    (found : present certs db = true) (sat : fastDbEval a db)
    (hc : cubeSat a item.2 = true) : covered certs item = false := by
  apply Bool.eq_false_iff.mpr
  intro bad
  obtain ⟨cert,h,eq⟩ := List.any_eq_true.mp bad
  have same : cert.item = item := beq_iff_eq.mp eq
  subst item
  exact Certificate.excludes (cert := cert) (List.all_eq_true.mp checked cert h)
    (List.all_eq_true.mp found cert h) sat hc

theorem full_of_generated {a : Assign} {ws : List TCutWitness}
    (sat : fastDbEval a (generated ws)) : ThetaSym.fullPrefix.eval a = true := by
  apply List.all_eq_true.mpr
  intro c hc
  have mem : some c ∈ (generated ws).toList := by
    simp only [generated, List.toList_toArray, List.mem_cons]
    exact Or.inr (List.mem_map_of_mem (List.mem_append_left _ hc))
  obtain ⟨i,h⟩ := List.mem_iff_getElem?.mp mem
  exact sat i c (by simpa using h)

theorem semantic_cover {a : Assign} {P : Item → Bool}
    (sat : ThetaSym.fullPrefix.eval a = true)
    (exclude : ∀ {b : Assign}, ThetaSym.fullPrefix.eval b = true →
      ∀ p : Item, cubeSat b p.2 = true → P p = false) :
    ∃ item ∈ theta2610IndexedLeaves293.filter (fun p => !P p), cubeSat a item.2 = true := by
  obtain ⟨c,mem,hc⟩ := theta2610_293_cubes_tautology_cover a
  rw [← theta2610_indexed_leaves_map_snd] at mem
  obtain ⟨item,h,rfl⟩ := List.mem_map.mp mem
  exact ⟨item,List.mem_filter.mpr ⟨h,by simp [exclude sat item hc]⟩,hc⟩

theorem live {a : Assign} {ws : List TCutWitness} {certs : Batch} {keep : List Item}
    (cover : ∀ {b : Assign}, ThetaSym.fullPrefix.eval b = true →
      ∃ item ∈ keep, cubeSat b item.2 = true)
    (ok : certs.all Certificate.valid = true)
    (found : present certs (generated ws) = true) (sat : fastDbEval a (generated ws)) :
    ∃ item ∈ remaining keep certs, fastDbEval a (appendCubeUnitsFast (generated ws) item.2) := by
  obtain ⟨item,h,hc⟩ := cover (full_of_generated sat)
  have left := unrefuted (item := item) ok found sat hc
  exact ⟨item,List.mem_filter.mpr ⟨h,by simp [left]⟩,fastDbEval_appendCubeUnitsFast _ _ sat hc⟩

end Db666.ThetaT.LBatch

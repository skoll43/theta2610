import LRup

/-! Local RUP certificates for indexed leaves of the original decision tree. -/

namespace Db666.ThetaT.LBatch

abbrev Item := Nat × List Lit

structure Certificate where
  item : Item
  table : ClauseDB
  steps : List LratStep

/-- Local IDs start at one. Cube units follow the selected clauses, in tree order. -/
def Certificate.small (cert : Certificate) : ClauseDB :=
  (((cert.table.map Prod.snd) ++ cert.item.2.map (fun l => [l])).zipIdx 1).map Prod.swap

def Certificate.valid (cert : Certificate) : Bool :=
  LRup.check cert.small cert.steps

def Certificate.present (db : FastClauseDB) (cert : Certificate) : Bool :=
  cert.table.all fun row => db[row.1]? == some (some row.2)

theorem Certificate.small_sat {db : FastClauseDB} {a : Assign} {cert : Certificate}
    (ok : cert.present db = true) (sat : fastDbEval a db) (hc : cubeSat a cert.item.2 = true) :
    dbEval a cert.small = true := by
  apply List.all_eq_true.mpr
  intro p hp
  obtain ⟨⟨cl,i⟩,mem,rfl⟩ := List.mem_map.mp hp
  change cl.eval a = true
  have m : cl ∈ cert.table.map Prod.snd ++ cert.item.2.map (fun l => [l]) := by
    rw [(List.mem_zipIdx mem).2.2]
    exact List.getElem_mem _
  rcases List.mem_append.mp m with l | r
  · obtain ⟨entry,h,rfl⟩ := List.mem_map.mp l
    exact sat _ _ (beq_iff_eq.mp (List.all_eq_true.mp ok entry h))
  · obtain ⟨lit,h,rfl⟩ := List.mem_map.mp r
    have ht := List.all_eq_true.mp hc lit h
    simpa only [Clause.eval, List.any_cons, List.any_nil, Bool.or_false] using ht

theorem Certificate.excludes {cert : Certificate} {db : FastClauseDB} {a : Assign}
    (ok : cert.valid = true) (found : cert.present db = true) (sat : fastDbEval a db) :
    ¬ cubeSat a cert.item.2 = true :=
  fun hc => LRup.check_sound _ _ ok a (small_sat found sat hc)

end Db666.ThetaT.LBatch

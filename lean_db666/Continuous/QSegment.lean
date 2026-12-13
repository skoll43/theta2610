import LPack

/-!
# Proof segments with explicit dependencies

The full clause history is used only for sublist checks. Each segment
indexes just its requested rows. The requests must be exact pairs of ID
and clause, including signs. All rows checked in one segment are
available in the next one, including intermediate derived clauses.
-/

namespace Db666.ThetaT.LBatch.Q

structure Segment where
  needs : ClauseDB
  steps : List LratStep

def Segment.next (s : Segment) (prev : ClauseDB) : ClauseDB :=
  LRup.outputs s.steps ++ prev

def Segment.Checked (s : Segment) (prev : ClauseDB) : Prop :=
  s.needs.isSublist prev = true ∧ LRup.segment s.needs s.steps = true

theorem Segment.extend {s : Segment} {prev : ClauseDB} {a : Assign}
    (h : s.Checked prev) (sat : dbEval a prev = true) : dbEval a (s.next prev) = true := by
  have used : dbEval a s.needs = true := List.all_eq_true.mpr fun r hr =>
    List.all_eq_true.mp sat r ((List.isSublist_iff_sublist.mp h.1).subset hr)
  rw [next,dbEval,List.all_append]
  exact Bool.and_eq_true_iff.mpr ⟨LRup.segment_sound h.2 used,sat⟩

theorem Segment.close {s : Segment} {prev : ClauseDB} {a : Assign}
    (h : s.Checked prev) (sat : dbEval a prev = true)
    (empty : (LRup.outputs s.steps).any (fun r => r.2.isEmpty) = true) : False := by
  obtain ⟨r,mem,eq⟩ := List.any_eq_true.mp empty
  have bad : r.2.eval a = true :=
    List.all_eq_true.mp (Segment.extend h sat) r (List.mem_append_left _ mem)
  rw [List.isEmpty_iff.mp eq] at bad
  contradiction

theorem satNumbered {a : Assign} {seed : ClauseDB} {cube : Clause} {rows : ClauseDB}
    (rowSat : dbEval a rows = true) (cubeSat' : cubeSat a cube = true)
    (order : seed.map Prod.snd = rows.map Prod.snd ++ cube.map (fun l => [l])) :
    dbEval a seed = true := by
  have test : ∀ db : ClauseDB, dbEval a db = (db.map Prod.snd).all (Clause.eval a) := by
    intro db
    rw [List.all_map]
    rfl
  rw [test, order, List.all_append, ← test, rowSat, Bool.true_and]
  apply List.all_eq_true.mpr
  intro cl h
  obtain ⟨l,hl,rfl⟩ := List.mem_map.mp h
  simpa only [Clause.eval, List.any_cons, List.any_nil, Bool.or_false] using
    List.all_eq_true.mp cubeSat' l hl

end Db666.ThetaT.LBatch.Q

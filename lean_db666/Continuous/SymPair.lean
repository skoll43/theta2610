import SymCertificates

/-!
# Direct contradiction for two indexed leaves

Clause 288131 forces 56932. Clause 288125 then forces 19 or 87.
This contradiction uses neither the third unit nor any T cut.
-/

namespace Db666.ThetaSym

open D2Geometry SphereReduction

def pairPresent (db : FastClauseDB) : Bool :=
  db[288125]? == some (some [posLit 19, posLit 87, negLit 56932]) &&
  db[288131]? == some (some [posLit 56932])

def blocked (c : List Lit) : Bool :=
  c.contains (negLit 19) && c.contains (negLit 87)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem blocked_indices :
    (theta2610IndexedLeaves293.filter fun p => blocked p.2).map Prod.fst = [0,1] := by
  decide

theorem pair_of_sat {db : FastClauseDB} {a : Assign}
    (ok : pairPresent db = true) (sat : fastDbEval a db) :
    a 19 = true ∨ a 87 = true := by
  obtain ⟨x,y⟩ := Bool.and_eq_true_iff.mp ok
  have h := sat _ _ (beq_iff_eq.mp x)
  have u := sat _ _ (beq_iff_eq.mp y)
  simp [Clause.eval,Lit.eval,posLit] at u
  simpa [Clause.eval,Lit.eval,posLit,negLit,u] using h

theorem not_blocked {db : FastClauseDB} {a : Assign} {c : List Lit}
    (ok : pairPresent db = true) (sat : fastDbEval a db) (hc : cubeSat a c = true) :
    blocked c = false := by
  apply Bool.eq_false_iff.mpr
  intro b
  simp only [blocked, Bool.and_eq_true,List.contains_iff_mem] at b
  simp only [cubeSat,List.all_eq_true] at hc
  rcases pair_of_sat ok sat with h | h
  · simpa [Lit.eval,negLit,h] using hc _ b.1
  · simpa [Lit.eval,negLit,h] using hc _ b.2

def Remaining (db : FastClauseDB) : Prop :=
  ∀ item ∈ theta2610IndexedLeaves293, blocked item.2 = false →
    ∀ a, ¬ fastDbEval a (appendCubeUnitsFast db item.2)

theorem unsat_of_remaining {db : FastClauseDB} (ok : pairPresent db = true)
    (rest : Remaining db) : ∀ a, ¬ fastDbEval a db := by
  intro a sat
  obtain ⟨c,mem,hc⟩ := theta2610_293_cubes_tautology_cover a
  rw [← theta2610_indexed_leaves_map_snd] at mem
  obtain ⟨item,hi,rfl⟩ := List.mem_map.mp mem
  exact rest item hi (not_blocked ok sat hc) a (fastDbEval_appendCubeUnitsFast _ _ sat hc)

def primaryLayout (db : FastClauseDB) (cuts : CNF) : Bool :=
  database db cuts && cuts.all (fun c => c.all fun l => decide (l.var < 1939))

theorem primaryLayout_iff (db : FastClauseDB) (cuts : CNF) :
    primaryLayout db cuts = true ↔ database db cuts = true ∧ K13.Below 1939 cuts := by
  simp only [primaryLayout, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, K13.Below]

end Db666.ThetaSym

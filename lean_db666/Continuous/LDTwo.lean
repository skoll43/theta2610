import LStar

/-!
# Six D2 pairs exclude 55 leaves

The D2 loop visits each ordered pair of distinct edges once, with the
smaller edge first. Both directed meet lookups and both bank lookups are
therefore fresh at the start of a job. This lets us read its clauses at
symbolic variable indices without evaluating earlier jobs.
-/

namespace Db666.ThetaT
open D2Geometry KSignedSum

private def cut (k : Fin 21) : PairFamily.ThetaCut :=
  (PairFamily.archivedCuts false)[k.val]'(by rw [PairFamily.archivedCuts_length]; exact k.isLt)

open PairCut Theta2610Encoder

variable {c : PairFamily.ThetaCut} {n : Nat} {a : Assign}

private def clear (s : PairState) (j : Job c n) : Prop :=
  s.first (FirstCall.pair j.q j.n j.d j.m) = none ∧
  s.second (SecondCall.pair j.q j.n j.d j.m) = none ∧
  s.meets (j.q.f,j.d.f) = none ∧ s.meets (j.d.f,j.q.f) = none

private def act (s : PairState) (j : Job c n) :=
  s.step false j.q j.n j.d j.m j.same

private theorem preserved {s : PairState} {i j : Job c n}
    (ne : (i.q.f,i.d.f) ≠ (j.q.f,j.d.f)) (h : clear s j) : clear (act s i).state j := by
  have f : FirstCall.pair j.q j.n j.d j.m ≠ FirstCall.pair i.q i.n i.d i.m :=
    fun eq => ne (congrArg (fun k : FirstCall => (k.f,k.g)) eq.symm)
  have g : SecondCall.pair j.q j.n j.d j.m ≠ SecondCall.pair i.q i.n i.d i.m :=
    fun eq => ne (congrArg (fun k : SecondCall => (k.f,k.g)) eq.symm)
  have rev : (i.d.f,i.q.f) ≠ (j.q.f,j.d.f) := by
    intro eq
    obtain ⟨e,l⟩ := Prod.mk.inj eq
    exact (show i.d.f < i.q.f by rw [e,l]; exact j.lt).not_ge i.lt.le
  have ne' : (i.d.f,i.q.f) ≠ (j.d.f,j.q.f) := fun e => ne (congrArg Prod.swap e)
  have rev' : (i.q.f,i.d.f) ≠ (j.d.f,j.q.f) := fun e => rev (congrArg Prod.swap e)
  unfold clear at *
  unfold act PairState.step
  split
  · rename_i ind
    let p := MeetInput.ofChord i.q i.d i.same ind
    let q := MeetInput.ofChord i.d i.q i.same.symm ((theta2610SimpleGraph.mustCross_symm _ _).trans ind)
    simp only [PairQueries.independent,PairQueries.finish,PairQueries.addMeets,PairState.arcs,
      FirstCache.other _ _ _ _ f,SecondCache.other _ _ _ _ g]
    refine ⟨h.1,h.2.1,?_,?_⟩
    · exact (MeetCache.other _ q _ ne.symm).trans ((MeetCache.other _ p _ rev.symm).trans h.2.2.1)
    · exact (MeetCache.other _ q _ rev'.symm).trans ((MeetCache.other _ p _ ne'.symm).trans h.2.2.2)
  · simp only [PairQueries.finish,PairState.arcs,FirstCache.other _ _ _ _ f,SecondCache.other _ _ _ _ g]
    exact h

private theorem fresh {s : PairState} {j : Job c n} (h : clear s j) :
    (act s j).cnf = (act (PairState.initial s.next) j).cnf := by
  have ne : (j.q.f,j.d.f) ≠ (j.d.f,j.q.f) := fun e => j.lt.ne (Prod.mk.inj e).1
  unfold act PairState.step
  split <;> cases x : (FirstCall.pair j.q j.n j.d j.m).gated <;>
    cases y : (SecondCall.pair j.q j.n j.d j.m).gated <;>
    simp only [PairQueries.independent,PairQueries.finish,PairQueries.addMeets,PairState.arcs,
      FirstCache.step,SecondCache.step,MeetCache.step,PairState.initial,FirstCache.empty,
      SecondCache.empty,MeetCache.empty,x,y,Bool.false_eq_true,↓reduceIte,h.1,h.2.1,
      MeetInput.key,MeetInput.ofChord,ne,h.2.2.1,h.2.2.2]

private theorem select_aux {s : PairState} {js : List (Job c n)}
    (nd : (js.map (fun j => (j.q.f,j.d.f))).Nodup) (cl : ∀ j ∈ js, clear s j)
    (ok : (loop false s js).cnf.eval a = true) (j : Job c n) (hj : j ∈ js) :
    ∃ z, (act (PairState.initial z) j).cnf.eval a = true := by
  induction js generalizing s with
  | nil => contradiction
  | cons i js ih =>
    obtain ⟨left,right⟩ := (append_iff a (act s i).cnf (loop false (act s i).state js).cnf).mp ok
    rw [List.map_cons,List.nodup_cons] at nd
    rcases List.mem_cons.mp hj with eq|m
    · subst j
      exact ⟨s.next, (fresh (cl i List.mem_cons_self)) ▸ left⟩
    · refine ih nd.2 (s := (act s i).state) (fun j hj => ?_) right m
      exact preserved (fun eq => nd.1 (List.mem_map.mpr ⟨j,hj,eq.symm⟩)) (cl j (List.mem_cons_of_mem _ hj))

private theorem extract_cut {cs : List PairFamily.ThetaCut}
    (hc : c ∈ cs) (sat : (PairFamily.run false cs n).cnf.eval a = true) :
    ∃ first, (PairCut.run false c first).cnf.eval a = true := by
  induction cs generalizing n with
  | nil => contradiction
  | cons d cs ih =>
    obtain ⟨x,y⟩ := (append_iff a (PairCut.run false d n).cnf
      (PairFamily.run false cs (PairCut.run false d n).state.next).cnf).mp sat
    rcases List.mem_cons.mp hc with rfl|mem
    · exact ⟨n,x⟩
    · exact ih mem y

theorem pair_selected (sat : ThetaSym.fullPrefix.eval a = true)
    (q d : ChordInput) (same : q.c = d.c) (lt : q.f < d.f)
    (mem : q.c ∈ PairFamily.archivedCuts false) :
    ∃ (z n m : Nat), ((PairState.initial z).step false q n d m same).cnf.eval a = true := by
  have r := ((append_iff a R3.fullPrefix ThetaSym.added).mp sat).1
  have k := ((append_iff a K13.fullPrefix R3.added).mp r).1
  have u := ((append_iff a archivedPrefix K13.added).mp k).1
  have v := ((append_iff a (orderCNF ++ (KCompare.family false).cnf)
      (PairFamily.run false (PairFamily.archivedCuts false) (KCompare.family false).next).cnf).mp u).2
  obtain ⟨start,yes⟩ := extract_cut mem v
  have ok := ((append_iff a (ChordInput.batchCNF (ChordInput.forCut q.c) start)
    (pairRun false q.c start).cnf).mp yes).2
  obtain ⟨j,m,hq,hd⟩ := pair_present start (q := q) rfl same.symm lt
  obtain ⟨z,hz⟩ := select_aux (s := PairState.initial (start + ChordInput.usage (ChordInput.forCut q.c)))
    (pairs_nodup q.c start) (fun _ _ => ⟨rfl,rfl,rfl,rfl⟩) ok j m
  exact ⟨z,j.n,j.m,by subst d; exact (by simpa only [act,hq] using hz)⟩

private theorem row_at {cs : CNF} (h : cs.eval a = true) (i : Nat)
    (xs : Clause) (eq : cs[i]? = some xs) : xs.eval a = true :=
  List.all_eq_true.mp h _ (List.mem_of_getElem? eq)

set_option maxRecDepth 13000
set_option maxHeartbeats 3000000

private theorem read_3 (sat : ThetaSym.fullPrefix.eval a = true) :
    Clause.eval a [negLit 4, negLit 19, negLit 5] = true ∧
    Clause.eval a [posLit 4, posLit 19, posLit 5] = true := by
  let q : ChordInput := ⟨cut 3,0,by change (0:Edge) ≠ 1 ∧ (0:Edge) ≠ 7; decide,
    by unfold D2Incidence.Incident; decide⟩
  let d : ChordInput := ⟨cut 3,6,by change (6:Edge) ≠ 1 ∧ (6:Edge) ≠ 7; decide,
    by unfold D2Incidence.Incident; decide⟩
  obtain ⟨z,n,m,h⟩ := pair_selected sat q d rfl (show (0 : Edge) < 6 by decide)
    (show cut 3 ∈ PairFamily.archivedCuts false from List.getElem_mem _)
  have p3 := row_at h 3 [negLit z, negLit 4, negLit 19] rfl
  have p5 := row_at h 5 [posLit z, negLit 19, negLit 5] rfl
  have p6 := row_at h 6 [posLit z, posLit 19, posLit 5] rfl
  have p7 := row_at h 7 [negLit z, posLit 4, posLit 19] rfl
  clear h sat
  simp only [Clause.eval, List.any_cons, List.any_nil, Bool.or_false, Lit.eval, posLit, negLit]
    at p3 p5 p6 p7 ⊢
  grind

private theorem read_4 (sat : ThetaSym.fullPrefix.eval a = true) :
    Clause.eval a [negLit 13, negLit 28, negLit 14] = true ∧
    Clause.eval a [posLit 13, posLit 28, posLit 14] = true := by
  let q : ChordInput := ⟨cut 4,0,by change (0:Edge) ≠ 1 ∧ (0:Edge) ≠ 17; decide,
    by unfold D2Incidence.Incident; decide⟩
  let d : ChordInput := ⟨cut 4,16,by change (16:Edge) ≠ 1 ∧ (16:Edge) ≠ 17; decide,
    by unfold D2Incidence.Incident; decide⟩
  obtain ⟨z,n,m,h⟩ := pair_selected sat q d rfl (show (0 : Edge) < 16 by decide)
    (show cut 4 ∈ PairFamily.archivedCuts false from List.getElem_mem _)
  have p3 := row_at h 3 [negLit z, negLit 13, negLit 28] rfl
  have p5 := row_at h 5 [posLit z, negLit 28, negLit 14] rfl
  have p6 := row_at h 6 [posLit z, posLit 28, posLit 14] rfl
  have p7 := row_at h 7 [negLit z, posLit 13, posLit 28] rfl
  clear h sat
  simp only [Clause.eval, List.any_cons, List.any_nil, Bool.or_false, Lit.eval, posLit, negLit]
    at p3 p5 p6 p7 ⊢
  grind

private theorem read_5 (sat : ThetaSym.fullPrefix.eval a = true) :
    Clause.eval a [negLit 86, negLit 96, negLit 87] = true ∧
    Clause.eval a [posLit 86, posLit 96, posLit 87] = true := by
  let q : ChordInput := ⟨cut 5,6,by change (6:Edge) ≠ 7 ∧ (6:Edge) ≠ 17; decide,
    by unfold D2Incidence.Incident; decide⟩
  let d : ChordInput := ⟨cut 5,16,by change (16:Edge) ≠ 7 ∧ (16:Edge) ≠ 17; decide,
    by unfold D2Incidence.Incident; decide⟩
  obtain ⟨z,n,m,h⟩ := pair_selected sat q d rfl (show (6 : Edge) < 16 by decide)
    (show cut 5 ∈ PairFamily.archivedCuts false from List.getElem_mem _)
  have p3 := row_at h 3 [negLit z, negLit 86, negLit 96] rfl
  have p5 := row_at h 5 [posLit z, negLit 96, negLit 87] rfl
  have p6 := row_at h 6 [posLit z, posLit 96, posLit 87] rfl
  have p7 := row_at h 7 [negLit z, posLit 86, posLit 96] rfl
  clear h sat
  simp only [Clause.eval, List.any_cons, List.any_nil, Bool.or_false, Lit.eval, posLit, negLit]
    at p3 p5 p6 p7 ⊢
  grind

private theorem read_6 (sat : ThetaSym.fullPrefix.eval a = true) :
    Clause.eval a [posLit 5, negLit 14] = true := by
  let q : ChordInput := ⟨cut 6,7,by change (7:Edge) ≠ 0 ∧ (7:Edge) ≠ 1; decide,
    by unfold D2Incidence.Incident; decide⟩
  let d : ChordInput := ⟨cut 6,17,by change (17:Edge) ≠ 0 ∧ (17:Edge) ≠ 1; decide,
    by unfold D2Incidence.Incident; decide⟩
  obtain ⟨z,n,m,h⟩ := pair_selected sat q d rfl (show (7 : Edge) < 17 by decide)
    (show cut 6 ∈ PairFamily.archivedCuts false from List.getElem_mem _)
  have p1 := row_at h 1 [posLit 5, negLit 14, posLit z] rfl
  have p6 := row_at h 6 [negLit z] rfl
  clear h sat
  simp only [Clause.eval, List.any_cons, List.any_nil, Bool.or_false, Lit.eval, posLit, negLit]
    at p1 p6 ⊢
  grind

private theorem read_11 (sat : ThetaSym.fullPrefix.eval a = true) :
    Clause.eval a [posLit 19, posLit 87] = true := by
  let q : ChordInput := ⟨cut 11,1,by change (1:Edge) ≠ 6 ∧ (1:Edge) ≠ 7; decide,
    by unfold D2Incidence.Incident; decide⟩
  let d : ChordInput := ⟨cut 11,17,by change (17:Edge) ≠ 6 ∧ (17:Edge) ≠ 7; decide,
    by unfold D2Incidence.Incident; decide⟩
  obtain ⟨z,n,m,h⟩ := pair_selected sat q d rfl (show (1 : Edge) < 17 by decide)
    (show cut 11 ∈ PairFamily.archivedCuts false from List.getElem_mem _)
  have p0 := row_at h 0 [posLit 19, posLit 87, negLit z] rfl
  have p6 := row_at h 6 [posLit z] rfl
  clear h sat
  simp only [Clause.eval, List.any_cons, List.any_nil, Bool.or_false, Lit.eval, posLit, negLit]
    at p0 p6 ⊢
  grind

private theorem read_20 (sat : ThetaSym.fullPrefix.eval a = true) :
    Clause.eval a [negLit 28, posLit 96] = true := by
  let q : ChordInput := ⟨cut 20,1,by change (1:Edge) ≠ 16 ∧ (1:Edge) ≠ 17; decide,
    by unfold D2Incidence.Incident; decide⟩
  let d : ChordInput := ⟨cut 20,7,by change (7:Edge) ≠ 16 ∧ (7:Edge) ≠ 17; decide,
    by unfold D2Incidence.Incident; decide⟩
  obtain ⟨z,n,m,h⟩ := pair_selected sat q d rfl (show (1 : Edge) < 7 by decide)
    (show cut 20 ∈ PairFamily.archivedCuts false from List.getElem_mem _)
  have p1 := row_at h 1 [negLit 28, posLit 96, posLit z] rfl
  have p6 := row_at h 6 [negLit z] rfl
  clear h sat
  simp only [Clause.eval, List.any_cons, List.any_nil, Bool.or_false, Lit.eval, posLit, negLit]
    at p1 p6 ⊢
  grind

def dTwoClauses : CNF :=
  [[negLit 4, negLit 19, negLit 5],
   [posLit 4, posLit 19, posLit 5],
   [negLit 13, negLit 28, negLit 14],
   [posLit 13, posLit 28, posLit 14],
   [negLit 86, negLit 96, negLit 87],
   [posLit 86, posLit 96, posLit 87],
   [posLit 5, negLit 14],
   [posLit 19, posLit 87],
   [negLit 28, posLit 96]]

theorem dTwo_sat (sat : ThetaSym.fullPrefix.eval a = true) : dTwoClauses.eval a = true := by
  simp only [dTwoClauses,CNF.eval,List.all_cons,List.all_nil,Bool.and_eq_true]
  exact ⟨(read_3 sat).1,(read_3 sat).2,(read_4 sat).1,(read_4 sat).2,(read_5 sat).1,
    (read_5 sat).2,read_6 sat,read_11 sat,read_20 sat,True.intro⟩

def dTwoBlocked (c : List Lit) : Bool :=
  dTwoClauses.any fun cl => cl.all fun l => c.contains l.neg

theorem dTwo_not_blocked (sat : ThetaSym.fullPrefix.eval a = true)
    {c : List Lit} (hc : cubeSat a c = true) : dTwoBlocked c = false := by
  apply Bool.eq_false_iff.mpr
  intro b
  obtain ⟨cl,mem,all⟩ := List.any_eq_true.mp b
  obtain ⟨l,hl,ev⟩ := List.any_eq_true.mp (List.all_eq_true.mp (dTwo_sat sat) cl mem)
  have t := List.all_eq_true.mp hc l.neg (List.contains_iff_mem.mp (List.all_eq_true.mp all l hl))
  change l.eval a = true at ev
  change l.neg.eval a = true at t
  rw [lit_eval_neg,ev] at t
  contradiction

def dTwoLeaves : List Nat :=
  [0,1,78,81,89,90,91,92,93,94,95,96,98,99,100,101,113,114,115,116,118,119,120,121,128,129,
   132,133,134,135,136,137,138,141,142,144,162,210,211,212,218,220,221,251,275,276,279,280,
   281,282,283,287,288,289,291]

set_option maxHeartbeats 8000000 in
theorem dTwo_count :
    dTwoLeaves.length = 55 ∧ dTwoLeaves.Nodup ∧
    (theta2610IndexedLeaves293.filter (fun p => dTwoBlocked p.2)).length = 55 ∧
    (theta2610IndexedLeaves293.all (fun p => dTwoLeaves.contains p.1 == dTwoBlocked p.2)) = true := by
  decide +kernel

theorem dTwo_excludes (sat : ThetaSym.fullPrefix.eval a = true)
    {item : Nat × List Lit} (mem : item ∈ theta2610IndexedLeaves293)
    (idx : item.1 ∈ dTwoLeaves) : ¬ cubeSat a item.2 = true := by
  have eq : dTwoLeaves.contains item.1 = dTwoBlocked item.2 :=
    beq_iff_eq.mp (List.all_eq_true.mp dTwo_count.2.2.2 item mem)
  intro h
  exact Bool.false_ne_true ((dTwo_not_blocked sat h).symm.trans
    (eq.symm.trans (List.contains_iff_mem.mpr idx)))

end Db666.ThetaT

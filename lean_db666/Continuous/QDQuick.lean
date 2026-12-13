import LDPosDefs
import LPrimary

/-!
# Sparse D2 checks without rebuilding the comparison caches

Each call comes from a strictly increasing edge pair, and the pair list has
no duplicates. Both directed meet lookups and the two bank lookups are
therefore fresh. Keep the cursor and clauses while dropping the caches.
The primary indices are computed with the checked lookup from LPrimary.
-/

namespace Db666.ThetaT.LBatch.Q.DQuick

open D2Geometry D2Orientation PairCut Theta2610Encoder KSignedSum

variable {c : PairFamily.ThetaCut} {n : Nat}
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

private def sgn (q : ChordInput) (e : Edge) : Lit :=
  if bandForward q.c e then quickSign q.f e else (quickSign q.f e).neg

private def bits (q : ChordInput) (i : Nat) : ChordBits :=
  chordBits q.mode (sgn q q.c.e1) (sgn q q.c.e2) (quickOrder q.f q.c.e1 q.c.e2)
    ⟨i, true⟩ ⟨i + 1, true⟩

private theorem bits_eq (q : ChordInput) (i : Nat) : bits q i = q.bits i := by
  simp only [bits,sgn,quickSign_eq q.f q.c.e1,quickSign_eq q.f q.c.e2,quickOrder_eq q.f q.c.e1 q.c.e2]
  rfl

private def fields : List ChordInput → Nat → CNF
  | [], _ => []
  | q :: qs, i =>
    chordCNF q.mode (sgn q q.c.e1) (sgn q q.c.e2) (quickOrder q.f q.c.e1 q.c.e2)
      ⟨i, true⟩ ⟨i + 1, true⟩ ++ fields qs (q.next i)

private theorem fields_eq (qs : List ChordInput) (i : Nat) :
    fields qs i = ChordInput.batchCNF qs i := by
  induction qs generalizing i with
  | nil => rfl
  | cons q qs ih =>
    simp only [fields,ChordInput.batchCNF,ih,sgn,quickSign_eq q.f q.c.e1,quickSign_eq q.f q.c.e2,quickOrder_eq q.f q.c.e1 q.c.e2]
    rfl

private def ord (c : PairFamily.ThetaCut) (e f g : Edge) : Lit :=
  if bandForward c e then quickOrder e f g else quickOrder e g f

private theorem ord_eq (c : PairFamily.ThetaCut) (e f g : Edge) :
    ord c e f g = ordAlong e (bandForward c e) f g := by
  simp only [ord,quickOrder_eq,ordAlong]

private def arcs (i : Nat) (j : Job c n) : PairQueries :=
  let q := j.q
  let d := j.d
  let x := bits q j.n
  let y := bits d j.m
  let p : FirstCall := ⟨q.f,x.t1,d.f,y.t1⟩
  let r : SecondCall := ⟨q.f,x.t2,d.f,y.t2⟩
  let o := ord q.c q.c.e1 p.f p.g
  let o' := ord q.c q.c.e2 r.g r.f
  let ix := firstIndex false q.c
  let iy := secondIndex false q.c
  let u := D2Intervals.query .e1 (decide (p.g = p.f)) (ix p.f) (ix p.g) p.a p.b o ⟨i,true⟩
  let k := if p.gated then i + 1 else i
  let v := D2Intervals.query .e2 (decide (r.g = r.f)) (iy r.f) (iy r.g) r.a r.b o' ⟨k,true⟩
  let z := if r.gated then k + 1 else k
  let A := D2Intervals.query .e1 (decide (p.g = p.f)) (0 : Fin 18) 0 p.a p.b o ⟨i,true⟩
  let B := D2Intervals.query .e2 (decide (r.g = r.f)) (0 : Fin 18) 0 r.a r.b o' ⟨k,true⟩
  ⟨PairState.initial z, (if p.gated then A.2 else []) ++ (if r.gated then B.2 else []), u.1, v.1⟩

private theorem arcs_eq (i : Nat) (j : Job c n) :
    let a := FirstCall.pair j.q j.n j.d j.m
    let b := SecondCall.pair j.q j.n j.d j.m
    let k := if a.gated then i + 1 else i
    let z := if b.gated then k + 1 else k
    arcs i j = ⟨PairState.initial z, (if a.gated then a.cnf j.q.c i else []) ++
      (if b.gated then b.cnf j.q.c k else []),
      a.bit j.q.c (firstIndex false j.q.c) i, b.bit j.q.c (secondIndex false j.q.c) k⟩ := by
  simp only [arcs, bits_eq, ord_eq j.q.c j.q.c.e1, ord_eq j.q.c j.q.c.e2]
  rfl

private def meet (q : ChordInput) (e : Edge) (i : Nat) : MeetStep :=
  let a := quickOrder q.f q.c.e1 e
  let b := quickOrder q.f e q.c.e1
  let x := quickOrder q.f q.c.e2 e
  let y := quickOrder q.f e q.c.e2
  ⟨meetBit q.mode a b x y ⟨i,true⟩, MeetCache.empty, if q.mode = .mid then i+1 else i,
    meetCNF q.mode a x ⟨i,true⟩⟩

private theorem meet_eq (p : MeetInput) (i : Nat) :
    meet p.q p.g i = ⟨p.bit i, MeetCache.empty, p.next i, p.cnf i⟩ := by
  simp only [meet,quickOrder_eq p.q.f p.q.c.e1 p.g,quickOrder_eq p.q.f p.g p.q.c.e1,
    quickOrder_eq p.q.f p.q.c.e2 p.g,quickOrder_eq p.q.f p.g p.q.c.e2]
  rfl

private def step (i : Nat) (j : Job c n) : Nat × CNF :=
  let x := arcs i j
  let out := if theta2610SimpleGraph.mustCross j.q.f j.d.f then
      let a := meet j.q j.d.f x.state.next
      let b := meet j.d j.q.f a.next
      let cross := pairCrossing (bits j.q j.n).delta (bits j.d j.m).delta (quickSign j.q.f j.d.f)
        (meetOperand a.out) (meetOperand b.out) b.next
      (x.addMeets a b).finish (some cross)
    else x.finish none
  (out.state.next,out.cnf)

set_option maxHeartbeats 1200000 in
private theorem step_eq {s : PairState} {j : Job c n} (h : clear s j) :
    step s.next j = ((act s j).state.next,(act s j).cnf) := by
  have ne : (j.q.f,j.d.f) ≠ (j.d.f,j.q.f) := fun e => j.lt.ne (Prod.mk.inj e).1
  unfold act PairState.step step
  by_cases ind : theta2610SimpleGraph.mustCross j.q.f j.d.f = true
  · have u : meet j.q j.d.f = fun i =>
        let p := MeetInput.ofChord j.q j.d j.same ind
        (⟨p.bit i, MeetCache.empty, p.next i, p.cnf i⟩ : MeetStep) :=
      funext fun i => meet_eq (MeetInput.ofChord j.q j.d j.same ind) i
    have v : meet j.d j.q.f = fun i =>
        let p := MeetInput.ofChord j.d j.q j.same.symm ((theta2610SimpleGraph.mustCross_symm _ _).trans ind)
        (⟨p.bit i, MeetCache.empty, p.next i, p.cnf i⟩ : MeetStep) :=
      funext fun i => meet_eq (MeetInput.ofChord j.d j.q j.same.symm ((theta2610SimpleGraph.mustCross_symm _ _).trans ind)) i
    simp only [ite_eq_left ind,dite_eq_left ind, u, v, bits_eq, quickSign_eq]
    cases x : (FirstCall.pair j.q j.n j.d j.m).gated <;>
      cases y : (SecondCall.pair j.q j.n j.d j.m).gated <;>
      simp only [arcs_eq,PairQueries.independent,PairQueries.finish,PairQueries.addMeets,PairState.arcs,
        FirstCache.step,SecondCache.step,MeetCache.step,PairState.initial,x,y,Bool.false_eq_true,
        ↓reduceIte,h.1,h.2.1,MeetInput.key,MeetInput.ofChord,ne,h.2.2.1,h.2.2.2]
  · simp only [ite_eq_right ind,dite_eq_right ind]
    cases x : (FirstCall.pair j.q j.n j.d j.m).gated <;>
      cases y : (SecondCall.pair j.q j.n j.d j.m).gated <;>
      simp only [arcs_eq,PairQueries.finish,PairState.arcs,FirstCache.step,SecondCache.step,
        PairState.initial,x,y,Bool.false_eq_true,↓reduceIte,h.1,h.2.1]

private def quickLoop : Nat → List (Job c n) → Nat × CNF
  | i, [] => (i,[])
  | i, j :: js =>
    let a := step i j
    let b := quickLoop a.1 js
    (b.1,a.2 ++ b.2)

private theorem loop_eq {s : PairState} {js : List (Job c n)}
    (nd : (js.map (fun j => (j.q.f,j.d.f))).Nodup) (cl : ∀ j ∈ js, clear s j) :
    quickLoop s.next js = ((loop false s js).state.next,(loop false s js).cnf) := by
  induction js generalizing s with
  | nil => rfl
  | cons i js ih =>
    rw [List.map_cons,List.nodup_cons] at nd
    have h := ih (s := (act s i).state) nd.2 (fun j hj =>
      preserved (i := i) (fun eq => nd.1 (List.mem_map.mpr ⟨j,hj,eq.symm⟩)) (cl j (List.mem_cons_of_mem _ hj)))
    simp only [quickLoop, step_eq (cl i List.mem_cons_self), h]
    rfl

def fast (k : Fin 21) (first next start stop : Nat) (rows : ClauseDB) : Bool :=
  let qs := ChordInput.forCut (dCut k)
  let b := quickLoop (first + ChordInput.usage qs) (pairs (dCut k) first)
  let cs := fields qs first ++ b.2
  b.1 == next && cs.length + start == stop && fits cs (start+1) rows

theorem fast_eq (k : Fin 21) (first next start stop : Nat) (rows : ClauseDB) :
    fast k first next start stop rows = dCheck k first next start stop rows := by
  let i := first + ChordInput.usage (ChordInput.forCut (dCut k))
  have h := loop_eq (s := PairState.initial i) (pairs_nodup (dCut k) first)
      (fun _ _ => ⟨rfl,rfl,rfl,rfl⟩)
  change quickLoop i (pairs (dCut k) first) = _ at h
  unfold i at h
  simp only [fast,fields_eq,h]
  rfl

end Db666.ThetaT.LBatch.Q.DQuick

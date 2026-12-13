import LKPosCache

/-!
# Reduction-friendly K1/K2 generator

Use insertion sort on the small lists of attainable sums and the
compressed comparison cache. Both changes preserve every emitted clause
and the final cursor.
-/

namespace Db666.ThetaT.LBatch.KPos

open Theta2610Encoder KCompare KSignedSum EncoderCircuit
open KPortOrder (Signal collect inArc)

def sorted (ts : List Term) : List Int :=
  ((rows ts).map Prod.snd).eraseDups.insertionSort (· ≤ ·)

theorem sorted_eq (ts : List Term) : sorted ts = candidates ts :=
  (List.mergeSort_eq_insertionSort (· ≤ ·) _).symm

def batch (first : Nat) (ts : List Term) : CNF :=
  (rows ts).map fun (g,v) => g ++ [⟨first + (sorted ts).idxOf v,true⟩]

def combine (first : Nat) (l r : List Term) (b₁ b₂ : Bit) : CNF :=
  let second := first + (sorted l).length
  batch first l ++ batch second r ++
    (sorted l).flatMap fun u =>
      (sorted r).flatMap fun v =>
        rhs [⟨first + (sorted l).idxOf u,false⟩,⟨second + (sorted r).idxOf v,false⟩] (u+v) b₁ b₂

def sumClauses (p : PairInput) (first : Nat) (b₁ b₂ : Bit) : CNF :=
  let ts := p.terms first
  let start := p.sumStart first
  clauses (p.gates first) ++
    if ts.length ≤ 2 then direct [] ts b₁ b₂
    else combine start (ts.take 2) (ts.drop 2) b₁ b₂

def cursor (p : PairInput) (first : Nat) : Nat :=
  let ts := p.terms first
  let start := p.sumStart first
  if ts.length ≤ 2 then start else start + (sorted (ts.take 2)).length + (sorted (ts.drop 2)).length

theorem sumClauses_eq (p : PairInput) (first : Nat) (b₁ b₂ : Bit) :
    sumClauses p first b₁ b₂ = p.body first b₁ b₂ := by
  simp only [sumClauses,combine,batch,sorted_eq]
  rfl

theorem cursor_eq (p : PairInput) (first : Nat) : cursor p first = p.after first := by
  simp only [cursor,sorted_eq]
  rfl

structure Reply where
  state : Packed
  out : Signal
  cnf : CNF

def Reply.read (x : Reply) : PortOutput := ⟨x.state.read,x.out,x.cnf⟩

namespace Packed

def ask (st : Packed) (r : Edge) (p q : Label) : Reply :=
  let k := key p q
  match st.cache k with
  | some id => ⟨st,(prec false r p q id).1,[]⟩
  | none =>
    let (v,cnf) := prec false r p q st.next
    if cnf.isEmpty then ⟨st,v,[]⟩ else ⟨st.put k,v,cnf⟩

theorem ask_eq (st : Packed) (r : Edge) (p q : Label) :
    st.read.ask false r p q = (st.ask r p q).read := by
  simp only [PortState.ask,ask,show st.read.cache = st.cache from rfl]
  cases h : st.cache (key p q) with
  | some id => rfl
  | none =>
    simp only [show st.read.next = st.next from rfl]
    cases h' : prec false r p q st.next with
    | mk v c =>
      simp only
      split
      · rfl
      · simp only [Reply.read,read_put _ _ h]

def arc (st : Packed) (r : Edge) (x p q : Label) : Reply :=
  let a := st.ask r p q
  let b := a.state.ask r q x
  let c := b.state.ask r x p
  let (v,cnf) := inArc c.state.next a.out b.out c.out
  let used := (collect a.out b.out c.out).2.length - 1
  ⟨{c.state with next := c.state.next + used},v,a.cnf ++ b.cnf ++ c.cnf ++ cnf⟩

theorem arc_eq (st : Packed) (r : Edge) (x p q : Label) :
    st.read.arc false r x p q = (st.arc r x p q).read := by
  simp only [PortState.arc,ask_eq,Reply.read]
  rfl

def step (st : Packed) (p : PairInput) : Packed × CNF :=
  let a := st.arc p.r p.q1 p.p1 p.p2
  let b := a.state.arc p.r p.q2 p.p1 p.p2
  let first := b.state.next
  ({b.state with next := cursor p first},a.cnf ++ b.cnf ++ sumClauses p first (asBit a.out) (asBit b.out))

theorem step_eq (st : Packed) (p : PairInput) :
    (st.read.step false p).state = (st.step p).1.read ∧
      (st.read.step false p).cnf = (st.step p).2 := by
  simp only [step,PortState.step,arc_eq,Reply.read,cursor_eq,sumClauses_eq]
  exact ⟨rfl,rfl⟩

def loop : Packed → List PairInput → Nat × CNF
  | st, [] => (st.next,[])
  | st, p::ps =>
    let a := st.step p
    let b := loop a.1 ps
    (b.1,a.2 ++ b.2)

theorem loop_eq (st : Packed) (ps : List PairInput) :
    (pairLoop false st.read ps).state.next = (st.loop ps).1 ∧
      (pairLoop false st.read ps).cnf = (st.loop ps).2 := by
  induction ps generalizing st with
  | nil => exact ⟨rfl,rfl⟩
  | cons p ps ih =>
    simp only [pairLoop,loop,(step_eq st p).1,(step_eq st p).2,(ih _).1,(ih _).2,and_self]

end Packed

def cut (e : Edge) (first : Nat) : Nat × CNF :=
  let a := Packed.loop (Packed.start (PortState.initial false e first)) (jobs e)
  (a.1,starCut false e (starIdFrom false e first) ++ a.2)

theorem cut_eq (e : Edge) (first : Nat) :
    (runCut false e first).state.next = (cut e first).1 ∧ (runCut false e first).cnf = (cut e first).2 := by
  have h := Packed.loop_eq (Packed.start (PortState.initial false e first)) (jobs e)
  rw [Packed.read_start] at h
  exact ⟨h.1,congrArg (starCut false e (starIdFrom false e first) ++ ·) h.2⟩

def checkCut (e : Edge) (first finish start stop : Nat) (wanted : ClauseDB) : Bool :=
  let c := cut e first
  c.1 == finish && c.2.length + start == stop && fits c.2 (start+1) wanted

end Db666.ThetaT.LBatch.KPos

import LKPosKernel
import LPrimary

/-!
# Indexed lookups for dense K cuts

Some checks read hundreds of clauses from a single cut, each with many
primary literals. Compute their numbers with the proven local indexing
functions and transport the check back to the same cut.
-/

namespace Db666.ThetaT.LBatch.KPos.Quick

open Theta2610Encoder KCompare KSignedSum KIntersection D2Pair EncoderCircuit
open KPortOrder (Signal collect inArc)

private def canonicalFast (r : Edge) (p q : Label) (id : Nat) : Signal × CNF :=
  KPortOrder.prec (operand false r p) (operand false r q)
    (KPortOrder.bankLit (quickSign p.1 r) (atTail p))
    (KPortOrder.bankLit (quickSign q.1 r) (atTail q))
    (quickOrder r p.1 q.1) ⟨id,true⟩

private def compareFast (r : Edge) (p q : Label) (id : Nat) : Signal × CNF :=
  if swapped p q then
    let c := canonicalFast r q p id
    (KPortOrder.flip c.1,c.2)
  else canonicalFast r p q id

private theorem compare_eq (r : Edge) (p q : Label) (id : Nat) :
    compareFast r p q id = prec false r p q id := by
  simp only [compareFast,canonicalFast,quickSign_eq,quickOrder_eq]
  rfl

private def contact (e g : Edge) (p : Label) : Option Lit :=
  if theta2610SimpleGraph.mustCross p.1 e then
    if atTail p then some (quickOrder p.1 g e) else some (quickOrder p.1 e g)
  else none

private theorem contact_eq (e g : Edge) (p : Label) : contact e g p = meetsInput e g p := by
  cases h : theta2610SimpleGraph.mustCross p.1 e <;> cases ht : atTail p <;>
    simp [contact,meetsInput,meetsLeg,h,ht,quickOrder_eq]

private def crossing (e : Edge) (p q : Label) (s : Bool × Bool) (id : Nat) : List Crossing :=
  if theta2610SimpleGraph.mustCross p.1 q.1 then
    [{ factors := ⟨.const (toward p s.1),.const (toward q s.2),quickSign p.1 q.1,0,0⟩
       onChord := contact e q.1 p
       onOther := contact e p.1 q
       andId := id }]
  else []

private def totalRows (p : PairInput) (first : Nat) (b₁ b₂ : Bit) : CNF :=
  let cs := slots.flatMap fun s =>
    crossing p.r (p.left s.1) (p.right s.2) s (p.andId first s)
  let gates := cs.flatMap Crossing.andGates
  let ts := cs.map Crossing.term
  let start := first + gates.length
  clauses gates ++
    if ts.length ≤ 2 then direct [] ts b₁ b₂
    else combine start (ts.take 2) (ts.drop 2) b₁ b₂

private theorem totalRows_eq (p : PairInput) (first : Nat) (b₁ b₂ : Bit) :
    totalRows p first b₁ b₂ = sumClauses p first b₁ b₂ := by
  simp only [totalRows,crossing,quickSign_eq,contact_eq]
  rfl

private def ask (st : Packed) (r : Edge) (p q : Label) : Reply :=
  let k := key p q
  match st.cache k with
  | some id => ⟨st,(compareFast r p q id).1,[]⟩
  | none =>
    let (v,cnf) := compareFast r p q st.next
    if cnf.isEmpty then ⟨st,v,[]⟩ else ⟨st.put k,v,cnf⟩

private theorem ask_eq (st : Packed) (r : Edge) (p q : Label) : ask st r p q = st.ask r p q := by
  simp only [ask,compare_eq,Packed.ask]
  cases st.cache (key p q) <;> rfl

private def arc (st : Packed) (r : Edge) (x p q : Label) : Reply :=
  let a := ask st r p q
  let b := ask a.state r q x
  let c := ask b.state r x p
  let (v,cnf) := inArc c.state.next a.out b.out c.out
  let used := (collect a.out b.out c.out).2.length - 1
  ⟨{c.state with next := c.state.next + used},v,a.cnf ++ b.cnf ++ c.cnf ++ cnf⟩

private def step (st : Packed) (p : PairInput) : Packed × CNF :=
  let a := arc st p.r p.q1 p.p1 p.p2
  let b := arc a.state p.r p.q2 p.p1 p.p2
  let first := b.state.next
  ({b.state with next := cursor p first},a.cnf ++ b.cnf ++ totalRows p first (asBit a.out) (asBit b.out))

private theorem step_eq (st : Packed) (p : PairInput) : step st p = st.step p := by
  have h (s : Packed) (r : Edge) (x p q : Label) : arc s r x p q = s.arc r x p q := by
    simp only [arc,ask_eq,Packed.arc]
  simp only [step,h,totalRows_eq,Packed.step]

private def loop : Packed → List PairInput → Nat × CNF
  | st, [] => (st.next,[])
  | st, p::ps =>
    let a := step st p
    let b := loop a.1 ps
    (b.1,a.2 ++ b.2)

private theorem loop_eq (st : Packed) (ps : List PairInput) : loop st ps = st.loop ps := by
  induction ps generalizing st with
  | nil => rfl
  | cons p ps ih => simp only [loop,Packed.loop,step_eq,ih]

def fast (e : Edge) (first finish start stop : Nat) (wanted : ClauseDB) : Bool :=
  let a := loop (Packed.start (PortState.initial false e first)) (jobs e)
  let cs := starCut false e (starIdFrom false e first) ++ a.2
  a.1 == finish && cs.length + start == stop && fits cs (start+1) wanted

theorem fast_eq (e : Edge) (first finish start stop : Nat) (wanted : ClauseDB) :
    fast e first finish start stop wanted = checkCut e first finish start stop wanted := by
  simp only [fast,loop_eq,checkCut,cut]

end Db666.ThetaT.LBatch.KPos.Quick

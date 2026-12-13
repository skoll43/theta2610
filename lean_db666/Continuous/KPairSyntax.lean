import KMeetings
import KIds
import KStarBatch

/-!
# K2. Operands, allocations and clauses of a pair of leg pairs

The two arc tests come first. The four slots then consume one AND variable
each time both directed leg memberships are literals. Only independent
edges contribute terms. A split sum receives the first ID after these gates.
-/

namespace Db666.KCompare

open Theta2610Encoder KIntersection KSignedSum D2Pair EncoderCircuit

structure PairInput where
  r : Edge
  p1 : Label
  p2 : Label
  q1 : Label
  q2 : Label

namespace PairInput

variable (p : PairInput)

def left (i : Bool) : Label := if i then p.p1 else p.p2

def right (i : Bool) : Label := if i then p.q1 else p.q2

def andCount (s : Slot) : Nat :=
  let e := (p.left s.1).1
  let f := (p.right s.2).1
  (theta2610SimpleGraph.mustCross e f &&
    theta2610SimpleGraph.mustCross e p.r && theta2610SimpleGraph.mustCross f p.r).toNat

def andId (first : Nat) (s : Slot) : Nat :=
  first + ((slots.takeWhile (· != s)).map p.andCount).sum

def atSlot (first : Nat) (s : Slot) : List Crossing :=
  crossings p.r (p.left s.1) (p.right s.2) s (p.andId first s)

def gates (first : Nat) : List Gate :=
  (slots.flatMap (p.atSlot first)).flatMap Crossing.andGates

def terms (first : Nat) : List Term :=
  (slots.flatMap (p.atSlot first)).map Crossing.term

def sumStart (first : Nat) : Nat := first + (p.gates first).length

def body (first : Nat) (b1 b2 : Bit) : CNF :=
  clauses (p.gates first) ++ encode (p.sumStart first) (p.terms first) b1 b2

def after (first : Nat) : Nat :=
  let ts := p.terms first
  let start := p.sumStart first
  if ts.length ≤ 2 then start else next (next start (ts.take 2)) (ts.drop 2)

end PairInput

open KPortOrder (Signal collect inArc)

def asBit : Signal → Bit
  | .inl b => .const b
  | .inr l => .lit l

/-- Only comparisons with a fresh variable need a cache entry.
The other comparisons emit no clauses, even when repeated. -/
structure PortState where
  next : Nat
  cache : Label × Label → Option Nat

structure PortOutput where
  state : PortState
  out : Signal
  cnf : CNF

structure PairOutput where
  state : PortState
  first : Nat
  b1 : Bit
  b2 : Bit
  cnf : CNF

def starIdFrom (mirror : Bool) (r : Edge) (first : Nat) (k : Label × Label) : Nat :=
  first + (starKeys mirror r).idxOf k

namespace PortState

def initial (mirror : Bool) (r : Edge) (first : Nat) : PortState :=
  let keys := starKeys mirror r
  ⟨first + keys.length, fun k => if k ∈ keys then some (starIdFrom mirror r first k) else none⟩

def ask (st : PortState) (mirror : Bool) (r : Edge) (p q : Label) : PortOutput :=
  let k := key p q
  match st.cache k with
  | some id => ⟨st, (prec mirror r p q id).1, []⟩
  | none =>
    let (v, cnf) := prec mirror r p q st.next
    if cnf.isEmpty then ⟨st, v, []⟩
    else ⟨⟨st.next + 1, fun j => if j = k then some st.next else st.cache j⟩, v, cnf⟩

/-- `in_arc(X,P,Q)` asks about P,Q first and folds the three comparisons
in that order. The first free XOR ID is determined by the final lookup. -/
def arc (st : PortState) (mirror : Bool) (r : Edge) (x p q : Label) : PortOutput :=
  let a := st.ask mirror r p q
  let b := a.state.ask mirror r q x
  let c := b.state.ask mirror r x p
  let (v, cnf) := inArc c.state.next a.out b.out c.out
  let used := (collect a.out b.out c.out).2.length - 1
  ⟨{ c.state with next := c.state.next + used }, v, a.cnf ++ b.cnf ++ c.cnf ++ cnf⟩

def step (st : PortState) (mirror : Bool) (p : PairInput) : PairOutput :=
  let a := st.arc mirror p.r p.q1 p.p1 p.p2
  let b := a.state.arc mirror p.r p.q2 p.p1 p.p2
  let first := b.state.next
  let b1 := asBit a.out
  let b2 := asBit b.out
  ⟨{ b.state with next := p.after first }, first, b1, b2,
    a.cnf ++ b.cnf ++ p.body first b1 b2⟩

end PortState

def incidentPairs (z : Fin 17) : List (Label × Label) :=
  let es := D2ThetaRotation.incident z
  es.flatMap fun e => es.filterMap fun f => if e < f then some ((e,z),(f,z)) else none

def jobs (r : Edge) : List PairInput :=
  let vs := (List.finRange 17).filter (KStar.offCut theta2610SimpleGraph r)
  vs.flatMap fun z => vs.flatMap fun w =>
    if z < w then
      (incidentPairs z).flatMap fun p => (incidentPairs w).map fun q =>
        ⟨r, p.1, p.2, q.1, q.2⟩
    else []

end Db666.KCompare

import D2SecondTheta
import D2PairGates

/-!
# D2-06. A single iteration in source order

The cursor is the first unreserved variable. The two arc lookups precede
the membership lookups. An adjacent pair skips both directed lookups and
has no sign input. Each cache is local to one cut.
-/

namespace Db666.D2Geometry

open D2Incidence Theta2610Encoder KSignedSum D2Orientation D2Pair

structure PairState where
  next : ℕ
  first : FirstCache
  second : SecondCache
  meets : MeetCache

def PairState.initial (n : ℕ) : PairState :=
  ⟨n, FirstCache.empty, SecondCache.empty, MeetCache.empty⟩

structure PairQueries where
  state : PairState
  cnf : CNF
  left : Bit
  right : Bit

structure PairOutput where
  state : PairState
  cnf : CNF
  pair : Pair
  other : Bit

def PairState.arcs (s : PairState) (mirror : Bool) (q : ChordInput) (n : ℕ)
    (d : ChordInput) (m : ℕ) : PairQueries :=
  let a := FirstCache.step s.first q.c (firstIndex mirror q.c) (FirstCall.pair q n d m) s.next
  let b := SecondCache.step s.second q.c (secondIndex mirror q.c) (SecondCall.pair q n d m) a.next
  ⟨⟨b.next, a.cache, b.cache, s.meets⟩, a.cnf ++ b.cnf, a.out, b.out⟩

def PairQueries.finish (x : PairQueries) (cross : Option Crossing) : PairOutput :=
  let p : Pair := ⟨x.left, cross⟩
  ⟨{x.state with next := x.state.next + p.gates.length},
    x.cnf ++ EncoderCircuit.clauses p.gates ++ p.emit [] x.right, p, x.right⟩

/-- In the membership interface the only Boolean constant allowed is
true. The invariant below excludes a constant false even on cache hits. -/
def meetOperand : Bit → Option Lit
  | .lit l => some l
  | .const _ => none

theorem meetOperand_eval {b : Bit} (allowed : b ≠ .const false) (fn : Assign) :
    hit fn (meetOperand b) = b.eval fn := by
  cases b with
  | lit => rfl
  | const b => cases b <;> first | contradiction | rfl

theorem meetOperand_below {b : Bit} {n : ℕ} (lo : b.below n) :
    ∀ l ∈ meetOperand b, l.var < n := by
  cases b <;> simp_all [meetOperand, Bit.below]

def PairQueries.addMeets (x : PairQueries) (a b : MeetStep) : PairQueries :=
  ⟨{x.state with next := b.next, meets := b.cache}, x.cnf ++ a.cnf ++ b.cnf, x.left, x.right⟩

def PairQueries.independent (x : PairQueries) (q : ChordInput) (n : ℕ)
    (d : ChordInput) (m : ℕ) (same : q.c = d.c)
    (ind : theta2610SimpleGraph.mustCross q.f d.f = true) : PairOutput :=
  let a := MeetCache.step x.state.meets (MeetInput.ofChord q d same ind) x.state.next
  let b := MeetCache.step a.cache (MeetInput.ofChord d q same.symm
    ((theta2610SimpleGraph.mustCross_symm d.f q.f).trans ind)) a.next
  let cross := pairCrossing (q.bits n).delta (d.bits m).delta (signLiteral q.f d.f)
    (meetOperand a.out) (meetOperand b.out) b.next
  (x.addMeets a b).finish (some cross)

def PairState.step (s : PairState) (mirror : Bool) (q : ChordInput) (n : ℕ)
    (d : ChordInput) (m : ℕ) (same : q.c = d.c) : PairOutput :=
  let x := s.arcs mirror q n d m
  if ind : theta2610SimpleGraph.mustCross q.f d.f = true then
    x.independent q n d m same ind
  else x.finish none

end Db666.D2Geometry

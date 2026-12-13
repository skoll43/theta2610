import Db666Verify.D2Orientation
import Db666Verify.D2ThetaRotation
import Db666Verify.D2Pair
import Std.Data.HashMap.Lemmas
import D2PairBounds

/-!
# The two three-spoke cuts of Θ(2,6,10)

The pole bit selects a vertex, not a reflection. Arms run clockwise from
the smallest incident label. Expressions use the original primary literals.
A side belongs to a chord and a vertex, independently of the queried leg.
-/

namespace Db666.K13

open Theta2610Encoder

abbrev Arm := Fin 3
abbrev Vertex := Fin 17

def hub (p : Bool) : Vertex := if p then 1 else 0

def spoke (p : Bool) (k : Arm) : Edge :=
  if p then (if k == 0 then 1 else if k == 1 then 7 else 17)
  else if k == 0 then 0 else if k == 1 then 8 else 2

def tip (p : Bool) (k : Arm) : Vertex :=
  if p then (if k == 0 then 2 else if k == 1 then 7 else 16)
  else if k == 0 then 2 else if k == 1 then 8 else 3

def outward (p : Bool) : Bool := !p

def tipOf (p : Bool) (v : Vertex) : Option Arm :=
  (List.finRange 3).find? fun k => tip p k == v

def others (k : Arm) : Arm × Arm :=
  if k == 0 then (1,2) else if k == 1 then (0,2) else (0,1)

def interior (p : Bool) (z : Vertex) : Bool := z != hub p && (tipOf p z).isNone

def vertices (p : Bool) : List Vertex := (List.finRange 17).filter (interior p)

abbrev Sides := Bool → Edge → Arm → Arm → Vertex → Bool

deriving instance Hashable for Lit

inductive E where
  | input (l : Lit)
  | neg (x : E)
  | xor (x y : E)
  | conj (x y : E)
  | bank (x y o : E)
  | side (p : Bool) (f : Edge) (i j : Arm) (z : Vertex)
  deriving DecidableEq, Hashable, Repr

def E.eval (a : Assign) (s : Sides) : E → Bool
  | .input l => l.eval a
  | .neg x => !(x.eval a s)
  | .xor x y => x.eval a s != y.eval a s
  | .conj x y => x.eval a s && y.eval a s
  | .bank x y o => KPortOrder.bankOrder (x.eval a s) (y.eval a s) (o.eval a s)
  | .side p f i j z => s p f i j z

inductive B where
  | const (b : Bool)
  | wire (e : E)
  deriving DecidableEq, Repr

def B.eval (a : Assign) (s : Sides) : B → Bool
  | .const b => b
  | .wire e => e.eval a s

def B.inputs : B → List E
  | .const _ => []
  | .wire e => [e]

def ord (f g h : Edge) : E := .input (orderLiteral f g h)
def sgn (f g : Edge) : E := .input (signLiteral f g)
def along (p : Bool) (f : Edge) (k : Arm) : E :=
  .input (D2Orientation.sgnAlong f (spoke p k) (outward p))

structure Port where
  k : Arm
  f : Edge
  bank : Option E
  deriving DecidableEq, Repr

inductive Meet where
  | between (i j : Edge)
  | before (i : Edge)
  | after (i : Edge)
  deriving DecidableEq, Repr

structure Chord where
  x : Port
  y : Port
  active : B
  delta : B
  spec : Meet
  deriving DecidableEq, Repr

def Chord.f (c : Chord) : Edge := c.x.f

def Chord.meets (c : Chord) (g : Edge) : E :=
  match c.spec with
  | .between i j => .xor (ord c.f i g) (ord c.f j g)
  | .before i => ord c.f g i
  | .after i => ord c.f i g

structure Leg where
  q : Port
  guard : List E
  eps : Bool
  deriving DecidableEq, Repr

def Leg.meets (l : Leg) (p : Bool) (f : Edge) : E :=
  if l.eps then ord l.q.f (spoke p l.q.k) f else ord l.q.f f (spoke p l.q.k)

structure Equation where
  guard : List E
  x : B
  y : B
  term : Option (E × E)
  deriving DecidableEq, Repr

def Equation.inputs (q : Equation) : List E :=
  q.guard ++ q.x.inputs ++ q.y.inputs ++ q.term.toList.flatMap (fun t => [t.1,t.2])

def Equation.value (a : Assign) (s : Sides) : Option (E × E) → Int
  | none => 0
  | some (act,pos) => if act.eval a s then D2Pair.sign (pos.eval a s) else 0

def Equation.Holds (a : Assign) (s : Sides) (q : Equation) : Prop :=
  (∀ e ∈ q.guard, e.eval a s = false) →
    Equation.value a s q.term =
      ((q.x.eval a s).toNat : Int) - (q.y.eval a s).toNat

end Db666.K13

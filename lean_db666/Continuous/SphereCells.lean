import KIdentity

/-!
# Parity for the cut along edge 0

The short path is 0,1. Its remaining leg at vertex 1 closes both lists
of incidences. The shared label (1,1) is intentional. Each comparison is
strict, so the entry for a label against itself vanishes.
-/

namespace Db666.D2Geometry.PoleParity

open KCompare Theta2610Encoder KSignedSum

def anchor : Label := (1,1)
def left : Label := (7,1)
def right : Label := (17,1)

def pos (p : Pattern) (x : Label) : Fin 72 := (port false 0 p x).slot

def hit (p : Pattern) (x y : Label) : Bool :=
  theta2610SimpleGraph.mustCross x.1 y.1 &&
    (meetsLeg 0 y.1 x).eval (primaryAssign p) &&
    (meetsLeg 0 x.1 y).eval (primaryAssign p)

def cell (p : Pattern) (x y : Label) : Bool :=
  decide (pos p x < pos p y) ^^ hit p x y

def rect (p : Pattern) (x z y w : Label) : Bool :=
  (cell p x y ^^ cell p x w) ^^ (cell p z y ^^ cell p z w)

def row (x z : Label) : Prop :=
  Valid 0 x ∧ Valid 0 z ∧ x.2 = z.2 ∧ x.1 ≠ z.1

def group (e : Edge) : List Label :=
  if theta2610SimpleGraph.mustCross (0 : Edge) e then [(e,tail e),(e,head e)] else [(e,head e)]

def parity {α : Type} (xs : List α) (f : α → Bool) : Bool :=
  xs.foldr (fun x b => f x ^^ b) false

def block (p : Pattern) (i j : Edge) : Bool :=
  parity (group i) fun x => parity (group j) (cell p x)

end Db666.D2Geometry.PoleParity

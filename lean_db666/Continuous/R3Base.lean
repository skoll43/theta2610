import K13Extend

/-!
# Oriented Reidemeister III requests for Θ(2,6,10)

Each side compares the other two edges with every possible fourth edge.
Equality of these comparisons means there is no crossing between them.
-/

namespace Db666.R3

open Theta2610Encoder

abbrev Cross (x y : Edge) := theta2610SimpleGraph.mustCross x y = true

structure Triple where
  a : Edge
  b : Edge
  c : Edge
  deriving DecidableEq, Repr

def Triple.Valid (t : Triple) : Prop :=
  t.a < t.b ∧ t.b < t.c ∧ Cross t.a t.b ∧ Cross t.a t.c ∧ Cross t.b t.c

def Adj (P : Pattern) (e x y : Edge) : Prop :=
  ∀ f : Edge, Cross e f → f ≠ x → f ≠ y → P.crossOrder e x f = P.crossOrder e y f

def Free (P : Pattern) (t : Triple) : Prop :=
  Adj P t.a t.b t.c ∧ Adj P t.b t.a t.c ∧ Adj P t.c t.a t.b

def Normal (P : Pattern) : Prop :=
  ∀ t : Triple, t.Valid → Free P t → P.crossOrder t.a t.b t.c = true

structure Request where
  tests : List (Lit × Lit)
  goal : Lit

def Request.Holds (r : Request) (a : Assign) : Prop :=
  (∃ p ∈ r.tests, p.1.eval a ≠ p.2.eval a) ∨ r.goal.eval a = true

def Request.Small (r : Request) : Prop :=
  (∀ p ∈ r.tests, p.1.var < 1939 ∧ p.2.var < 1939) ∧ r.goal.var < 1939

end Db666.R3

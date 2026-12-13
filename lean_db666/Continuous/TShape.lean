import TIntervals

/-! Geometry and finite data shared by all the triangle parity graphs. -/

open Set
open scoped unitInterval

namespace Db666.ThetaT

open D2Geometry SphereReduction Theta2610Encoder R3 D2Incidence D2Plane

structure Shape where
  u : Fin 17
  a : Edge
  b : Edge
  r : Edge
  deriving DecidableEq, Repr

def Shape.Good (t : Shape) : Prop :=
  t.a < t.b ∧ Incident theta2610SimpleGraph t.a t.u ∧ Incident theta2610SimpleGraph t.b t.u ∧
    Cross t.a t.r ∧ Cross t.b t.r

def Shape.Outside (t : Shape) (e : Edge) : Prop := e ≠ t.a ∧ e ≠ t.b ∧ e ≠ t.r

def Shape.Target (t : Shape) (e : Edge) : Option Edge → Prop
  | none => (theta2610Endpoints e).2 ≠ t.u
  | some f => t.Outside f ∧ Cross e f

def spoke (u : Fin 17) (j r : Edge) : Side :=
  .spoke j r (decide (u = (theta2610Endpoints j).1))

def Shape.sides (t : Shape) : List Side :=
  [spoke t.u t.a t.r, spoke t.u t.b t.r, .base t.r t.a t.b]

def Shape.used (t : Shape) (e : Edge) : List Side :=
  t.sides.filter fun s => theta2610SimpleGraph.mustCross e s.axis

noncomputable def param (U : Drawing) (e f : Edge) : I :=
  if h : Cross e f then (Concrete.parameters U).crossingParameter e f h else 0

theorem param_eq (U : Drawing) {e f : Edge} (h : Cross e f) :
    param U e f = (Concrete.parameters U).crossingParameter e f h := dite_eq_left h

noncomputable def Side.start (U : Drawing) : Side → I
  | .spoke _ _ tail => if tail then 0 else 1
  | .base r a _ => param U r a

noncomputable def Side.finish (U : Drawing) : Side → I
  | .spoke s r _ => param U s r
  | .base r _ b => param U r b

noncomputable def Side.piece {U : Drawing} (A : Chart U) (s : Side) : Set Plane :=
  A.path s.axis '' uIcc (s.start U) (s.finish U)

noncomputable def Shape.outline {U : Drawing} (A : Chart U) (t : Shape) : Set Plane :=
  {z | ∃ s ∈ t.sides, z ∈ s.piece A}

noncomputable def stopTime (U : Drawing) (e : Edge) : Option Edge → I
  | none => 1
  | some f => param U e f

end Db666.ThetaT

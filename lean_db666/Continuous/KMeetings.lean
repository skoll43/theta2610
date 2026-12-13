import KEvents
import Db666Verify.KIntersection

/-!
# K2. Executable leg-pair queries and their ranked geometric model

The cut edge is e. A true coordinate of the slot selects the leg directed
from its port to the attachment vertex. A false coordinate selects the
leg directed from the vertex to its port. Each independent pair contributes
one term, with at most one conjunction variable.
-/

namespace Db666

open Theta2610Encoder D2Orientation KSignedSum

namespace KCompare

def toward (p : Label) (first : Bool) : Bool :=
  if first then !atTail p else atTail p

/-- A missing input to the activation conjunction denotes constant true. -/
def meetsInput (e g : Edge) (p : Label) : Option Lit :=
  match meetsLeg e g p with
  | .const _ => none
  | .lit l => some l

theorem hit_meetsInput (fn : Assign) (e g : Edge) (p : Label) :
    D2Pair.hit fn (meetsInput e g p) = (meetsLeg e g p).eval fn := by
  cases h : theta2610SimpleGraph.mustCross p.1 e <;> cases ht : atTail p <;>
    simp [meetsInput, meetsLeg, h, ht, Bit.eval, D2Pair.hit]

def crossings (e : Edge) (p q : Label) (s : Bool × Bool) (id : Nat) :
    List D2Pair.Crossing :=
  if theta2610SimpleGraph.mustCross p.1 q.1 then
    [{ factors := ⟨.const (toward p s.1), .const (toward q s.2), signLiteral p.1 q.1, 0, 0⟩
       onChord := meetsInput e q.1 p
       onOther := meetsInput e p.1 q
       andId := id }]
  else []

/-- Crossing ranks start at one. The two terminal ranks are 0 and 20. -/
def eventRank (pat : Pattern) {f g : Edge} (hc : theta2610SimpleGraph.mustCross f g = true) :
    Nat := (rankAlong pat f true g hc).val + 1

theorem eventRank_bounds (pat : Pattern) {f g : Edge}
    (hc : theta2610SimpleGraph.mustCross f g = true) :
    0 < eventRank pat hc ∧ eventRank pat hc < 20 := by
  unfold eventRank
  omega

def cutRank (pat : Pattern) (e : Edge) (p : Label) : Nat :=
  if h : theta2610SimpleGraph.mustCross p.1 e = true then eventRank pat h
  else if atTail p then 20 else 0

/-- Compress the closed removed interval to one rank, because it contains
no event contributed by a different residual edge. -/
def rankedLeg (pat : Pattern) (e : Edge) (p : Label) : KIntersection.Leg where
  atHead := !atTail p
  last := 20
  removed := ⟨cutRank pat e p, cutRank pat e p, cutRank pat e p, le_rfl, le_rfl⟩
  bound := by
    change cutRank pat e p ≤ 20
    unfold cutRank
    split
    · exact (eventRank_bounds pat _).2.le
    · split <;> decide
  exterior := by
    change if !atTail p then cutRank pat e p < 20 else 0 < cutRank pat e p
    by_cases hc : theta2610SimpleGraph.mustCross p.1 e = true
    · rw [cutRank, dite_eq_left hc]
      split
      · exact (eventRank_bounds pat hc).2
      · exact (eventRank_bounds pat hc).1
    · rw [cutRank, dite_eq_right hc]
      cases atTail p <;> decide

def rankedMeeting (pat : Pattern) (e : Edge) (p q : Label) (id : Nat) :
    Option KIntersection.Meeting :=
  if h : theta2610SimpleGraph.mustCross p.1 q.1 = true then
    some {
      rankE := eventRank pat h
      rankF := eventRank pat ((theta2610SimpleGraph.mustCross_symm q.1 p.1).trans h)
      positive := pat.sgn p.1 q.1
      ordE := orderLiteral p.1 q.1 e
      ordF := orderLiteral q.1 p.1 e
      sgn := signLiteral p.1 q.1
      andId := id }
  else none

end KCompare

namespace D2Geometry.KChord

open ContinuousCrossingOrder KCompare

variable {S : S2JordanSchoenfliesModel} [TopologicalSpace S.Point]
variable {T : TopologicalS2Thrackle S theta2610SimpleGraph} {P : ParameterizedEdges T}
variable {D : PlanarDrawing P} {e : Edge} {r : ℝ}

noncomputable def pair (L M : KChord D e r) (C : CrossBlocks D)
    (ids : Bool × Bool → Nat) : KIntersection.Pair :=
  let pat := P.toCrossingPattern C.frames.sign C.frames.antisymm
  { atZ := fun i => rankedLeg pat e (L.pick i).label
    atW := fun j => rankedLeg pat e (M.pick j).label
    meeting := fun s => rankedMeeting pat e (L.pick s.1).label (M.pick s.2).label (ids s) }

end D2Geometry.KChord

end Db666

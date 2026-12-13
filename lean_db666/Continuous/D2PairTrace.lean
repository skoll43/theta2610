import D2PairStep
import D2PairSides

/-!
# D2-06. The side changes are consequences of the plane drawing

Both indicators refer to one directed open boundary arc. A directed
membership answer reads an actual crossing point. No parity or signed
intersection assumption is needed.
-/

open Set Topology
open scoped unitInterval

namespace Db666.D2Geometry

open D2Plane

open D2Incidence D2Corners ContinuousCrossingOrder D2Orientation Theta2610Encoder KSignedSum

variable {S : S2JordanSchoenfliesModel} [TopologicalSpace S.Point]
variable {T : TopologicalS2Thrackle S theta2610SimpleGraph} {P : ParameterizedEdges T}
variable {D : PlanarDrawing P} {c : Cut theta2610SimpleGraph} {r : ℝ}
variable {C : CrossBlocks D} {fn : Assign}
variable {mirror : Bool}

open D2Pair

variable {q d : ChordInput} {n m : ℕ} {L : ChordTable C r}

namespace ChordTable

structure PairBits (L : ChordTable C r) (q d : ChordInput) (a b : Bool) : Prop where
  first : a = true ↔ (L.boundary q.c).chart.cw (L.entry q).left.point
    (L.entry d).left.point (L.entry q).right.point
  second : b = true ↔ (L.boundary q.c).chart.cw (L.entry q).left.point
    (L.entry d).right.point (L.entry q).right.point

namespace PairBits

variable {a b : Bool} (bits : L.PairBits q d a b)
include bits

theorem miss (same : q.c = d.c)
    (disj : Disjoint (range (L.entry q).path) (range (L.entry d).path)) :
    SideTrace a [] b := by
  have eq : a = b := Bool.eq_iff_iff.mpr (bits.first.trans
    (((L.entry q).disjoint_sides (L.entry d) (L.band q.c) same
      (L.boundary q.c).chart disj).trans bits.second.symm))
  rw [eq]
  exact .same _

theorem dependent (same : q.c = d.c) (ne : q.f ≠ d.f)
    (dep : theta2610SimpleGraph.mustCross q.f d.f = false) : SideTrace a [] b :=
  bits.miss same ((L.entry q).path_disjoint (L.entry d) L.exactArcs ne dep)

theorem cross (same : q.c = d.c) (ind : theta2610SimpleGraph.mustCross q.f d.f = true)
    (meets : (range (L.entry q).path ∩ range (L.entry d).path).Nonempty) :
    SideTrace a [sign (decide ((L.entry q).left.z < (L.entry q).right.z)) *
      sign (decide ((L.entry d).left.z < (L.entry d).right.z)) *
      sign (C.frames.sign q.f d.f)] b := by
  obtain ⟨_,⟨s,rfl⟩,⟨t,eq⟩⟩ := meets
  have dir := (L.entry q).crossing_sides (L.entry d) (L.band _) L.exactArcs same ind
    (L.boundary q.c).chart C eq.symm
  have l := bits.first.trans (dir false)
  have u := bits.second.trans (dir true)
  generalize decide ((L.entry q).left.z < (L.entry q).right.z) = i at l u ⊢
  generalize decide ((L.entry d).left.z < (L.entry d).right.z) = j at l u ⊢
  generalize C.frames.sign q.f d.f = k at l u ⊢
  cases i <;> cases j <;> cases k <;> norm_num [sign] at l u ⊢ <;>
    rw [l,u] <;> first | exact .negative (.same _) | exact .positive (.same _)

/-- Translate the actual directed membership answers to the events of
the signed emitter before any AND or XOR for this pair is executed. -/
theorem independent (same : q.c = d.c)
    (ind : theta2610SimpleGraph.mustCross q.f d.f = true)
    (keep : Agrees 1939 C.bandPrimary fn) (own : L.Realizes q n fn) (guest : L.Realizes d m fn)
    {m₁ m₂ : Option Lit}
    (one : hit fn m₁ = (MeetInput.ofChord q d same ind).value fn)
    (two : hit fn m₂ = (MeetInput.ofChord d q same.symm
      ((theta2610SimpleGraph.mustCross_symm d.f q.f).trans ind)).value fn) (start : ℕ) :
    SideTrace a ((pairCrossing (q.bits n).delta (d.bits m).delta (signLiteral q.f d.f)
      m₁ m₂ start).events fn) b := by
  let p := MeetInput.ofChord q d same ind
  let p' := MeetInput.ofChord d q same.symm ((theta2610SimpleGraph.mustCross_symm d.f q.f).trans ind)
  have act : (hit fn m₁ && hit fn m₂) = true ↔
      (range (L.entry q).path ∩ range (L.entry d).path).Nonempty := by
    rw [Bool.and_eq_true, one, two, (L.entry q).inter_iff (L.entry d) (L.band _) L.exactArcs same ind]
    exact and_congr (p.value_iff (L.entry q) (L.band _) keep)
      (p'.value_iff (L.entry d) (L.band _) keep)
  have sgn : (signLiteral q.f d.f).eval fn = C.frames.sign q.f d.f := by
    have h : Agrees 1939 (primaryAssign (P.toCrossingPattern C.frames.sign C.frames.antisymm)) fn := keep
    exact sgnAlong_eval h true ((theta2610SimpleGraph.mustCross_symm d.f q.f).trans ind)
  simp only [Crossing.events, pairCrossing, Factors.product, sgn]
  split
  · rename_i active
    have eq₁ : sign ((q.bits n).delta.eval fn) =
        sign (decide ((L.entry q).left.z < (L.entry q).right.z)) := by
      exact congrArg sign (Bool.eq_iff_iff.mpr
        (own.reading.forward.trans ((chordTime_mono _ _).trans decide_eq_true_iff.symm)))
    have eq₂ : sign ((d.bits m).delta.eval fn) =
        sign (decide ((L.entry d).left.z < (L.entry d).right.z)) := by
      exact congrArg sign (Bool.eq_iff_iff.mpr
        (guest.reading.forward.trans ((chordTime_mono _ _).trans decide_eq_true_iff.symm)))
    rw [eq₁,eq₂]
    exact bits.cross same ind (act.mp active)
  · rename_i inactive
    exact bits.miss same (Set.disjoint_iff_inter_eq_empty.mpr
      (Set.not_nonempty_iff_eq_empty.mp (mt act.mpr inactive)))

end PairBits
end ChordTable
end Db666.D2Geometry

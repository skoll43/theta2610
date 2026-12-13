import K13Times
import K13Spots
import K13Program

/-!
# K₁,₃. Read signed equations on the actual path parameters

A chord or a leg meets another edge at an interior crossing exactly when
its two parameter times strictly bracket the crossing parameter. Its
orientation bit records the increasing direction of the parameter.
-/

open scoped unitInterval Classical

namespace Db666.K13

open Theta2610Encoder D2Incidence D2Geometry ContinuousCrossingOrder KSignedSum D2Pair

variable {S : S2JordanSchoenfliesModel} [TopologicalSpace S.Point]
variable {T : TopologicalS2Thrackle S theta2610SimpleGraph}
variable {P : ParameterizedEdges T} {D : PlanarDrawing P}

noncomputable abbrev patternOf (C : CrossBlocks D) : Pattern :=
  P.toCrossingPattern C.frames.sign C.frames.antisymm

noncomputable def chordStart (P : ParameterizedEdges T) (p : Bool) (c : Chord) : I :=
  hitTime P p c.f c.x.k

noncomputable def chordEnd (P : ParameterizedEdges T) (p : Bool) (c : Chord) : I :=
  hitTime P p c.f c.y.k

noncomputable def legStart (P : ParameterizedEdges T) (p : Bool) (l : Leg) : I :=
  hitTime P p l.q.f l.q.k

noncomputable def legEnd (l : Leg) : I := if l.eps then 1 else 0

noncomputable def changeOf (C : CrossBlocks D) (f g : Edge) (x y u v : I) : ℤ :=
  if ind : theta2610SimpleGraph.mustCross f g = true then
    if BetweenContacts x (P.crossingParameter f g ind) y ∧
        BetweenContacts u (P.crossingParameter g f
          ((theta2610SimpleGraph.mustCross_symm g f).trans ind)) v then
      sign (decide (x < y)) * sign (decide (u < v)) * sign (C.frames.sign f g)
    else 0
  else 0

variable {p : Bool} {z : Vertex} {f g : Edge} {c d : Chord} {l : Leg}
variable (C : CrossBlocks D)

include C in
theorem chord_ne (cm : c ∈ chords p) : chordStart P p c ≠ chordEnd P p c := by
  have cmp := hitRank_lt_iff P C.frames.sign C.frames.antisymm p c.f
  rcases lt_or_gt_of_ne (hitRank_ne (patternOf C) (chord_not_spoke cm) (chord_lt cm).ne)
    with lt | gt
  · exact ((cmp _ _).mp lt).ne
  · exact ((cmp _ _).mp gt).ne'

theorem chord_gap (_cm : c ∈ chords p) (active : c.Consecutive (patternOf C) p) (k : Arm) :
    ¬ BetweenContacts (chordStart P p c) (hitTime P p c.f k) (chordEnd P p c) := by
  unfold BetweenContacts chordStart chordEnd
  simp only [← hitRank_lt_iff P C.frames.sign C.frames.antisymm]
  exact active k

theorem leg_inside (hz : interior p z = true) (inc : Incident theta2610SimpleGraph g z)
    (mem : l ∈ legs p z g) : 0 < legStart P p l ∧ legStart P p l < 1 := by
  have cross := leg_cross hz inc mem
  rw [legStart, leg_f mem, hitTime_cross P cross]
  exact P.crossingParameter_interior _ _ cross

theorem leg_ne (_C : CrossBlocks D) (hz : interior p z = true) (inc : Incident theta2610SimpleGraph g z)
    (mem : l ∈ legs p z g) : legStart P p l ≠ legEnd l := by
  have h := leg_inside (P := P) hz inc mem
  rw [legEnd]
  split
  · exact h.2.ne
  · exact h.1.ne'

theorem leg_direction (hz : interior p z = true) (inc : Incident theta2610SimpleGraph g z)
    (mem : l ∈ legs p z g) : l.eps = decide (legStart P p l < legEnd l) := by
  have h := leg_inside (P := P) hz inc mem
  cases dir : l.eps <;> simp [legEnd, dir, h.2, h.1.not_gt]

private theorem leg_extreme (nearest : l.Nearest (patternOf C) p) (k : Arm) :
    if l.eps then hitTime P p l.q.f k ≤ legStart P p l
    else legStart P p l ≤ hitTime P p l.q.f k := by
  by_cases same : k = l.q.k
  · simp [legStart, same]
  have h := nearest k same
  have cmp := hitRank_lt_iff P C.frames.sign C.frames.antisymm p l.q.f
  split
  · rename_i hd
    rw [ite_eq_left hd] at h
    exact ((cmp _ _).mp h).le
  · rename_i hd
    rw [ite_eq_right hd] at h
    exact ((cmp _ _).mp h).le

theorem leg_gap (hz : interior p z = true) (inc : Incident theta2610SimpleGraph g z)
    (mem : l ∈ legs p z g) (nearest : l.Nearest (patternOf C) p) (k : Arm) :
    ¬ BetweenContacts (legStart P p l) (hitTime P p l.q.f k) (legEnd l) := by
  have bounds := leg_inside (P := P) hz inc mem
  have h := leg_extreme C nearest k
  unfold legEnd BetweenContacts
  split at h <;> grind

theorem leg_avoid (hz : interior p z = true) (inc : Incident theta2610SimpleGraph g z)
    (mem : l ∈ legs p z g) (nearest : l.Nearest (patternOf C) p)
    (_cm : c ∈ chords p) (eq : l.q.f = c.f)
    (t : I) (inside : t ∈ Set.uIcc (legStart P p l) (legEnd l)) :
    ¬ BetweenContacts (chordStart P p c) t (chordEnd P p c) := by
  have bounds := leg_inside (P := P) hz inc mem
  have x := leg_extreme C nearest c.x.k
  have y := leg_extreme C nearest c.y.k
  rw [Set.mem_uIcc, legEnd] at inside
  rw [chordStart, chordEnd, ← eq, BetweenContacts]
  split at x <;> grind

private theorem primary : Agrees 1939 (primaryAssign (patternOf C)) C.bandPrimary :=
  fun _ _ => rfl

theorem chord_direction (cm : c ∈ chords p) (s : Sides) :
    c.delta.eval C.bandPrimary s = decide (chordStart P p c < chordEnd P p c) := by
  rw [chord_delta cm (primary C) s]
  exact decide_eq_decide.mpr (hitRank_lt_iff P C.frames.sign C.frames.antisymm p c.f _ _)

theorem chord_hit (cm : c ∈ chords p) (s : Sides) (hg : isSpoke p g = false)
    (hc : theta2610SimpleGraph.mustCross c.f g = true) :
    (c.meets g).eval C.bandPrimary s = true ↔
      BetweenContacts (chordStart P p c) (P.crossingParameter c.f g hc) (chordEnd P p c) := by
  rw [chord_meets cm (primary C) s hg hc, StrictGap, BetweenContacts, chordStart, chordEnd]
  have left := hitRank_lt_crossRank_iff P C.frames.sign C.frames.antisymm p hc
  have right := crossRank_lt_hitRank_iff P C.frames.sign C.frames.antisymm p hc
  exact or_congr (and_congr (left _) (right _)) (and_congr (left _) (right _))

theorem leg_hit (hz : interior p z = true) (inc : Incident theta2610SimpleGraph g z)
    (mem : l ∈ legs p z g) (s : Sides) (hf : isSpoke p f = false)
    (hc : theta2610SimpleGraph.mustCross l.q.f f = true) :
    (l.meets p f).eval C.bandPrimary s = true ↔
      BetweenContacts (legStart P p l) (P.crossingParameter l.q.f f hc) (legEnd l) := by
  have edge := leg_f mem
  subst g
  rw [leg_meets_iff hz inc mem (primary C) s hc (residual_ne_spoke hf _),
    StrictGap, BetweenContacts, legStart, legEnd]
  have rb := crossRank_bounds (patternOf C) hc
  have tb : 0 < P.crossingParameter l.q.f f hc ∧ P.crossingParameter l.q.f f hc < 1 :=
    P.crossingParameter_interior _ _ hc
  have left := hitRank_lt_crossRank_iff P C.frames.sign C.frames.antisymm p hc l.q.k
  have right := crossRank_lt_hitRank_iff P C.frames.sign C.frames.antisymm p hc l.q.k
  cases l.eps <;> simp [rb.1, rb.2, rb.2.not_gt, tb.1, tb.2, tb.2.not_gt, tb.1.not_gt] <;>
    first | exact left | exact right

private theorem sgn_eval (s : Sides) (hc : theta2610SimpleGraph.mustCross f g = true) :
    (sgn f g).eval C.bandPrimary s = C.frames.sign f g :=
  signLiteral_eval (patternOf C) f g hc

theorem pair_value (cm : c ∈ chords p) (dm : d ∈ chords p) (s : Sides) :
    pairValue C.bandPrimary s c d = changeOf C c.f d.f
      (chordStart P p c) (chordEnd P p c) (chordStart P p d) (chordEnd P p d) := by
  rw [changeOf, pairValue]
  by_cases hc : theta2610SimpleGraph.mustCross c.f d.f = true
  · have hd := (theta2610SimpleGraph.mustCross_symm d.f c.f).trans hc
    simp only [dite_eq_left hc, Bool.and_eq_true_iff, and_iff_right hc,
      chord_hit C cm s (chord_not_spoke dm) hc, chord_hit C dm s (chord_not_spoke cm) hd,
      chord_direction C cm s, chord_direction C dm s, sgn_eval C s hc]
  · simp [Bool.eq_false_iff.mpr hc]

theorem leg_value (cm : c ∈ chords p) (hz : interior p z = true)
    (inc : Incident theta2610SimpleGraph g z) (mem : l ∈ legs p z g) (s : Sides) :
    legValue p C.bandPrimary s c l = changeOf C c.f l.q.f
      (chordStart P p c) (chordEnd P p c) (legStart P p l) (legEnd l) := by
  rw [changeOf, legValue]
  by_cases hc : theta2610SimpleGraph.mustCross c.f l.q.f = true
  · have hd := (theta2610SimpleGraph.mustCross_symm l.q.f c.f).trans hc
    have hg : isSpoke p l.q.f = false := (leg_f mem).symm ▸ incident_residual hz inc
    simp only [dite_eq_left hc, Bool.and_eq_true_iff, and_iff_right hc,
      chord_hit C cm s hg hc, leg_hit C hz inc mem s (chord_not_spoke cm) hd,
      chord_direction C cm s, leg_direction (P := P) hz inc mem, sgn_eval C s hc]
  · simp [Bool.eq_false_iff.mpr hc]

end Db666.K13

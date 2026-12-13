import K13Values
import K13Segment

/-!
# The two-arm disk for one three-spoke chord

Use the cut along the two supports of the chord under consideration.
All queries about that chord, including those at the other pole, will
use this same disk and the same side function.
-/

open Set
open scoped unitInterval Classical

namespace Db666.K13

open Theta2610Encoder D2Incidence D2Geometry ContinuousCrossingOrder KSignedSum D2Plane

variable {S : S2JordanSchoenfliesModel} [TopologicalSpace S.Point]
variable {T : TopologicalS2Thrackle S theta2610SimpleGraph}
variable {P : ParameterizedEdges T} {D : PlanarDrawing P} {C : CrossBlocks D} {r : ℝ}
variable {p : Bool} {c d : Chord} {g : Edge} {l : Leg} {z : Vertex}

abbrev support (cm : c ∈ chords p) := twoCut p c.x.k c.y.k (chord_lt cm)

abbrev owner (cm : c ∈ chords p) :=
  clawInput p c.x.k c.y.k (chord_lt cm) c.f (chord_not_spoke cm)

noncomputable def sides (L : ChordTable C r) : Sides := fun b f i j v =>
  if lt : i < j then
    if hf : isSpoke b f = false then
      (L.entry (clawInput b i j lt f hf)).sideBit
        (L.boundary (twoCut b i j lt)).chart (D.proj (T.vertexPos v))
    else false
  else false

noncomputable abbrev spotOf (C : CrossBlocks D) (p : Bool) (s : Sides) (x : Port) :=
  x.spot p (patternOf C) C.bandPrimary s

theorem primary_keep (C : CrossBlocks D) : Agrees 1939 (primaryAssign (patternOf C)) C.bandPrimary :=
  fun _ _ => rfl

theorem sides_vertex (L : ChordTable C r) (cm : c ∈ chords p) {v : I}
    (eq : P.edgePath g v = T.vertexPos z) :
    sides L p c.f c.x.k c.y.k z =
      (L.entry (owner cm)).sideBit (L.boundary (support cm)).chart (D.path g v) := by
  rw [sides, dite_eq_left (chord_lt cm), dite_eq_left (chord_not_spoke cm), ← eq]
  exact congrArg _ (D.proj_edge g v)

theorem chord_x_time (C : CrossBlocks D) (cm : c ∈ chords p) (s : Sides) :
    spotOf C p s c.x = contactSpot p (patternOf C) c.f c.x.k
      (decide (chordStart P p c < chordEnd P p c)) := by
  rw [spotOf, chord_x_spot cm (primary_keep C) s]
  exact congrArg (contactSpot p (patternOf C) c.f c.x.k)
    (decide_eq_decide.mpr (hitRank_lt_iff P C.frames.sign C.frames.antisymm p c.f c.x.k c.y.k))

theorem chord_y_time (C : CrossBlocks D) (cm : c ∈ chords p) (s : Sides) :
    spotOf C p s c.y = contactSpot p (patternOf C) c.f c.y.k
      (decide (chordEnd P p c < chordStart P p c)) := by
  rw [spotOf, chord_y_spot cm (primary_keep C) s]
  exact congrArg (contactSpot p (patternOf C) c.f c.y.k)
    (decide_eq_decide.mpr (hitRank_lt_iff P C.frames.sign C.frames.antisymm p c.f c.y.k c.x.k))

theorem leg_time (C : CrossBlocks D) (hz : interior p z = true)
    (inc : Incident theta2610SimpleGraph g z) (mem : l ∈ legs p z g) (s : Sides) :
    spotOf C p s l.q = contactSpot p (patternOf C) l.q.f l.q.k
      (decide (legStart P p l < legEnd l)) := by
  rw [spotOf, nearest_spot hz inc mem (primary_keep C) s,leg_f mem,
    ← leg_direction (P := P) hz inc mem]

theorem leg_vertex (P : ParameterizedEdges T) (inc : Incident theta2610SimpleGraph g z)
    (mem : l ∈ legs p z g) : P.edgePath l.q.f (legEnd l) = T.vertexPos z := by
  rw [legEnd,leg_f mem,leg_eps mem]
  split
  · rename_i h
    rw [Path.target,← beq_iff_eq.mp h]
    rfl
  · rename_i h
    rw [Path.source,inc.resolve_right (fun e => h (beq_iff_eq.mpr e.symm))]

variable (cm : c ∈ chords p) (M : MiddleChord D r (owner cm))

theorem owner_times :
    M.left.t = chordStart P p c ∧ M.right.t = chordEnd P p c :=
  ⟨(contact_iff_hitTime P (chord_not_spoke cm) _ _).mp M.faces.contact₁,
    (contact_iff_hitTime P (chord_not_spoke cm) _ _).mp M.faces.contact₂⟩

private theorem toward_iff {x y t : I} (h : BetweenContacts x t y) : x < t ↔ x < y := by
  unfold BetweenContacts at h
  grind

theorem owner_slots (H : ChordBoundary C (support cm) r) (ex : ExactArcs T) (s : Sides) :
    H.p M.left = project c.x.k c.y.k (spotOf C p s c.x) ∧
    H.p M.right = project c.x.k c.y.k (spotOf C p s c.y) := by
  obtain ⟨x,y⟩ := owner_times cm M
  have l := contact_position H ex (chord_not_spoke cm) (Or.inl rfl) M.faces.edge₁ x
  have u := contact_position H ex (chord_not_spoke cm) (Or.inr rfl) M.faces.edge₂ y
  simp only [toward_iff M.faces.toward₁] at l
  simp only [toward_iff M.faces.toward₂] at u
  simp only [x,y] at l u
  rw [chord_x_time C cm s,chord_y_time C cm s]
  exact ⟨l,u⟩

theorem owner_query (H : ChordBoundary C (support cm) r) (ex : ExactArcs T)
    (s : Sides) {X : BandPortAt D (support cm) r} {q : Port}
    (pos : H.p X = project c.x.k c.y.k (spotOf C p s q)) (valid : q.Valid p)
    (ne : spotOf C p s c.x ≠ spotOf C p s q ∧ spotOf C p s q ≠ spotOf C p s c.y) :
    H.chart.cw M.left.point X.point M.right.point ↔ (arc p c q).eval C.bandPrimary s = true := by
  obtain ⟨x,y⟩ := owner_slots cm M H ex s
  obtain ⟨vx,vy⟩ := chord_valid cm
  rw [(H.order.2 M.left X M.right).1,x,y,pos,
    arc_project (primary_keep C) (chord_lt cm) vx vy valid ne.1 ne.2]

end Db666.K13

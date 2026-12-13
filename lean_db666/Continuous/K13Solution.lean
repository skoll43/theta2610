import K13Endpoint
import K13Hit
import K13Extend

/-!
# Both three-spoke laws in a common drawing

Keep one chord fixed. Trimming the second edge to the exterior preserves
every possible crossing and both directions. Read the ends by the cut
ports or by the common value at a vertex. For a leg on the owner edge,
the raw interval already avoids the open interval of the chord.
-/

open Set
open scoped unitInterval Classical

namespace Db666.K13

open Theta2610Encoder D2Incidence D2Geometry ContinuousCrossingOrder KSignedSum D2Plane

variable {S : S2JordanSchoenfliesModel} [TopologicalSpace S.Point]
variable {T : TopologicalS2Thrackle S theta2610SimpleGraph}
variable {P : ParameterizedEdges T} {D : PlanarDrawing P} {C : CrossBlocks D} {r : ℝ}
variable {p : Bool} {c d : Chord} {g : Edge} {l : Leg} {z : Vertex}

variable (L : ChordTable C r) (pole : (extractTheta2610PoleBits T).1 = false)

private theorem other_edge (cm : c ∈ chords p) (s : Sides) {q : Port}
    (valid : q.Valid p) (ne : c.f ≠ q.f) :
    spotOf C p s c.x ≠ spotOf C p s q ∧ spotOf C p s q ≠ spotOf C p s c.y := by
  obtain ⟨x,y⟩ := chord_valid cm
  exact ⟨Port.spot_ne _ _ _ x valid ne,
    Port.spot_ne _ _ _ valid y (by rw [chord_f cm]; exact ne.symm)⟩

private theorem change_distinct (cm : c ∈ chords p) (M : MiddleChord D r (owner cm))
    (B : D.DirectBand (support cm) r) (H : ChordBoundary C (support cm) r)
    (ex : ExactArcs T) (hg : isSpoke p g = false) {u v t w : I}
    (tr : Trimmed (D.band (support cm) ∘ P.edgePath g) r u v t w)
    (off : D.path g t ∉ range M.path) (last : D.path g w ∉ range M.path) (fg : c.f ≠ g) :
    changeOf C c.f g (chordStart P p c) (chordEnd P p c) u v =
      ((M.sideBit H.chart (D.path g t)).toNat : ℤ) - (M.sideBit H.chart (D.path g w)).toNat := by
  have residual : (support cm).Residual g :=
    ⟨residual_ne_spoke hg _,residual_ne_spoke hg _⟩
  obtain ⟨x,y⟩ := owner_times cm M
  rw [← x,← y]
  exact (M.trimmed_hit B H.chart C ex residual tr off last fg).symm

include L pole in
theorem pair_law (p : Bool) : PairLaw p C.bandPrimary (sides L) := by
  intro c cm d dm lt hc hd
  have active := (chord_active cm (primary_keep C) (sides L)).mp hc
  have next := (chord_active dm (primary_keep C) (sides L)).mp hd
  let M := L.entry (owner cm)
  let B := L.band (support cm)
  let H := L.boundary (support cm)
  have hg := chord_not_spoke dm
  obtain ⟨t,w,tr⟩ := trim_window B hg (chord_ne C dm) (chord_gap C dm next)
    ⟨d.x.k,rfl⟩ (.inl ⟨d.y.k,rfl⟩)
  obtain ⟨x,y⟩ := chord_valid dm
  have ny : c.f ≠ d.y.f := by rw [chord_f dm]; exact lt.ne
  obtain ⟨off,first⟩ := trimmed_side cm M B H L.exactArcs (sides L) pole active hg
    (k := d.x.k) tr.left (chord_x_time C dm _) x (other_edge cm _ x lt.ne)
  obtain ⟨last,second⟩ := trimmed_side cm M B H L.exactArcs (sides L) pole active hg
    (k := d.y.k) tr.right (chord_y_time C dm _) y (other_edge cm _ y ny)
  rw [pair_value C cm dm, change_distinct cm M B H L.exactArcs hg tr off last lt.ne,first,second]

private theorem leg_change (cm : c ∈ chords p) (M : MiddleChord D r (owner cm))
    (B : D.DirectBand (support cm) r) (H : ChordBoundary C (support cm) r)
    (ex : ExactArcs T) (hz : interior p z = true) (inc : Incident theta2610SimpleGraph g z)
    (mem : l ∈ legs p z g) (nearest : l.Nearest (patternOf C) p) {t : I}
    (tr : Trimmed (D.band (support cm) ∘ P.edgePath l.q.f) r
      (legStart P p l) (legEnd l) t (legEnd l))
    (off : D.path l.q.f t ∉ range M.path) :
    changeOf C c.f l.q.f (chordStart P p c) (chordEnd P p c) (legStart P p l) (legEnd l) =
      ((M.sideBit H.chart (D.path l.q.f t)).toNat : ℤ) -
      (M.sideBit H.chart (D.path l.q.f (legEnd l))).toNat := by
  by_cases same : l.q.f = c.f
  · obtain ⟨x,y⟩ := owner_times cm M
    have avoid := leg_avoid C hz inc mem nearest cm same
    rw [← x,← y] at avoid
    rw [same] at tr ⊢
    rw [M.trimmed_same H.chart tr avoid,changeOf,dite_eq_right
      (Bool.eq_false_iff.mp (theta2610SimpleGraph.mustCross_irrefl c.f))]
  have hg : isSpoke p l.q.f = false := by rw [leg_f mem]; exact incident_residual hz inc
  have residual : (support cm).Residual l.q.f :=
    ⟨residual_ne_spoke hg _,residual_ne_spoke hg _⟩
  have last := M.path_off B ex residual (Ne.symm same) (t := legEnd l)
    (by unfold legEnd; split <;> simp)
  exact change_distinct cm M B H ex hg tr off last (Ne.symm same)

include L pole in
theorem leg_law (p : Bool) : LegLaw p C.bandPrimary (sides L) := by
  intro c cm z zv g gin l mem hc enabled
  have active := (chord_active cm (primary_keep C) _).mp hc
  have hz := (List.mem_filter.mp zv).2
  have inc := (D2ThetaRotation.mem_incident_iff z g).mp gin
  have nearest := (leg_nearest hz inc mem (primary_keep C) _).mp enabled
  let M := L.entry (owner cm)
  let B := L.band (support cm)
  let H := L.boundary (support cm)
  have hg : isSpoke p l.q.f = false := by rw [leg_f mem]; exact incident_residual hz inc
  have eq := leg_vertex P inc mem
  obtain ⟨t,w,tr⟩ := trim_window B hg (leg_ne C hz inc mem) (leg_gap C hz inc mem nearest)
    ⟨l.q.k,rfl⟩ (.inr ⟨z,hz,eq⟩)
  have fixed : w = legEnd l := tr.right.fixed (interior_outside B hz eq)
  subst w
  obtain ⟨off,first⟩ := trimmed_side cm M B H L.exactArcs (sides L) pole active hg
    (k := l.q.k) tr.left (leg_time C hz inc mem _) (leg_valid hz inc mem)
    (leg_distinct hz inc mem (primary_keep C) _ cm nearest)
  rw [leg_value C cm hz inc mem, leg_change cm M B H L.exactArcs hz inc mem nearest tr off,
    first, sides_vertex L cm eq]

include pole in
theorem from_table (prefixModel : PrefixModel C.bandPrimary) (L : ChordTable C r) :
    Model C.bandPrimary :=
  extend (s := sides L) prefixModel (fun p => ⟨pair_law L pole p,leg_law L pole p⟩)

end Db666.K13

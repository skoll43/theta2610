import K13Owner
import K13Inject
import K13Window
import K13Omitted
import K13TrimPort

/-!
# Reading a trimmed endpoint in the two-arm disk

On a supporting arm use the actual port of the cut. On the remaining
arm the endpoint does not move under trimming. Follow that arm back to
the hub port in the complement of the owner chord. Both calculations
read the same nine-stretch arc.
-/

open Set
open scoped unitInterval Classical

namespace Db666.K13

open Theta2610Encoder D2Incidence D2Geometry ContinuousCrossingOrder KSignedSum D2Plane

variable {S : S2JordanSchoenfliesModel} [TopologicalSpace S.Point]
variable {T : TopologicalS2Thrackle S theta2610SimpleGraph}
variable {P : ParameterizedEdges T} {D : PlanarDrawing P} {C : CrossBlocks D} {r : ℝ}
variable {p : Bool} {c d : Chord} {g : Edge} {l : Leg} {z : Vertex}

variable (cm : c ∈ chords p) (M : MiddleChord D r (owner cm))
variable (B : D.DirectBand (support cm) r) (H : ChordBoundary C (support cm) r)
variable (ex : ExactArcs T) (s : Sides) {q : Port}

include B ex in
theorem port_side {X : BandPortAt D (support cm) r}
    (pos : H.p X = project c.x.k c.y.k (spotOf C p s q)) (valid : q.Valid p)
    (ne : spotOf C p s c.x ≠ spotOf C p s q ∧ spotOf C p s q ≠ spotOf C p s c.y) :
    X.point ∉ range M.path ∧
      M.sideBit H.chart X.point = (arc p c q).eval C.bandPrimary s := by
  obtain ⟨x,y⟩ := owner_slots cm M H ex s
  have left : H.p X ≠ H.p M.left := by
    rw [pos,x]
    exact (project_ne (chord_lt cm) (.inl rfl) ne.1).symm
  have right : H.p X ≠ H.p M.right := by
    rw [pos,y]
    exact (project_ne (chord_lt cm) (.inr rfl) ne.2.symm).symm
  have off := boundary_off M X B H left right
  exact ⟨off,Bool.eq_iff_iff.mpr ((M.sideBit_boundary B H.chart X.level off).trans
    (owner_query cm M H ex s pos valid ne))⟩

include B ex in
theorem trimmed_side (pole : (extractTheta2610PoleBits T).1 = false)
    (active : c.Consecutive (patternOf C) p) (hg : isSpoke p g = false) {k : Arm} {v t : I}
    (tr : TrimEnd (D.band (support cm) ∘ P.edgePath g) r (hitTime P p g k) v t)
    (spot : spotOf C p s q =
      contactSpot p (patternOf C) g k (decide (hitTime P p g k < v)))
    (valid : q.Valid p)
    (ne : spotOf C p s c.x ≠ spotOf C p s q ∧ spotOf C p s q ≠ spotOf C p s c.y) :
    D.path g t ∉ range M.path ∧
      M.sideBit H.chart (D.path g t) = (arc p c q).eval C.bandPrimary s := by
  by_cases arm : k = c.x.k ∨ k = c.y.k
  · obtain ⟨X,edge,time,z,dir⟩ := trim_port D ex hg arm tr B
    have pos : H.p X = project c.x.k c.y.k (spotOf C p s q) := by
      rw [contact_position H ex hg arm edge time, spot]
      simp only [dir]
    have side := port_side cm M B H ex s pos valid ne
    rw [BandPortAt.point,edge,z] at side
    exact side
  obtain ⟨left,right⟩ := not_or.mp arm
  have out := other_outside B hg left right
  obtain rfl := tr.fixed out
  have member := (hitTime_mem_iff D ex hg k (hitTime P p g k)).mpr rfl
  have off := Set.disjoint_left.mp (chord_spoke_disjoint cm M ex active k)
  have level : r ≤ tubeHeight (range (D.spine (support cm))) (D.path g (hitTime P p g k)) := by
    rw [PlanarDrawing.band,Function.comp_apply] at out
    erw [D.realize g] at out
    exact out.le
  obtain ⟨X,edge,term,read⟩ := omitted_side cm M B ex active left right member level H.chart
  have pos : H.p X = project c.x.k c.y.k (spotOf C p s q) := by
    rw [spot]
    exact hub_position H pole _ left right edge term
  refine ⟨fun h => off h member,Bool.eq_iff_iff.mpr ?_⟩
  exact (M.sideBit_iff H.chart _).trans (read.trans (owner_query cm M H ex s pos valid ne))

end Db666.K13

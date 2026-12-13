import KKey
import D2BandCorners
import D2PolygonTheta

/-!
# K §2. The two caps of a single-edge band

At either terminal the cut edge is the reference ray. Reversing the
remaining counterclockwise list gives the increasing order of the
clockwise corner indices, including equal indices for repeated ports.
-/

open scoped unitInterval

namespace Db666.D2Geometry

open D2Incidence D2Corners ContinuousCrossingOrder Theta2610Encoder

variable {S : S2JordanSchoenfliesModel} [TopologicalSpace S.Point]

section General

variable {G : SimpleGraphFin} {T : TopologicalS2Thrackle S G} {P : ParameterizedEdges T}
variable {D : PlanarDrawing P} {R : Rotations G} {v : Fin G.numVerts} {e f g : Fin G.numEdges}

theorem PlanarDrawing.Realizes.corner_rank (real : D.Realizes R)
    (he : Incident G e v) (hf : Incident G f v) (hg : Incident G g v)
    (fe : f ≠ e) (ge : g ≠ e) :
    CycleCW (D.chord v e) (D.chord v f) (D.chord v g) ↔
      (cornerListCW (R.star v) e).idxOf f < (cornerListCW (R.star v) e).idxOf g := by
  let l := cornerListCW (R.star v) e
  have mem := (R.incident v e).mpr he
  have order : l.Pairwise (fun a b => CycleCW (D.chord v e) (D.chord v a) (D.chord v b)) := by
    rw [show l = _ from (afterRefCCW_reverse (R.star v) e).symm, List.pairwise_reverse]
    exact real v e mem
  have fm : f ∈ l := (mem_corner_iff (R.nodup v) mem).mpr ⟨(R.incident v f).mpr hf, fe⟩
  have gm : g ∈ l := (mem_corner_iff (R.nodup v) mem).mpr ⟨(R.incident v g).mpr hg, ge⟩
  have step {a b : Fin G.numEdges} (ha : a ∈ l) (hb : b ∈ l) (lt : l.idxOf a < l.idxOf b) :
      CycleCW (D.chord v e) (D.chord v a) (D.chord v b) := by
    simpa only [List.getElem_idxOf] using List.pairwise_iff_getElem.mp order _ _
      (List.idxOf_lt_length_iff.mpr ha) (List.idxOf_lt_length_iff.mpr hb) lt
  refine ⟨fun cw => ?_, step fm gm⟩
  rcases lt_trichotomy (l.idxOf f) (l.idxOf g) with lt | eq | gt
  · exact lt
  · obtain rfl := (List.idxOf_inj fm).mp eq
    exact (cw.asymm cw).elim
  · exact (cw.asymm (step gm fm gt)).elim

end General

namespace KPortAt

variable {T : TopologicalS2Thrackle S theta2610SimpleGraph} {P : ParameterizedEdges T}
variable {D : PlanarDrawing P} {e : Edge} {r : ℝ}
variable (x y : KPortAt D e r) (C : CrossBlocks D)

theorem tail_rank (poles : D.Poles) (h : x.i = 0) (k : y.i = 0) :
    CycleCW (D.chord (KCompare.tail e) e) (D.chord (KCompare.tail e) x.f)
      (D.chord (KCompare.tail e) y.f) ↔ (x.key C).rank < (y.key C).rank := by
  simp only [key, h, k, ↓reduceIte]
  exact (D.poles_iff.mp poles).corner_rank (.inl rfl) ((P.kTime_zero_iff x.ne.symm).mp h)
    ((P.kTime_zero_iff y.ne.symm).mp k) x.ne y.ne

theorem head_rank (poles : D.Poles) (h : x.i = 1) (k : y.i = 1) :
    CycleCW (D.chord (KCompare.head e) e) (D.chord (KCompare.head e) x.f)
      (D.chord (KCompare.head e) y.f) ↔ (x.key C).rank < (y.key C).rank := by
  simp only [key, h, k, one_ne_zero, ↓reduceIte]
  exact (D.poles_iff.mp poles).corner_rank (.inr rfl) ((P.kTime_one_iff x.ne.symm).mp h)
    ((P.kTime_one_iff y.ne.symm).mp k) x.ne y.ne

theorem tail_toward (h : x.i = 0) :
    StartsToward (D.path x.f) x.t x.z (D.chord (KCompare.tail e) x.f) := by
  have ht : x.t = terminalTime theta2610SimpleGraph (KCompare.tail e) x.f :=
    P.kTime_terminal x.ne ((P.kTime_zero_iff x.ne.symm).mp h) (.inl rfl)
  rw [ht]
  exact D.starts_terminal _ _ _

theorem head_toward (h : x.i = 1) :
    StartsToward (D.path x.f) x.t x.z (D.chord (KCompare.head e) x.f) := by
  have ht : x.t = terminalTime theta2610SimpleGraph (KCompare.head e) x.f :=
    P.kTime_terminal x.ne ((P.kTime_one_iff x.ne.symm).mp h) (.inr rfl)
  rw [ht]
  exact D.starts_terminal _ _ _

theorem axis_tail (D : PlanarDrawing P) (e : Edge) {j : I} (_hj : 0 < j) :
    StartsToward (D.path e) 0 j (D.chord (KCompare.tail e) e) := by
  simpa only [terminalTime, KCompare.tail, ↓reduceIte] using
    D.starts_terminal (KCompare.tail e) e j

theorem axis_head (D : PlanarDrawing P) (e : Edge) {j : I} (_hj : j < 1) :
    StartsToward (D.path e) 1 j (D.chord (KCompare.head e) e) := by
  simpa only [terminalTime, KCompare.head, (theta2610SimpleGraph.no_loops e).symm, ↓reduceIte]
    using D.starts_terminal (KCompare.head e) e j

end KPortAt
end Db666.D2Geometry

import D2DirectBand
import D2PolygonCross

/-!
# D2-01. Local signs on a metric band in the original drawing

Near a transverse crossing, both ports of the residual edge lie on
its selected affine block. The incoming displacement is a negative
multiple of its stored ray, the outgoing one a positive multiple.
The determinants here use the directed cut tangent as first argument.
These local tests do not prescribe an order around the boundary.
-/

open Set Filter Topology
open scoped unitInterval

namespace Db666.D2Geometry

open D2Incidence D2Plane ContinuousCrossingOrder D2Orientation

private theorem ray_signs {u v : Plane} {x y : ℝ} (tr : det v u ≠ 0)
    (hx : x < 0) (hy : 0 < y) (forward : Bool) :
    let tangent := if forward then u else -u
    let bit := along forward (decide (0 < det v u))
    (0 < det tangent (x • v) ↔ bit = true) ∧
    (0 < det tangent (y • v) ↔ (!bit) = true) := by
  have same (t : ℝ) : det u (t • v) = -t * det v u := by
    simp only [det, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    ring
  have rev (t : ℝ) : det (-u) (t • v) = t * det v u := by
    simp only [det, Prod.smul_fst, Prod.smul_snd, Prod.fst_neg, Prod.snd_neg, smul_eq_mul]
    ring
  cases forward <;> rcases lt_or_gt_of_ne tr with h | h <;>
    simp [same, rev, along, mul_pos_iff, hx, hy, hx.not_gt, h, h.not_gt]
  · exact ⟨(mul_pos_of_neg_of_neg hx h).le, mul_neg_of_pos_of_neg hy h⟩
  · exact ⟨mul_neg_of_neg_of_pos hx h, h.le⟩

variable {S : S2JordanSchoenfliesModel} [TopologicalSpace S.Point]

section General

variable {G : SimpleGraphFin} {T : TopologicalS2Thrackle S G}
variable {P : ParameterizedEdges T} {c : Cut G} {f e : Fin G.numEdges}

private theorem on_cut_arm (P : ParameterizedEdges T) (he : e = c.e1 ∨ e = c.e2)
    (hc : G.mustCross f e = true) :
    c.OnPath T (P.edgePath f (P.crossingParameter f e hc)) := by
  have on : OnEdge T e (P.edgePath f (P.crossingParameter f e hc)) :=
    .inr (.inr (S.transverse_in_interior _ _ _ (P.crossingParameter_spec f e hc)).2)
  rcases he with rfl | rfl
  · exact .inl on
  · exact .inr on

/-- Every mandatory crossing with a cut arm has a piece for all sufficiently
small positive radii. This also supplies the two actual ports in the literal test. -/
theorem PlanarDrawing.band_cross_piece (D : PlanarDrawing P) (exactArcs : ExactArcs T)
    (hf : c.Residual f) (he : e = c.e1 ∨ e = c.e2) (hc : G.mustCross f e = true) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∃ a b,
      Piece (D.band c ∘ P.edgePath f) r (P.crossingParameter f e hc) a b := by
  filter_upwards [D.small_band exactArcs c] with r cut
  exact cut.piece_at exactArcs hf (on_cut_arm P he hc)

/-- For the stored cut tangent take forward = true. Reversing the cut
negates the tangent and complements the incoming bit. -/
theorem PlanarDrawing.band_sign (D : PlanarDrawing P) (C : CrossBlocks D)
    (exactArcs : ExactArcs T) (hf : c.Residual f) (he : e = c.e1 ∨ e = c.e2)
    (hc : G.mustCross f e = true) (forward : Bool) :
    let t := P.crossingParameter f e hc
    let tangent := if forward then C.frames.ray e f else -C.frames.ray e f
    let bit := along forward (C.frames.sign f e)
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ a b, Piece (D.band c ∘ P.edgePath f) r t a b →
      (0 < det tangent (D.path f a - D.path f t) ↔ bit = true) ∧
      (0 < det tangent (D.path f b - D.path f t) ↔ (!bit) = true) := by
  intro t tangent bit
  let B := C.block f e
  have ht : t ∈ Ioo B.1 B.2 := C.inside f e hc
  have mid : 0 < t ∧ t < 1 := P.crossingParameter_interior f e hc
  have den : 0 < (B.2 : ℝ) - B.1 := sub_pos.mpr (ht.1.trans ht.2)
  have diff (z : I) (hz : z ∈ Ioo B.1 B.2) :
      D.path f z - D.path f t =
        (((z : ℝ) - t) / ((B.2 : ℝ) - B.1)) • C.frames.ray f e := by
    have line := (D.poly f).linear B (C.member f e hc)
    rw [line.slope (ht.1.trans ht.2) (Ioo_subset_Icc_self hz) (Ioo_subset_Icc_self ht),
      add_sub_cancel_left]
    rfl
  let U := fun (_ : Fin G.numEdges) (s : I) =>
    if s = t then Ioo B.1 B.2 else univ
  have near := (D.bandLevel exactArcs c).localized exactArcs U (by
    intro _ _ s _
    by_cases h : s = t
    · simpa only [U, h, ite_eq_left rfl] using Ioo_mem_nhds ht.1 ht.2
    · simp [U, h])
  filter_upwards [near] with r localize a b piece
  have sub : Icc a b ⊆ Ioo B.1 B.2 := by
    simpa only [U, ite_eq_left rfl] using localize f hf t (on_cut_arm P he hc) a b piece
  rw [diff a (sub (left_mem_Icc.mpr piece.lt.le)), diff b (sub (right_mem_Icc.mpr piece.lt.le))]
  exact ray_signs (C.frames.transverse f e hc)
    (div_neg_of_neg_of_pos (sub_neg.mpr (piece.incoming mid.1).2.1) den)
    (div_pos (sub_pos.mpr (piece.outgoing mid.2).1) den) forward

end General

open Theta2610Encoder KSignedSum

variable {T : TopologicalS2Thrackle S theta2610SimpleGraph}
variable {P : ParameterizedEdges T} {c : Cut theta2610SimpleGraph} {f e : Edge}

/-- The primary sign literal and its complement read the incoming and
outgoing determinant tests in every extension of the encoder assignment. -/
theorem PlanarDrawing.band_sgnAlong (D : PlanarDrawing P) (C : CrossBlocks D)
    (exactArcs : ExactArcs T) (hf : c.Residual f) (he : e = c.e1 ∨ e = c.e2)
    (hc : theta2610SimpleGraph.mustCross f e = true) (forward : Bool) :
    let t := P.crossingParameter f e hc
    let tangent := if forward then C.frames.ray e f else -C.frames.ray e f
    let primary := primaryAssign (P.toCrossingPattern C.frames.sign C.frames.antisymm)
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∃ a b, Piece (D.band c ∘ P.edgePath f) r t a b ∧
      ∀ fn, Agrees 1939 primary fn →
        (0 < det tangent (D.path f a - D.path f t) ↔ (sgnAlong f e forward).eval fn = true) ∧
        (0 < det tangent (D.path f b - D.path f t) ↔ (!(sgnAlong f e forward).eval fn) = true) := by
  intro t tangent primary
  filter_upwards [D.band_cross_piece exactArcs hf he hc,
    D.band_sign C exactArcs hf he hc forward] with r existsPiece signs
  obtain ⟨a, b, piece⟩ := existsPiece
  refine ⟨a, b, piece, fun fn keep => ?_⟩
  rw [sgnAlong_eval keep forward ((theta2610SimpleGraph.mustCross_symm e f).trans hc)]
  exact signs a b piece

end Db666.D2Geometry

import D2Planar
import D2WordCross
import D2LinearCross

/-!
# Crossing frames from the endpoints of the original segments

At a crossing we select a segment of each edge containing the crossing
in its relative interior. This choice belongs to the original drawing.
No crossing directions, alternation, or local frame changes are supplied
to the straightening of an individual cut.
-/

open Set Filter Topology
open scoped unitInterval

namespace Db666.D2Geometry

open D2Incidence D2Plane ContinuousCrossingOrder

variable {S : S2JordanSchoenfliesModel} {G : SimpleGraphFin}
variable [TopologicalSpace S.Point] {T : TopologicalS2Thrackle S G}
variable {P : ParameterizedEdges T} {c : Cut G}

theorem PlanarDrawing.continuous (D : PlanarDrawing P) (e : Fin G.numEdges) :
    Continuous (D.path e) := by
  apply OnePoint.isOpenEmbedding_coe.isEmbedding.continuous_iff.mpr
  exact (D.ψ.continuous.comp (P.edgePath e).continuous).congr (D.realize e)

noncomputable def PlanarDrawing.span (D : PlanarDrawing P) (e : Fin G.numEdges)
    (u : I × I) : Plane := D.path e u.2 - D.path e u.1

structure CrossBlocks (D : PlanarDrawing P) where
  block : Fin G.numEdges → Fin G.numEdges → I × I
  member : ∀ e f, G.mustCross e f = true → block e f ∈ (D.poly e).blocks
  inside : ∀ e f (hc : G.mustCross e f = true),
    P.crossingParameter e f hc ∈ Ioo (block e f).1 (block e f).2
  transverse : ∀ e f, G.mustCross e f = true →
    det (D.span e (block e f)) (D.span f (block f e)) ≠ 0

variable {D : PlanarDrawing P}

noncomputable def CrossBlocks.frames (C : CrossBlocks D) : Frames G where
  ray e f := D.span e (C.block e f)
  transverse := C.transverse

private theorem inner_ratio {a t b : I} (ht : t ∈ Ioo a b) :
    ((t : ℝ) - a) / ((b : ℝ) - a) ∈ Ioo (0 : ℝ) 1 := by
  have den : 0 < (b : ℝ) - a := sub_pos.mpr (ht.1.trans ht.2)
  exact ⟨div_pos (sub_pos.mpr ht.1) den, (div_lt_one den).mpr (by linarith [show (t : ℝ) < b from ht.2])⟩

namespace Straightening

variable (B : Straightening D c) (C : CrossBlocks D)
variable {e f : Fin G.numEdges} {s t : I}

/-- Every hinge misses the interior transverse crossing of two safe segments. -/
theorem regular (hc : G.mustCross e f = true)
    (ht : t ∈ Ioo (C.block e f).1 (C.block e f).2)
    (hs : s ∈ Ioo (C.block f e).1 (C.block f e).2)
    (eq : D.path e t = D.path f s) : B.word.Regular (D.path e t) := by
  have h := C.member e f hc
  have k := C.member f e ((G.mustCross_symm f e).trans hc)
  have first := ((D.poly e).linear _ h).blend_eq (ht.1.trans ht.2) (Ioo_subset_Icc_self ht)
  have second := ((D.poly f).linear _ k).blend_eq (hs.1.trans hs.2) (Ioo_subset_Icc_self hs)
  rw [first]
  exact B.word.regular_of_cross (B.safe e _ h) (B.safe f _ k) (inner_ratio ht)
    (inner_ratio hs) (first.symm.trans (eq.trans second)) (C.transverse e f hc)

/-- The same linear map works on both sides of the crossing. -/
theorem germ (hc : G.mustCross e f = true)
    (ht : t ∈ Ioo (C.block e f).1 (C.block e f).2)
    {L : PositiveFrame}
    (loc : ∀ᶠ q in 𝓝 (D.path e t), B.word.eval q = B.point e t + L.map (q - D.path e t)) :
    ∀ᶠ z in 𝓝 t, ∃ a : ℝ, (a > 0 ↔ z > t) ∧ (a < 0 ↔ z < t) ∧
      B.point e z = B.point e t + a • L.map (C.frames.ray e f) := by
  have line := (D.poly e).linear _ (C.member e f hc)
  have den : 0 < ((C.block e f).2 : ℝ) - (C.block e f).1 :=
    sub_pos.mpr (ht.1.trans ht.2)
  filter_upwards [(D.continuous e).continuousAt.eventually loc,
    Icc_mem_nhds ht.1 ht.2] with z hz h
  refine ⟨((z : ℝ) - t) / ((C.block e f).2 - ((C.block e f).1 : ℝ)),
    (div_pos_iff_of_pos_right den).trans sub_pos, ?_, ?_⟩
  · rw [div_lt_iff₀ den, zero_mul, sub_neg]
    rfl
  · change B.word.eval (D.path e z) = _
    rw [hz, line.slope (ht.1.trans ht.2) h (Ioo_subset_Icc_self ht), add_sub_cancel_left]
    apply congrArg (B.point e t + ·)
    apply Prod.ext <;> simp [CrossBlocks.frames, PlanarDrawing.span, PositiveFrame.map] <;> ring

private theorem axis_difference (b : Bool) (k : ℝ) (z t : I) {a : ℝ} {p : Plane}
    (eq : axis b k z = axis b k t + a • p) :
    (a * p.1 = if b then (z : ℝ) - t else (t : ℝ) - z) ∧ a * p.2 = 0 := by
  obtain ⟨x,y⟩ := Prod.mk.inj (show ((axis b k z).1, (axis b k z).2) =
    ((axis b k t).1 + a * p.1, (axis b k t).2 + a * p.2) from eq)
  cases b <;> simp [axis] at x y ⊢ <;> exact ⟨by linarith, y⟩

theorem contact (exactArcs : ExactArcs T) (i : BankContact (B.chart exactArcs)) :
    Alternates ((B.chart exactArcs).φ ∘ P.edgePath i.e) i.t ∧
    ∃ L : PositiveFrame, (L.map (C.frames.ray i.arm i.e)).2 = 0 ∧
      (0 < (L.map (C.frames.ray i.arm i.e)).1 ↔ i.forward = true) ∧
      ∀ᶠ z in 𝓝 i.t, i.t < z → ∃ a : ℝ, 0 < a ∧ (B.chart exactArcs).φ (P.edgePath i.e z) =
        ((i.x + a * (L.map (C.frames.ray i.e i.arm)).1,
          a * (L.map (C.frames.ray i.e i.arm)).2) : Plane) := by
  have hc := i.mustCross exactArcs
  have hc' := (G.mustCross_symm i.e i.arm).trans hc
  let s := P.crossingParameter i.arm i.e hc
  have hs : s ∈ Ioo (C.block i.arm i.e).1 (C.block i.arm i.e).2 := C.inside _ _ hc
  have ht : i.t ∈ Ioo (C.block i.e i.arm).1 (C.block i.e i.arm).2 := by
    rw [i.time_eq exactArcs]
    exact C.inside _ _ hc'
  have same : D.path i.arm s = D.path i.e i.t := by
    have a := S.transverse_in_interior _ _ _ (P.crossingParameter_spec _ _ hc)
    have b := S.transverse_in_interior _ _ _ (i.transverse exactArcs)
    have eq := T.disjoint_unique_intersection i.arm i.e _ _ hc a.1 a.2 b.2 b.1
    apply OnePoint.coe_injective
    rw [← D.realize, ← D.realize, show P.edgePath i.arm s = _ from eq]
  obtain ⟨L,loc⟩ := B.word.local_map (B.regular C hc hs ht same)
  have arm := B.germ C hc hs loc
  rw [same] at loc
  have other := B.germ C hc' ht loc
  have nodes : ∃ k, D.AtNodes B.word i.arm i.forward k := by
    unfold BankContact.arm BankContact.forward
    split
    · exact ⟨_, B.left⟩
    · exact ⟨_, B.right⟩
  obtain ⟨k, test⟩ := nodes
  have horizontal : (L.map (C.frames.ray i.arm i.e)).2 = 0 ∧
      (0 < (L.map (C.frames.ray i.arm i.e)).1 ↔ i.forward = true) := by
    apply axis_direction (t := s) (P.crossingParameter_interior _ _ hc).2
    filter_upwards [arm] with z hz lt
    obtain ⟨a,ha,_,eq⟩ := hz
    rw [B.at_nodes test, B.at_nodes test] at eq
    exact ⟨a, ha.mpr lt, axis_difference i.forward k z s eq⟩
  have pos : B.point i.e i.t = (i.x,0) :=
    OnePoint.coe_injective ((B.chart_apply exactArcs _ _).symm.trans i.pos)
  have both := linear_cross (g := (B.chart exactArcs).φ ∘ P.edgePath i.e) (x := i.x)
    (i.mid exactArcs) L (C.frames.transverse _ _ hc) horizontal.1
  specialize both (by
    filter_upwards [other] with z hz
    obtain ⟨a,ha,ha',eq⟩ := hz
    refine ⟨a,ha,ha',?_⟩
    rw [Function.comp_apply, B.chart_apply, eq, pos]
    apply congrArg (fun p : Plane => (p : Sphere))
    exact Prod.ext rfl (zero_add _))
  exact ⟨both.1, L, horizontal.1, horizontal.2, both.2⟩

/-- Compatibility is a consequence of transverse input segments, including
when the stored parametrization traverses the cut backwards. -/
theorem compatible (exactArcs : ExactArcs T) : Compatible C.frames (B.chart exactArcs) :=
  ⟨fun i => (B.contact C exactArcs i).1, fun i => (B.contact C exactArcs i).2⟩

end Straightening

end Db666.D2Geometry

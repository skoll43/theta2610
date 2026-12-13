import D2Spine
import D2BandLevel
import D2Tube
import D2BandRise
import D2PolylineStar

/-!
# The direct band of a two-edge path

Height is the distance to the actual embedded arc, capped at one.
The only contacts are the original encounters. The local star of a
polygonal arc and the two affine germs of a residual edge give the
required rise at each contact. No common horizontal projection is used.
-/

open Set Filter Topology
open scoped unitInterval

namespace Db666.D2Geometry

open D2Incidence D2Plane ContinuousCrossingOrder

variable {S : S2JordanSchoenfliesModel} {G : SimpleGraphFin}
variable [TopologicalSpace S.Point] {T : TopologicalS2Thrackle S G}
variable {P : ParameterizedEdges T} {c : Cut G}

private theorem rising_congr {α : Type} [LinearOrder α] [TopologicalSpace α]
    [OrderTopology α] [DenselyOrdered α] {f g : α → ℝ} {t : α}
    (hf : Rising f t) (eq : ∀ᶠ z in 𝓝 t, g z = f z) : Rising g t := by
  intro b hb
  obtain ⟨u, hu, small⟩ := exists_Ico_subset_of_mem_nhds eq ⟨b,hb⟩
  obtain ⟨v,hv,lt⟩ := exists_between (lt_min hu hb)
  obtain ⟨w,hw,mono⟩ := hf v hv
  refine ⟨w,⟨hw.1,hw.2.trans (lt_min_iff.mp lt).2.le⟩,?_⟩
  have e {z} (hz : z ∈ Icc t w) : g z = f z :=
    small ⟨hz.1, (hz.2.trans hw.2).trans_lt (lt_min_iff.mp lt).1⟩
  intro x hx y hy hxy
  rw [e hx,e hy]
  exact mono hx hy hxy

namespace PlanarDrawing

variable (D : PlanarDrawing P)

noncomputable def band (c : Cut G) : S.Point → ℝ :=
  tubeHeight (range (D.spine c)) ∘ D.ψ

theorem band_continuous (c : Cut G) : Continuous (D.band c) :=
  (tubeHeight_continuous (isCompact_range (D.spine_continuous c))
    (range_nonempty _)).comp D.ψ.continuous

theorem band_axis (exactArcs : ExactArcs T) (c : Cut G) (x : S.Point) :
    D.band c x = 0 ↔ c.OnPath T x := by
  rw [band,Function.comp_apply,tubeHeight_zero (isCompact_range (D.spine_continuous c))
    (range_nonempty _),D.spine_axis exactArcs]

theorem on_spine (exactArcs : ExactArcs T) (c : Cut G) (e : Fin G.numEdges) (t : I) :
    D.path e t ∈ range (D.spine c) ↔ c.OnPath T (P.edgePath e t) := by
  rw [← D.spine_axis exactArcs, D.realize]
  simp only [OnePoint.coe_injective.eq_iff]
  simp

theorem isolated_on_spine (exactArcs : ExactArcs T) {e} (he : c.Residual e) (t : I) :
    ∀ᶠ z in 𝓝 t, D.path e z ∈ range (D.spine c) → z = t := by
  obtain ⟨p,q,only,_⟩ := c.encounters T he
  have finite : {z | D.path e z ∈ range (D.spine c)}.Finite := by
    apply (((finite_singleton q).insert p).preimage (P.injective e).injOn).subset
    intro z hz
    exact (only _).mp ⟨(range_iff P exactArcs e _).mp ⟨z,rfl⟩,
      (D.on_spine exactArcs c e z).mp hz⟩
  have near := (finite.sdiff (t := {t})).isClosed.isOpen_compl.mem_nhds
    (show t ∉ {z | D.path e z ∈ range (D.spine c)} \ {t} from fun h => h.2 rfl)
  filter_upwards [near] with z hz h
  exact by_contra fun ne => hz ⟨h,ne⟩

theorem band_rise (exactArcs : ExactArcs T) {e} (he : c.Residual e) {t}
    (ht : c.OnPath T (P.edgePath e t)) : LocalRise (D.band c ∘ P.edgePath e) t := by
  have hp := (D.on_spine exactArcs c e t).mpr ht
  have hf := D.spine_continuous c
  have rise := (D.poly e).distance_rise (isCompact_range hf) hp
    ((D.spine_poly c).star hf _) (D.isolated_on_spine exactArcs he t)
  have eq : ∀ᶠ z in 𝓝 t, (D.band c ∘ P.edgePath e) z =
      Metric.infDist (D.path e z) (range (D.spine c)) := by
    have hc : Continuous (D.path e) :=
      OnePoint.isOpenEmbedding_coe.isEmbedding.continuous_iff.mpr
        ((D.ψ.continuous.comp (P.edgePath e).continuous).congr (D.realize e))
    have cont := (Metric.continuous_infDist_pt (range (D.spine c))).comp hc
    have lt : (fun z => Metric.infDist (D.path e z) (range (D.spine c))) t < 1 := by
      dsimp only
      rw [Metric.infDist_zero_of_mem hp]
      exact zero_lt_one
    filter_upwards [(cont.tendsto t).eventually_lt_const lt] with z hz
    rw [Function.comp_apply,band,Function.comp_apply,D.realize,tubeHeight_coe]
    exact min_eq_right hz.le
  exact ⟨rising_congr rise.1 eq, rising_congr (α := Iᵒᵈ) rise.2 eq⟩

noncomputable def bandLevel (exactArcs : ExactArcs T) (c : Cut G) : BandLevel P c where
  level := D.band c
  continuous := D.band_continuous c
  nonneg _ := tubeHeight_nonneg _ _
  axis := D.band_axis exactArcs c
  germs _ he _ ht := D.band_rise exactArcs he ht

theorem small_band (exactArcs : ExactArcs T) (c : Cut G) :
    ∀ᶠ r in 𝓝[>] (0:ℝ), BandCut P c (D.band c) r := by
  let _ := D.ψ.symm.t2Space
  exact (D.bandLevel exactArcs c).small exactArcs

end PlanarDrawing
end Db666.D2Geometry

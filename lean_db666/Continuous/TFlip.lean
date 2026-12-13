import TIntervals
import R3PlaneAxes

/-!
# A transverse crossing switches the local side

In crossing coordinates the boundary agrees locally with the vertical
axis. Each open half-ball is connected, and both regions accumulate at
the origin. The horizontal arc traverses these two half-balls in one
order or the other, regardless of its parametrization.
-/

open Set Filter Topology
open scoped unitInterval

namespace Db666.ThetaT

open D2Plane D2Geometry SphereReduction Theta2610Encoder

private theorem half_separation {Γ L R : Set Plane} {p : Plane} (H : Plane ≃ₜ Plane)
    (zero : H p = 0) (axis : ∀ᶠ z in 𝓝 p, z ∈ Γ ↔ (H z).1 = 0)
    (ol : IsOpen L) (orr : IsOpen R) (sep : Disjoint L R)
    (cover : L ∪ R = Γᶜ) (fl : frontier L = Γ) (fr : frontier R = Γ) :
    ∃ N ∈ 𝓝 p, ∀ x ∈ N, ∀ y ∈ N, (H x).1 < 0 → 0 < (H y).1 → ¬ (x ∈ L ↔ y ∈ L) := by
  have back : Tendsto H.symm (𝓝 0) (𝓝 p) := by
    simpa only [← zero, H.symm_apply_apply] using H.symm.continuous.tendsto 0
  obtain ⟨δ, pos, small⟩ := Metric.mem_nhds_iff.mp (back.eventually axis)
  let D := Metric.ball (0 : Plane) δ
  let N := H ⁻¹' D
  have near : N ∈ 𝓝 p :=
    H.continuous.continuousAt.preimage_mem_nhds (by rw [zero]; exact Metric.ball_mem_nhds _ pos)
  have test (z : Plane) (hz : z ∈ N) : z ∈ L ∪ R ↔ (H z).1 ≠ 0 := by
    have eq : H.symm (H z) ∈ Γ ↔ (H (H.symm (H z))).1 = 0 := small hz
    rw [H.symm_apply_apply] at eq
    rw [cover, mem_compl_iff, eq]
  have atCenter : p ∈ Γ := axis.self_of_nhds.mpr (congrArg Prod.fst zero)
  obtain ⟨a,ha,al⟩ := mem_closure_iff_nhds.mp
    (frontier_subset_closure (show p ∈ frontier L from fl.symm ▸ atCenter)) N near
  obtain ⟨b,hb,br⟩ := mem_closure_iff_nhds.mp
    (frontier_subset_closure (show p ∈ frontier R from fr.symm ▸ atCenter)) N near
  let X := H ⁻¹' (D ∩ {z : Plane | z.1 < 0})
  let Y := H ⁻¹' (D ∩ {z : Plane | 0 < z.1})
  have cx : IsPreconnected X := H.isPreconnected_preimage.mpr
    ((convex_ball _ _).inter (convex_halfSpace_lt (LinearMap.fst ℝ ℝ ℝ).isLinear 0)).isPreconnected
  have cy : IsPreconnected Y := H.isPreconnected_preimage.mpr
    ((convex_ball _ _).inter (convex_halfSpace_gt (LinearMap.fst ℝ ℝ ℝ).isLinear 0)).isPreconnected
  have sx : X ⊆ L ∪ R := fun z hz =>
    (test z hz.1).mpr (show (H z).1 < 0 from hz.2).ne
  have sy : Y ⊆ L ∪ R := fun z hz =>
    (test z hz.1).mpr (show 0 < (H z).1 from hz.2).ne'
  have parts (z : Plane) (hz : z ∈ N) (h : z ∈ L ∪ R) : z ∈ X ∪ Y := by
    rcases lt_or_gt_of_ne ((test z hz).mp h) with neg | pos
    · exact .inl ⟨hz,neg⟩
    · exact .inr ⟨hz,pos⟩
  refine ⟨N, near, ?_⟩
  intro x hx y hy neg pos eq
  have mx : x ∈ X := ⟨hx,neg⟩
  have my : y ∈ Y := ⟨hy,pos⟩
  rcases cx.subset_or_subset ol orr sep sx with xl | xr <;>
    rcases cy.subset_or_subset ol orr sep sy with yl | yr
  · exact disjoint_left.mp sep (union_subset xl yl (parts b hb (.inr br))) br
  · exact disjoint_left.mp sep (eq.mp (xl mx)) (yr my)
  · exact disjoint_left.mp sep (eq.mpr (yl my)) (xr mx)
  · exact disjoint_left.mp sep al (union_subset xr yr (parts a ha (.inl al)))

private theorem subinterval {l t r : I} (lt : l < t) (tr : t < r)
    {M : Set I} (near : M ∈ 𝓝 t) :
    ∃ u ∈ Ioo l t, ∃ v ∈ Ioo t r, Icc u v ⊆ M := by
  obtain ⟨a,at',left⟩ := exists_Ioc_subset_of_mem_nhds near ⟨l,lt⟩
  obtain ⟨b,tb,right⟩ := exists_Ico_subset_of_mem_nhds near ⟨r,tr⟩
  obtain ⟨u,lu,ut⟩ := exists_between (max_lt lt at')
  obtain ⟨v,tv,vr⟩ := exists_between (lt_min tr tb)
  refine ⟨u,⟨(max_lt_iff.mp lu).1,ut⟩,v,⟨tv,(lt_min_iff.mp vr).1⟩,?_⟩
  intro s hs
  rcases le_total s t with st | ts
  · exact left ⟨(max_lt_iff.mp lu).2.trans_le hs.1,st⟩
  · exact right ⟨ts,hs.2.trans_lt (lt_min_iff.mp vr).2⟩

private theorem through_axis {f : I → Plane} (cf : Continuous f) (inj : Function.Injective f)
    {u t v : I} (ut : u < t) (tv : t < v) (zero : f t = 0)
    (flat : ∀ z ∈ Icc u v, (f z).2 = 0) :
    ((f u).1 < 0 ∧ 0 < (f v).1) ∨ ((f v).1 < 0 ∧ 0 < (f u).1) := by
  let g (s : I) := (f s).1
  have gi : InjOn g (Icc u v) :=
    fun a ha b hb eq => inj (Prod.ext eq ((flat a ha).trans (flat b hb).symm))
  have gt : g t = 0 := congrArg Prod.fst zero
  have uv := (ut.trans tv).le
  have left := left_mem_Icc.mpr uv
  have mid : t ∈ Icc u v := ⟨ut.le,tv.le⟩
  have right := right_mem_Icc.mpr uv
  rcases le_total (g u) (g v) with inc | dec
  · have mono := ContinuousOn.strictMonoOn_of_injOn_Icc uv inc cf.fst.continuousOn gi
    exact .inl ⟨(mono left mid ut).trans_eq gt, gt.symm.trans_lt (mono mid right tv)⟩
  · have anti := ContinuousOn.strictAntiOn_of_injOn_Icc uv dec cf.fst.continuousOn gi
    exact .inr ⟨(anti mid right tv).trans_eq gt, gt.symm.trans_lt (anti left mid ut)⟩

theorem local_flip {U : Drawing} (A : R3.Chart U) {e s : Edge} (h : R3.Cross e s)
    {Γ L R : Set Plane}
    (near : ∀ᶠ z in 𝓝 (A.path e ((Concrete.parameters U).crossingParameter e s h)),
      z ∈ Γ ↔ z ∈ range (A.path s))
    (ol : IsOpen L) (orr : IsOpen R) (sep : Disjoint L R)
    (cover : L ∪ R = Γᶜ) (fl : frontier L = Γ) (fr : frontier R = Γ)
    {l r : I} (lt : l < (Concrete.parameters U).crossingParameter e s h)
    (tr : (Concrete.parameters U).crossingParameter e s h < r) :
    ∃ u ∈ Ioo l ((Concrete.parameters U).crossingParameter e s h),
    ∃ v ∈ Ioo ((Concrete.parameters U).crossingParameter e s h) r,
      ¬ (A.path e u ∈ L ↔ A.path e v ∈ L) := by
  let t := (Concrete.parameters U).crossingParameter e s h
  obtain ⟨H,zero,axes⟩ := R3.plane_axes A h
  have axis : ∀ᶠ z in 𝓝 (A.path e t), z ∈ Γ ↔ (H z).1 = 0 := by
    filter_upwards [near,axes] with z hn ha using hn.trans ha.2
  obtain ⟨N,hn,opposite⟩ := half_separation H zero axis ol orr sep cover fl fr
  have small : ∀ᶠ z in 𝓝 t, A.path e z ∈ N ∧ (H (A.path e z)).2 = 0 := by
    have tend := (A.continuous e).tendsto t
    filter_upwards [tend.eventually hn, tend.eventually axes] with z hz ha
    exact ⟨hz,ha.1.mp (mem_range_self z)⟩
  obtain ⟨u,hu,v,hv,sub⟩ := subinterval lt tr small
  refine ⟨u,hu,v,hv,?_⟩
  have uv := (hu.2.trans hv.1).le
  have a := (sub (left_mem_Icc.mpr uv)).1
  have b := (sub (right_mem_Icc.mpr uv)).1
  rcases through_axis (H.continuous.comp (A.continuous e)) (H.injective.comp (A.injective e))
      hu.2 hv.1 zero (fun _ hz => (sub hz).2) with x | y
  · exact opposite _ a _ b x.1 x.2
  · exact fun eq => opposite _ b _ a y.1 y.2 eq.symm

end Db666.ThetaT

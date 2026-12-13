import D2StarDistance
import D2Adapted

/-!
# Distance to a locally star-shaped set along a polygonal edge

At an isolated contact both outgoing affine branches leave the set.
Use elapsed time as the ray parameter, reversing the order on the
incoming branch. This also covers a contact at a bend or an endpoint.
-/

open Set Filter Topology
open scoped unitInterval

namespace Db666.D2Geometry

open D2Plane

private theorem distance_branch {α : Type} [TopologicalSpace α] [LinearOrder α]
    [OrderTopology α] [DenselyOrdered α] {f : α → Plane} {K : Set Plane}
    (hk : IsCompact K) {t : α} (hp : f t ∈ K) (star : LocalStar K (f t))
    (iso : ∀ᶠ z in 𝓝 t, f z ∈ K → z = t) {u b : α} (hu : u ∈ Ioc t b)
    (d : Plane) (scale : α → ℝ) (cont : ContinuousAt scale t)
    (zero : scale t = 0) (mono : StrictMono scale)
    (line : ∀ z ∈ Icc t u, f z = f t + scale z • d) :
    ∃ w ∈ Ioc t b, StrictMonoOn (fun z => Metric.infDist (f z) K) (Icc t w) := by
  have near : Tendsto scale (𝓝 t) (𝓝 0) := zero ▸ cont.tendsto
  have both := iso.and (near.eventually (star.increase hk hp d))
  obtain ⟨v, hv, good⟩ := exists_Ico_subset_of_mem_nhds both ⟨u, hu.1⟩
  obtain ⟨w, hw, gap⟩ := exists_between (lt_min hu.1 hv)
  obtain ⟨hwu, hwv⟩ := lt_min_iff.mp gap
  refine ⟨w, ⟨hw, hwu.le.trans hu.2⟩, ?_⟩
  intro x hx y hy hxy
  obtain ⟨only, grow⟩ := good (show y ∈ Ico t v from ⟨hy.1, hy.2.trans_lt hwv⟩)
  have off : f y ∉ K := fun h => (hx.1.trans_lt hxy).ne' (only h)
  have sub := Icc_subset_Icc (le_refl t) hwu.le
  rw [line y (sub hy)] at off
  change Metric.infDist (f x) K < Metric.infDist (f y) K
  rw [line x (sub hx), line y (sub hy)]
  exact grow off _ ⟨zero ▸ mono.monotone hx.1, mono hxy⟩

theorem Polyline.distance_rise {f : I → Plane} (D : Polyline f) {K : Set Plane}
    (hk : IsCompact K) {t : I} (hp : f t ∈ K) (star : LocalStar K (f t))
    (iso : ∀ᶠ z in 𝓝 t, f z ∈ K → z = t) :
    LocalRise (fun z => Metric.infDist (f z) K) t := by
  constructor
  · intro b hb
    obtain ⟨u, hu, d, line⟩ := D.right hb
    exact distance_branch hk hp star iso hu d (fun z => (z : ℝ) - t)
      (continuous_subtype_val.continuousAt.sub continuousAt_const) (sub_self _)
      (fun _ _ h => sub_lt_sub_right (α := ℝ) h _) line
  · intro b hb
    obtain ⟨u, hu, d, line⟩ := D.left (t := t) (b := b) hb
    exact distance_branch (α := Iᵒᵈ) (f := f) (t := t) (u := u) hk hp star iso
      ⟨hu.2, hu.1⟩ d (fun z => (t : ℝ) - (OrderDual.ofDual z : I).val)
      (show ContinuousAt (fun z : I => (t : ℝ) - z) t from
        continuousAt_const.sub continuous_subtype_val.continuousAt)
      (sub_self _) (fun _ _ h => sub_lt_sub_left (α := ℝ) h _)
      (fun z hz => line z ⟨hz.2, hz.1⟩)

end Db666.D2Geometry

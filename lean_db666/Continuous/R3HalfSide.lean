import R3Extensions

/-!
# Local preservation of the upper half-plane

Where a homeomorphism fixes the horizontal axis, injectivity prevents
nearby points off the axis from landing on it. A sufficiently small
upper half-ball is connected, so one positive image determines the side
of every image there. Applying this to the inverse gives the converse.
-/

open Set Filter Topology

namespace Db666.R3

open D2Plane

private theorem upper_half (H : Plane ≃ₜ Plane) (zero : H 0 = 0)
    (base : ∀ᶠ z in 𝓝 (0 : Plane), z.2 = 0 → H z = z)
    (w : ∃ᶠ z in 𝓝 (0 : Plane), 0 < z.2 ∧ 0 < (H z).2) :
    ∀ᶠ z in 𝓝 (0 : Plane), 0 < z.2 → 0 < (H z).2 := by
  have tend : Tendsto H (𝓝 0) (𝓝 0) := by simpa only [zero] using H.continuous.tendsto 0
  obtain ⟨r, pos, sub⟩ := Metric.mem_nhds_iff.mp (tend.eventually base)
  have ball : ∀ᶠ z in 𝓝 (0 : Plane), z ∈ Metric.ball 0 r := Metric.ball_mem_nhds _ pos
  obtain ⟨p, ⟨hp, im⟩, small⟩ := (w.and_eventually ball).exists
  have half : Convex ℝ {z : Plane | 0 < z.2} :=
    convex_halfSpace_gt (LinearMap.snd ℝ ℝ ℝ).isLinear 0
  have connected := ((convex_ball (0 : Plane) r).inter half).isPreconnected
  filter_upwards [ball] with z hz up
  apply lt_of_not_ge
  intro down
  obtain ⟨x, ⟨hx, above⟩, flat⟩ := connected.intermediate_value
    (a := z) (b := p) ⟨hz,up⟩ ⟨small,hp⟩ H.continuous.snd.continuousOn
    (show (0 : ℝ) ∈ Icc (H z).2 (H p).2 from ⟨down,im.le⟩)
  have eq : H x = x := H.injective (sub hx flat)
  exact (show 0 < x.2 from above).ne' ((congrArg Prod.snd eq.symm).trans flat)

theorem half_side (H : Plane ≃ₜ Plane) (zero : H 0 = 0)
    (base : ∀ᶠ z in 𝓝 (0 : Plane), z.2 = 0 → H z = z)
    (w : ∃ᶠ z in 𝓝 (0 : Plane), 0 < z.2 ∧ 0 < (H z).2) :
    ∀ᶠ z in 𝓝 (0 : Plane), (0 < (H z).2 ↔ 0 < z.2) ∧ ((H z).2 = 0 ↔ z.2 = 0) := by
  have tend : Tendsto H (𝓝 0) (𝓝 0) := by simpa only [zero] using H.continuous.tendsto 0
  have inv : ∀ᶠ z in 𝓝 (0 : Plane), z.2 = 0 → H.symm z = z :=
    base.mono fun _ h flat => H.symm_apply_eq.mpr (h flat).symm
  have back : ∃ᶠ z in 𝓝 (0 : Plane), 0 < z.2 ∧ 0 < (H.symm z).2 :=
    tend.frequently (w.mono fun z h => ⟨h.2, by rw [H.symm_apply_apply]; exact h.1⟩)
  have rev := upper_half H.symm (H.symm_apply_eq.mpr zero.symm) inv back
  filter_upwards [upper_half H zero base w, tend.eventually rev, base, tend.eventually inv]
    with z forward reverse fix fix'
  rw [H.symm_apply_apply] at reverse fix'
  exact ⟨⟨reverse,forward⟩,fun h => (congrArg Prod.snd (fix' h)).trans h,
    fun h => (congrArg Prod.snd (fix h)).trans h⟩

end Db666.R3

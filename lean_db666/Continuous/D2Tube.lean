import D2Planar

/-!
# Distance tubes around a compact subset of the plane

The capped distance is one off a compact band, so it extends over
infinity. For a nonempty compact centre set the nearest point exists.
This identifies even the closed sublevels with unions of closed balls.
-/

namespace Db666.D2Plane

open OnePoint

noncomputable def tubeHeight (K : Set Plane) (z : Sphere) : ℝ :=
  z.elim 1 (fun p => min 1 (Metric.infDist p K))

@[simp] theorem tubeHeight_infty (K : Set Plane) : tubeHeight K ∞ = 1 := rfl

theorem tubeHeight_coe (K : Set Plane) (p : Plane) :
    tubeHeight K p = min 1 (Metric.infDist p K) := rfl

theorem tubeHeight_nonneg (K : Set Plane) (z : Sphere) : 0 ≤ tubeHeight K z := by
  induction z using OnePoint.rec with
  | infty => exact zero_le_one
  | coe p => exact le_min zero_le_one Metric.infDist_nonneg

variable {K : Set Plane}

theorem tubeHeight_zero (hk : IsCompact K) (hne : K.Nonempty) (z : Sphere) :
    tubeHeight K z = 0 ↔ ∃ p ∈ K, z = (p : Sphere) := by
  induction z using OnePoint.rec with
  | infty => simp
  | coe p =>
    have zero : Metric.infDist p K ≤ 0 ↔ Metric.infDist p K = 0 :=
      ⟨fun h => le_antisymm h Metric.infDist_nonneg, fun h => h.le⟩
    rw [le_antisymm_iff, and_iff_left (tubeHeight_nonneg _ _), tubeHeight_coe, min_le_iff,
      or_iff_right one_pos.not_ge, zero, ← hk.isClosed.mem_iff_infDist_zero hne]
    exact ⟨fun hp => ⟨p, hp, rfl⟩, fun ⟨_, hq, eq⟩ => (OnePoint.coe_injective eq).symm ▸ hq⟩

/-- Closed bands of any real radius are compact in the plane. -/
theorem tubeBand_compact (hk : IsCompact K) (r : ℝ) :
    IsCompact {q | ∃ p ∈ K, q ∈ Metric.closedBall p r} := by
  rcases le_or_gt 0 r with hr | hr
  · have he : {q | ∃ p ∈ K, q ∈ Metric.closedBall p r} = Metric.cthickening r K := by
      rw [hk.cthickening_eq_biUnion_closedBall hr]
      ext q
      simp
    rw [he]
    exact hk.cthickening
  · have he : {q | ∃ p ∈ K, q ∈ Metric.closedBall p r} = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      rintro q ⟨p, _, hp⟩
      exact hr.not_ge (dist_nonneg.trans (Metric.mem_closedBall.mp hp))
    rw [he]
    exact isCompact_empty

theorem tubeHeight_continuous (hk : IsCompact K) (hne : K.Nonempty) :
    Continuous (tubeHeight K) := by
  apply continuous_iff_continuousAt.mpr
  intro z
  induction z using OnePoint.rec with
  | infty =>
    apply OnePoint.continuousAt_infty.mpr
    intro s hs
    have band := tubeBand_compact hk 1
    refine ⟨_, band.isClosed, band, ?_⟩
    intro q hq
    have outside : 1 ≤ Metric.infDist q K := by
      obtain ⟨p, hp, nearest⟩ := hk.exists_infDist_eq_dist hne q
      rw [nearest]
      exact le_of_not_ge fun h => hq ⟨p, hp, Metric.mem_closedBall.mpr h⟩
    change tubeHeight K q ∈ s
    rw [tubeHeight_coe, min_eq_left outside]
    exact mem_of_mem_nhds hs
  | coe p =>
    apply OnePoint.continuousAt_coe.mpr
    exact (continuous_const.min (Metric.continuous_infDist_pt K)).continuousAt

theorem tubeHeight_le (hk : IsCompact K) (hne : K.Nonempty) {r : ℝ} (hr : r < 1) (z : Sphere) :
    tubeHeight K z ≤ r ↔ ∃ p ∈ K, ∃ q ∈ Metric.closedBall p r, z = (q : Sphere) := by
  induction z using OnePoint.rec with
  | infty => simp [hr.not_ge]
  | coe q =>
    rw [tubeHeight_coe, min_le_iff, or_iff_right hr.not_ge]
    constructor
    · intro h
      obtain ⟨p, hp, nearest⟩ := hk.exists_infDist_eq_dist hne q
      exact ⟨p, hp, q, Metric.mem_closedBall.mpr (nearest ▸ h), rfl⟩
    · rintro ⟨p, hp, u, hu, eq⟩
      rw [OnePoint.coe_injective eq]
      exact (Metric.infDist_le_dist_of_mem hp).trans (Metric.mem_closedBall.mp hu)

theorem tubeHeight_lt (hk : IsCompact K) (hne : K.Nonempty) {r : ℝ} (hr : r ≤ 1) (z : Sphere) :
    tubeHeight K z < r ↔ ∃ p ∈ K, ∃ q ∈ Metric.ball p r, z = (q : Sphere) := by
  induction z using OnePoint.rec with
  | infty => simp [hr.not_gt]
  | coe q =>
    rw [tubeHeight_coe, min_lt_iff, or_iff_right hr.not_gt]
    constructor
    · intro h
      obtain ⟨p, hp, nearest⟩ := hk.exists_infDist_eq_dist hne q
      exact ⟨p, hp, q, Metric.mem_ball.mpr (nearest ▸ h), rfl⟩
    · rintro ⟨p, hp, u, hu, eq⟩
      rw [OnePoint.coe_injective eq]
      exact (Metric.infDist_le_dist_of_mem hp).trans_lt (Metric.mem_ball.mp hu)

end Db666.D2Plane

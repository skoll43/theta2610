import D2Capsule

/-!
# Interior of the band around a closed segment

For an interior point, first extend the ray from the left endpoint
slightly within the capsule. Contracting that point and its centre
together gives a ball whose radius bound is strict.
-/

open Set Metric Filter Topology

namespace Db666.D2Geometry

open D2Plane

theorem capsule_interior {r : ℝ} (hr : 0 < r) (p q z : Plane) :
    z ∈ interior (capsule p q r) ↔ ∃ a ∈ segment ℝ p q, z ∈ ball a r := by
  rw [← thick_segment, mem_interior_iff_mem_nhds]
  constructor
  · intro hz
    have near : Tendsto (fun t : ℝ => p + t • (z - p)) (𝓝 1) (𝓝 z) := by
      have cont : Continuous (fun t : ℝ => p + t • (z - p)) := by fun_prop
      simpa using cont.tendsto 1
    obtain ⟨u, hu, sub⟩ := exists_Ico_subset_of_mem_nhds (near hz) (exists_gt _)
    obtain ⟨t, ht, htu⟩ := exists_between hu
    obtain ⟨a, ha, inside⟩ := sub (show t ∈ Ico 1 u from ⟨ht.le, htu⟩)
    have pos := zero_lt_one.trans ht
    have scale := inv_lt_one_of_one_lt₀ ht
    have nonneg := (inv_pos.mpr pos).le
    refine ⟨p + t⁻¹ • (a - p), (convex_segment p q).add_smul_sub_mem
      (left_mem_segment ℝ p q) ha ⟨nonneg, scale.le⟩, ?_⟩
    rw [mem_ball]
    calc
      dist z (p + t⁻¹ • (a - p)) =
          dist (p + t⁻¹ • (p + t • (z - p) - p)) (p + t⁻¹ • (a - p)) := by
        rw [add_sub_cancel_left, inv_smul_smul₀ pos.ne', add_sub_cancel]
      _ = t⁻¹ * dist (p + t • (z - p)) a := by
        rw [dist_add_left, dist_smul₀, Real.norm_eq_abs, abs_of_nonneg nonneg, dist_sub_right]
      _ ≤ t⁻¹ * r := mul_le_mul_of_nonneg_left (mem_closedBall.mp inside) nonneg
      _ < r := mul_lt_of_lt_one_left hr scale
  · rintro ⟨a, ha, hz⟩
    exact mem_of_superset (isOpen_ball.mem_nhds hz)
      (fun _ h => ⟨a, ha, ball_subset_closedBall h⟩)

end Db666.D2Geometry

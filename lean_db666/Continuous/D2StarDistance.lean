import D2FiniteImage

/-!
# D2-01. Distance from a locally star-shaped set along a ray

Near the vertex p, a nearest point of the compact set lies in the
star-shaped neighbourhood. Scaling both points towards p provides an
upper bound at every earlier parameter on the ray.
-/

namespace Db666.D2Geometry

open D2Plane Set Metric Filter Topology

def LocalStar (K : Set Plane) (p : Plane) : Prop :=
  ∀ᶠ q in 𝓝 p, q ∈ K → ∀ a ∈ Icc (0 : ℝ) 1, p + a • (q - p) ∈ K

theorem LocalStar.increase {K : Set Plane} {p : Plane}
    (star : LocalStar K p) (hk : IsCompact K) (hp : p ∈ K) (d : Plane) :
    ∀ᶠ b in 𝓝 (0 : ℝ), p + b • d ∉ K → ∀ a ∈ Ico (0 : ℝ) b,
      infDist (p + a • d) K < infDist (p + b • d) K := by
  obtain ⟨ε, hε, localStar⟩ := Metric.mem_nhds_iff.mp star
  have near : Tendsto (fun b : ℝ => p + b • d) (𝓝 0) (𝓝 p) := by
    have cont : Continuous (fun b : ℝ => p + b • d) := by fun_prop
    simpa using cont.tendsto 0
  filter_upwards [Metric.tendsto_nhds.mp near _ (half_pos hε)] with b small outside a ha
  obtain ⟨q, hq, eq⟩ := hk.exists_infDist_eq_dist ⟨p, hp⟩ (p + b • d)
  have closest : dist (p + b • d) q ≤ dist (p + b • d) p := by
    rw [← eq]
    exact infDist_le_dist_of_mem hp
  have close : q ∈ ball p ε := by
    apply (dist_triangle q (p + b • d) p).trans_lt
    rw [dist_comm q]
    linarith
  have hb : 0 < b := ha.1.trans_lt ha.2
  have nonneg : 0 ≤ a / b := div_nonneg ha.1 hb.le
  have lt : a / b < 1 := (div_lt_one hb).mpr ha.2
  have inside := localStar close hq (a / b) ⟨nonneg, lt.le⟩
  have pos := (hk.isClosed.notMem_iff_infDist_pos ⟨p, hp⟩).mp outside
  calc
    infDist (p + a • d) K ≤ dist (p + a • d) (p + (a / b) • (q - p)) :=
      infDist_le_dist_of_mem inside
    _ = (a / b) * infDist (p + b • d) K := by
      have scale : a • d = (a / b) • (b • d) := by rw [smul_smul, div_mul_cancel₀ a hb.ne']
      rw [eq, dist_add_left, scale, dist_smul₀, Real.norm_eq_abs, abs_of_nonneg nonneg,
        ← dist_add_left p (b • d) (q - p), add_sub_cancel]
    _ < infDist (p + b • d) K := mul_lt_of_lt_one_left pos lt

end Db666.D2Geometry

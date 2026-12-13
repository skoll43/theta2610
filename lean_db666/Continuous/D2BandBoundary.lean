import D2Eight
import D2Tube

/-!
# Transporting a band boundary to the eight rectangle stretches

A single plane homeomorphism realizes both the open and closed bands
as images of concentric balls. After translation and scaling, the
inverse rectangle chart transports these two levels simultaneously.
This also determines the exterior disk and its common frontier.
-/

open Set

namespace Db666.D2Geometry

open D2Plane

private theorem band_image (H L : Plane ≃ₜ Plane) {U V : Set Plane}
    (matchSets : ∀ q, q ∈ U ↔ L q ∈ V) (z : Sphere) :
    (∃ q ∈ U, z = (H q : Sphere)) ↔
      (H.symm.trans L).onePointCongr z ∈ ((↑) : Plane → Sphere) '' V := by
  have eval (q : Plane) : (H.symm.trans L).onePointCongr (H q) = (L q : Sphere) := by
    rw [Homeomorph.onePointCongr_apply, OnePoint.map_some, Homeomorph.trans_apply,
      H.symm_apply_apply]
  constructor
  · rintro ⟨q, hq, rfl⟩
    exact ⟨L q, (matchSets q).mp hq, (eval q).symm⟩
  · rintro ⟨u, hu, eq⟩
    refine ⟨L.symm u, (matchSets _).mpr ?_, ?_⟩
    · rwa [L.apply_symm_apply]
    · apply (H.symm.trans L).onePointCongr.injective
      rw [eval, L.apply_symm_apply, eq]

variable {X : Type} [TopologicalSpace X] {h : X → ℝ} {r : ℝ} {p : Plane}

private theorem band_transport (φ : X ≃ₜ Sphere) (hr : 0 < r) (hr' : r < 1 / 2)
    (weak : ∀ x, h x ≤ r ↔ (height ∘ φ) x ≤ r)
    (strict : ∀ x, h x < r ↔ (height ∘ φ) x < r) :
    DiskPair h r ∧ Eight {x | h x ≤ r} {x | r ≤ h x}
      (fun i => φ ⁻¹' stretch r i) (fun i => φ.symm (breakPoint r i)) := by
  have lower : {x | h x ≤ r} = {x | (height ∘ φ) x ≤ r} := Set.ext weak
  have lowerOpen : {x | h x < r} = {x | (height ∘ φ) x < r} := Set.ext strict
  have upper : {x | r ≤ h x} = {x | r ≤ (height ∘ φ) x} := by
    ext x
    exact not_lt.symm.trans ((not_congr (strict x)).trans not_lt)
  have upperOpen : {x | r < h x} = {x | r < (height ∘ φ) x} := by
    ext x
    exact not_le.symm.trans ((not_congr (weak x)).trans not_le)
  have level : {x | h x = r} = {x | (height ∘ φ) x = r} := by
    ext x
    rw [mem_ofPred_eq, mem_ofPred_eq, le_antisymm_iff, le_antisymm_iff, weak x]
    exact and_congr Iff.rfl (Set.ext_iff.mp upper x)
  have disks := disk_pair φ r hr (by linarith)
  constructor
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [lower]
      exact disks.inset
    · rw [upper]
      exact disks.outset
    · rw [lower, lowerOpen]
      exact disks.interior_in
    · rw [upper, upperOpen]
      exact disks.interior_out
    · rw [lower, level]
      exact disks.frontier_in
    · rw [upper, level]
      exact disks.frontier_out
  · rw [lower, upper]
    exact eight_stretches φ r hr hr'

/-- Both levels are required for the same H. The resulting chart φ
identifies the eight boundary pieces and their seam points. -/
theorem band_boundary (ψ : X ≃ₜ Sphere) (H : Plane ≃ₜ Plane)
    (hr : 0 < r) (hr' : r < 1 / 2)
    (weak : ∀ x, h x ≤ r ↔ ∃ q ∈ Metric.closedBall p r, ψ x = (H q : Sphere))
    (strict : ∀ x, h x < r ↔ ∃ q ∈ Metric.ball p r, ψ x = (H q : Sphere)) :
    DiskPair h r ∧ ∃ φ : X ≃ₜ Sphere, Eight {x | h x ≤ r} {x | r ≤ h x}
      (fun i => φ ⁻¹' stretch r i) (fun i => φ.symm (breakPoint r i)) := by
  let L : Plane ≃ₜ Plane := (Homeomorph.subRight p).trans
    (Homeomorph.smulOfNeZero r⁻¹ (inv_ne_zero hr.ne'))
  have radius (q : Plane) : dist (L q) 0 = dist q p / r := by
    change dist (r⁻¹ • (q - p)) 0 = _
    rw [dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr),
      dist_eq_norm, div_eq_inv_mul]
  have closed (q : Plane) : q ∈ Metric.closedBall p r ↔ L q ∈ Metric.closedBall 0 1 := by
    rw [Metric.mem_closedBall, Metric.mem_closedBall, radius, div_le_iff₀ hr, one_mul]
  have opened (q : Plane) : q ∈ Metric.ball p r ↔ L q ∈ Metric.ball 0 1 := by
    rw [Metric.mem_ball, Metric.mem_ball, radius, div_lt_iff₀ hr, one_mul]
  obtain ⟨R, closedRect, openRect⟩ := rectangle r hr (by linarith)
  let φ := (ψ.trans (H.symm.trans L).onePointCongr).trans R.symm
  have chart (x : X) : R (φ x) = (H.symm.trans L).onePointCongr (ψ x) :=
    R.apply_symm_apply _
  have le (x : X) : h x ≤ r ↔ (height ∘ φ) x ≤ r := by
    change h x ≤ r ↔ φ x ∈ {z | height z ≤ r}
    rw [weak x, closedRect, mem_preimage, chart]
    exact band_image H L closed (ψ x)
  have lt (x : X) : h x < r ↔ (height ∘ φ) x < r := by
    change h x < r ↔ φ x ∈ {z | height z < r}
    rw [strict x, openRect, mem_preimage, chart]
    exact band_image H L opened (ψ x)
  obtain ⟨disks, eight⟩ := band_transport φ hr hr' le lt
  exact ⟨disks, φ, eight⟩

end Db666.D2Geometry

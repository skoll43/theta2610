import D2ClockAngle

/-!
# Moving a fan of four rays inside a small ball

The four curves use the same direction parameter at every given radius.
They therefore stay disjoint off their common centre. A strictly increasing
piecewise linear change of radius for each ray gives them a common initial
speed while keeping the original rays fixed outside the ball.
-/

open Set Filter Topology
open scoped unitInterval

namespace Db666.D2Geometry

open D2Plane

noncomputable section

private def fanRadius (δ m v s : ℝ) : ℝ :=
  min (s * v) (max (s * m) (2 * (s * v) - δ))

private theorem radius_cont (δ m v : ℝ) : Continuous (fanRadius δ m v) := by
  unfold fanRadius
  fun_prop

private theorem radius_strict {m v : ℝ} (δ : ℝ) (hm : 0 < m) (hv : 0 < v) :
    StrictMono (fanRadius δ m v) := by
  intro a b h
  have lt := mul_lt_mul_of_pos_right h hv
  exact min_lt_min lt (max_lt_max (mul_lt_mul_of_pos_right h hm)
    (sub_lt_sub_right (mul_lt_mul_of_pos_left lt zero_lt_two) δ))

private theorem radius_far {δ m v s : ℝ} (h : δ ≤ s * v) :
    fanRadius δ m v s = s * v := by
  exact min_eq_left (le_max_of_le_right (by linarith))

private theorem radius_near {δ m v s : ℝ} (hm : 0 < m) (hle : m ≤ v)
    (hs : 0 ≤ s) (small : s * v < δ / 2) : fanRadius δ m v s = s * m := by
  have low : 2 * (s * v) - δ ≤ s * m := le_trans (by linarith) (mul_nonneg hs hm.le)
  rw [fanRadius, max_eq_left low, min_eq_right (mul_le_mul_of_nonneg_left hle hs)]

/-- The direction is fixed on each side of the annulus [δ/2,δ]. -/
private def fanTime (δ r : ℝ) : I := projIcc 0 1 zero_le_one (2 * r / δ - 1)

private theorem time_cont (δ : ℝ) : Continuous (fanTime δ) :=
  continuous_projIcc.comp (((continuous_id.const_mul 2).div_const δ).sub continuous_const)

private theorem time_far {δ r : ℝ} (pos : 0 < δ) (h : δ ≤ r) : fanTime δ r = 1 := by
  apply projIcc_of_right_le
  rw [le_sub_iff_add_le, le_div_iff₀ pos]
  linarith

private theorem time_near {δ r : ℝ} (pos : 0 < δ) (h : r < δ / 2) : fanTime δ r = 0 := by
  apply projIcc_of_le_left
  rw [sub_nonpos, div_le_iff₀ pos]
  linarith

theorem fan_rays (v : Fin 4 → Plane) (ne : ∀ i, v i ≠ 0) (d : Fin 4 → I → Plane)
    (ct : ∀ i, Continuous (d i)) (unit : ∀ i t, ‖d i t‖ = 1)
    (inj : ∀ t, Function.Injective (fun i => d i t))
    (match_v : ∀ i, ‖v i‖ • d i 1 = v i) {δ : ℝ} (pos : 0 < δ) :
    ∃ f : Fin 4 → ℝ → Plane, (∀ i, Continuous (f i)) ∧ (∀ i, f i 0 = 0) ∧
      (∀ i j s t, 0 ≤ s → 0 ≤ t → f i s = f j t → s = t ∧ (s = 0 ∨ i = j)) ∧
      (∀ i s, 0 ≤ s → δ ≤ ‖s • v i‖ → f i s = s • v i) ∧
      (∀ i s, 0 ≤ s → ‖s • v i‖ < δ → ‖f i s‖ < δ) ∧
      ∃ m : ℝ, 0 < m ∧ ∀ i, ∀ᶠ s in 𝓝 (0 : ℝ), 0 ≤ s → f i s = s • (m • d i 0) := by
  obtain ⟨k, least⟩ := Finite.exists_min (fun i => ‖v i‖)
  let m := ‖v k‖
  have hm : 0 < m := norm_pos_iff.mpr (ne k)
  let ρ (i : Fin 4) := fanRadius δ m ‖v i‖
  let f (i : Fin 4) (s : ℝ) := ρ i s • d i (fanTime δ (ρ i s))
  have strict (i : Fin 4) : StrictMono (ρ i) :=
    radius_strict δ hm (norm_pos_iff.mpr (ne i))
  have zero (i : Fin 4) : ρ i 0 = 0 := by
    simp [ρ, fanRadius, max_eq_left (neg_nonpos.mpr pos.le)]
  have size (i : Fin 4) {s : ℝ} (hs : 0 ≤ s) : ‖f i s‖ = ρ i s := by
    have nonneg : 0 ≤ ρ i s := (zero i).symm.trans_le ((strict i).monotone hs)
    unfold f
    rw [norm_smul, Real.norm_of_nonneg nonneg, unit, mul_one]
  refine ⟨f, ?_, ?_, ?_, ?_, ?_, m, hm, ?_⟩
  · intro i
    have hρ : Continuous (ρ i) := radius_cont ..
    exact hρ.smul ((ct i).comp ((time_cont δ).comp hρ))
  · intro i
    unfold f
    rw [zero, zero_smul]
  · intro i j s t hs ht eq
    have same := congrArg norm eq
    rw [size i hs, size j ht] at same
    by_cases h : ρ i s = 0
    · have s₀ := (strict i).injective (h.trans (zero i).symm)
      have t₀ := (strict j).injective (same.symm.trans (h.trans (zero j).symm))
      exact ⟨s₀.trans t₀.symm, .inl s₀⟩
    · unfold f at eq
      rw [← same, smul_right_inj h] at eq
      have ij : i = j := inj _ eq
      subst j
      exact ⟨(strict i).injective same, .inr rfl⟩
  · intro i s hs h
    rw [norm_smul, Real.norm_of_nonneg hs] at h
    have flat : ρ i s = s * ‖v i‖ := radius_far h
    unfold f
    rw [flat, time_far pos h, mul_smul, match_v]
  · intro i s hs h
    rw [norm_smul, Real.norm_of_nonneg hs] at h
    rw [size i hs]
    exact lt_of_le_of_lt (min_le_left ..) h
  · intro i
    have small : ∀ᶠ s in 𝓝 (0 : ℝ), s * ‖v i‖ < δ / 2 :=
      ((continuous_id.mul_const ‖v i‖).tendsto 0).eventually_lt_const (by simpa using half_pos pos)
    filter_upwards [small] with s h hs
    have inner : ρ i s < δ / 2 := lt_of_le_of_lt (min_le_left ..) h
    have linear : ρ i s = s * m := radius_near hm (least i) hs h
    unfold f
    rw [time_near pos inner, linear, mul_smul]

end
end Db666.D2Geometry

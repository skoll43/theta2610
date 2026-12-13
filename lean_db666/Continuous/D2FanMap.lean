import D2FanRays
import D2FanSpin

/-!
# Straightening four clockwise rays

The four ray parametrizations agree at the origin. Extend them by the
identity elsewhere. The injectivity assertion concerns the four rays
and the entire exterior, and continuity is asserted along each ray.
-/

open Set Filter Topology
open scoped unitInterval

namespace Db666.D2Geometry

open D2Plane

private theorem same_ray {v : Fin 4 → Plane} (ne : ∀ i, v i ≠ 0)
    {d : Fin 4 → I → Plane} (inj : Function.Injective (fun i => d i 1))
    (match_v : ∀ i, ‖v i‖ • d i 1 = v i) {i j : Fin 4} {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t)
    (eq : s • v i = t • v j) : s = t ∧ (s = 0 ∨ i = j) := by
  have size : s * ‖v i‖ = t * ‖v j‖ := by
    simpa only [norm_smul, Real.norm_of_nonneg hs, Real.norm_of_nonneg ht] using congrArg norm eq
  by_cases zero : s = 0
  · rw [zero, zero_mul] at size
    have tz := (mul_eq_zero_iff_right (norm_ne_zero_iff.mpr (ne j))).mp size.symm
    exact ⟨zero.trans tz.symm, .inl zero⟩
  have ij : i = j := by
    apply inj
    apply smul_right_injective Plane (mul_ne_zero zero (norm_ne_zero_iff.mpr (ne i)))
    calc
      (s * ‖v i‖) • d i 1 = s • v i := by rw [mul_smul, match_v]
      _ = t • v j := eq
      _ = (s * ‖v i‖) • d j 1 := by rw [size, mul_smul, match_v]
  subst j
  exact ⟨mul_right_cancel₀ (norm_ne_zero_iff.mpr (ne i)) size, .inr rfl⟩

theorem fan_map (v : Fin 4 → Plane) (ne : ∀ i, v i ≠ 0)
    (order : ∀ i j k, i < j → j < k → CycleCW (v i) (v j) (v k)) {δ : ℝ} (pos : 0 < δ) :
    ∃ H : Plane → Plane, H 0 = 0 ∧ (∀ x, δ ≤ ‖x‖ → H x = x) ∧
      (∀ x, ‖x‖ < δ → ‖H x‖ < δ) ∧
      InjOn H {x | δ ≤ ‖x‖ ∨ ∃ i, ∃ s : ℝ, 0 ≤ s ∧ x = s • v i} ∧
      (∀ i, ContinuousOn (fun s : ℝ => H (s • v i)) (Ici 0)) ∧
      ∃ w : Fin 4 → Plane, w 2 = -w 0 ∧ w 3 = -w 1 ∧
        ∀ i, ∀ᶠ s in 𝓝 (0 : ℝ), 0 ≤ s → H (s • v i) = s • w i := by
  obtain ⟨d, ct, unit, inj, match_v, opp₂, opp₃⟩ := fan_spin v ne order
  obtain ⟨f, cont, start, unique, fixed, small, m, _, near⟩ :=
    fan_rays v ne d ct unit inj match_v pos
  have value (x : Plane) : ∃ y : Plane, (δ ≤ ‖x‖ → y = x) ∧ (‖x‖ < δ → ‖y‖ < δ) ∧
      ∀ i, ∀ s : ℝ, 0 ≤ s → x = s • v i → y = f i s := by
    by_cases ray : ∃ i, ∃ s : ℝ, 0 ≤ s ∧ x = s • v i
    · obtain ⟨i, s, hs, rfl⟩ := ray
      refine ⟨f i s, fixed i s hs, small i s hs, fun j t ht eq => ?_⟩
      obtain ⟨rfl, zero | rfl⟩ := same_ray ne (inj 1) match_v hs ht eq
      · rw [zero, start, start]
      · rfl
    · exact ⟨x, fun _ => rfl, id, fun i s hs eq => (ray ⟨i, s, hs, eq⟩).elim⟩
  choose H outside inside act using value
  have along (i) (s : ℝ) (hs : 0 ≤ s) : H (s • v i) = f i s := act _ i s hs rfl
  have exterior (x : Plane) : δ ≤ ‖H x‖ ↔ δ ≤ ‖x‖ :=
    ⟨fun h => le_of_not_gt fun lt => h.not_gt (inside x lt), fun h => by rwa [outside x h]⟩
  refine ⟨H, ?_, outside, inside, ?_, ?_, fun i => m • d i 0, ?_, ?_, ?_⟩
  · simpa only [zero_smul, start] using along 0 0 le_rfl
  · intro x hx y hy eq
    have iff : δ ≤ ‖x‖ ↔ δ ≤ ‖y‖ := by rw [← exterior, ← exterior y, eq]
    by_cases far : δ ≤ ‖x‖
    · rwa [outside x far, outside y (iff.mp far)] at eq
    obtain ⟨i, s, hs, rfl⟩ := Or.resolve_left hx far
    obtain ⟨j, t, ht, rfl⟩ := Or.resolve_left hy (mt iff.mpr far)
    rw [along i s hs, along j t ht] at eq
    obtain ⟨rfl, zero | rfl⟩ := unique i j s t hs ht eq
    · rw [zero, zero_smul, zero_smul]
    · rfl
  · exact fun i => (cont i).continuousOn.congr fun s hs => along i s hs
  · simp only [opp₂, smul_neg]
  · simp only [opp₃, smul_neg]
  · intro i
    filter_upwards [near i] with s germ hs
    exact (along i s hs).trans (germ hs)

end Db666.D2Geometry

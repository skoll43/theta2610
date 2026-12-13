import D2FiniteImage

/-!
# Radial expansion from a convex body to the union of two bodies

The two arguments a and b are gauge values at the same point. The
multiplier sends the first unit sublevel onto the union along each ray,
and becomes one outside the enlarged second sublevel.
-/

namespace Db666.D2Geometry

open D2Plane Set

noncomputable def factor (ε a b : ℝ) : ℝ :=
  max 1 (min (a / b) ((1 + ε) / (b + ε * (b / a))))

theorem factor_one_le (ε a b : ℝ) : 1 ≤ factor ε a b := le_max_left ..

theorem factor_bound {ε a b M : ℝ} (hb : 0 < b) (hm : 1 ≤ M) (hle : a ≤ M * b) :
    factor ε a b ≤ M :=
  max_le hm ((min_le_left _ _).trans ((div_le_iff₀ hb).mpr hle))

theorem factor_fixed {ε a b : ℝ} (he : 0 < ε) (ha : 0 < a) (hb : 1 + ε ≤ b) :
    factor ε a b = 1 := by
  have pos : 0 < b := (add_pos zero_lt_one he).trans_le hb
  apply max_eq_left
  apply (min_le_right _ _).trans
  exact (div_le_one (by positivity)).mpr (hb.trans (le_add_of_nonneg_right (by positivity)))

/-- All three functions in the maximum and minimum are strictly increasing
after multiplication by the radial parameter. -/
theorem factor_strict {ε a b : ℝ} (he : 0 < ε) (ha : 0 < a) (hb : 0 < b) :
    StrictMonoOn (fun t : ℝ => t * factor ε (t * a) (t * b)) (Ioi 0) := by
  have expand (t : ℝ) (ht : 0 < t) :
      t * factor ε (t * a) (t * b) =
        max t (min (t * (a / b)) (t * (1 + ε) / (t * b + ε * (b / a)))) := by
    rw [factor, mul_max_of_nonneg _ _ ht.le, mul_one, mul_min_of_nonneg _ _ ht.le,
      mul_div_mul_left _ _ ht.ne', mul_div_mul_left _ _ ht.ne', mul_div_assoc t (1 + ε)]
  intro s hs t ht st
  change 0 < s at hs
  change 0 < t at ht
  dsimp only
  rw [expand s hs, expand t ht]
  refine max_lt_max st (min_lt_min (mul_lt_mul_of_pos_right st (div_pos ha hb)) ?_)
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  have gap := mul_pos (sub_pos.mpr st) (show 0 < (1 + ε) * (ε * (b / a)) by positivity)
  linarith only [gap]

theorem factor_mem {ε a b : ℝ} (he : 0 < ε) (ha : 0 < a) (hb : 0 < b) :
    factor ε a b * a ≤ 1 ∨ factor ε a b * b ≤ 1 ↔ a ≤ 1 := by
  constructor
  · rintro (first | second)
    · exact (le_mul_of_one_le_left ha.le (factor_one_le _ _ _)).trans first
    · by_contra! big
      have first : 1 / b < a / b := div_lt_div_of_pos_right big hb
      have other : 1 / b < (1 + ε) / (b + ε * (b / a)) := by
        rw [div_lt_div_iff₀ hb (by positivity), one_mul, add_mul, one_mul]
        exact add_lt_add_right (mul_lt_mul_of_pos_left (div_lt_self hb big) he) _
      exact ((div_lt_iff₀ hb).mp ((lt_min first other).trans_le (le_max_right _ _))).not_ge second
  · intro small
    rcases le_total a b with ab | ba
    · left
      have fixed : factor ε a b = 1 :=
        max_eq_left ((min_le_left _ _).trans ((div_le_one hb).mpr ab))
      rwa [fixed, one_mul]
    · right
      have bound : factor ε a b ≤ a / b :=
        factor_bound hb ((one_le_div hb).mpr ba) (by rw [div_mul_cancel₀ _ hb.ne'])
      exact ((le_div_iff₀ hb).mp bound).trans small

theorem factor_continuousAt {ε a b : ℝ} (he : 0 < ε) (ha : 0 < a) (hb : 0 < b) :
    ContinuousAt (fun z : Plane => factor ε z.1 z.2) (a, b) := by
  have left := continuous_fst.tendsto ((a, b) : Plane)
  have right := continuous_snd.tendsto ((a, b) : Plane)
  have den := right.add (tendsto_const_nhds.mul (right.div left ha.ne') (a := ε))
  exact tendsto_const_nhds.max ((left.div right hb.ne').min
    (tendsto_const_nhds.div den (show b + ε * (b / a) ≠ 0 by positivity)))

end Db666.D2Geometry

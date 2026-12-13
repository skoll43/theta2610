import D2ClockAngle

/-!
# A deformation of four clockwise rays

Cut the circle at the first direction and lift all four angles into
one half-open interval. Interpolate the angles from quarter turns to
the given directions. Strict order is preserved at every intermediate
time, and the two pairs of starting directions are antipodal.
-/

open Set Real
open scoped unitInterval

namespace Db666.D2Geometry

open D2Plane

theorem onClock_add_pi (r t : ℝ) : onClock r (t + π) = -onClock r t := by
  let u (x : ℝ) : Plane := (cos (π - x), sin (π - x))
  have opp : u (t + π) = -u t := by
    simp only [u, sub_add_eq_sub_sub, cos_sub_pi, sin_sub_pi, Prod.neg_mk]
  change (r / ‖u (t + π)‖) • u (t + π) = -((r / ‖u t‖) • u t)
  rw [opp, norm_neg, smul_neg]

theorem onClock_inj {r : ℝ} (hr : 0 < r) (a : ℝ) :
    InjOn (onClock r) (Ico a (a + 2 * π)) := by
  have reduce (t : ℝ) : clock (onClock r t) = toIcoMod two_pi_pos 0 t := by
    have per : Function.Periodic (onClock r) (2 * π) := onClock_add r
    have same : onClock r (toIcoMod two_pi_pos 0 t) = onClock r t := by
      unfold toIcoMod
      exact per.sub_zsmul_eq _
    rw [← same]
    exact clock_onClock hr (by simpa using toIcoMod_mem_Ico two_pi_pos 0 t)
  intro x hx y hy eq
  have h := congrArg (toIcoMod two_pi_pos a) (congrArg clock eq)
  rwa [reduce, reduce, toIcoMod_toIcoMod, toIcoMod_toIcoMod, (toIcoMod_eq_self _).mpr hx,
    (toIcoMod_eq_self _).mpr hy] at h

private theorem fan_parameters (v : Fin 4 → Plane) (ne : ∀ i, v i ≠ 0)
    (order : ∀ i j k, i < j → j < k → CycleCW (v i) (v j) (v k)) :
    ∃ (a : ℝ) (u : Fin 4 → ℝ), StrictMono u ∧
      ∀ i, u i ∈ Ico a (a + 2 * π) ∧ ‖v i‖ • onClock 1 (u i) = v i := by
  let a := clock (v 0)
  let u (i : Fin 4) := if clock (v i) < a then clock (v i) + 2 * π else clock (v i)
  have range (i : Fin 4) : u i ∈ Ico a (a + 2 * π) := by
    have ha : a ∈ Ico 0 (2 * π) := clock_range _
    obtain ⟨lo, hi⟩ := clock_range (v i)
    unfold u
    split <;> constructor <;> linarith [ha.1, ha.2]
  have atZero : u 0 = a := by simp [u, a]
  have pair {i j : Fin 4} (hi : 0 < i) (hij : i < j) : a < u i ∧ u i < u j := by
    have turn := (cycle_clock (ne 0) (ne i) (ne j)).mp (order 0 i j hi hij)
    obtain ⟨lo, top⟩ := clock_range (v 0)
    obtain ⟨li, ti⟩ := clock_range (v i)
    obtain ⟨lj, tj⟩ := clock_range (v j)
    unfold u a
    grind
  refine ⟨a, u, ?_, fun i => ⟨range i, ?_⟩⟩
  · intro i j lt
    rcases (Fin.zero_le i).eq_or_lt with eq | hi
    · subst i
      rw [atZero]
      have first := (pair (i := 1) (j := 2) (by decide) (by decide)).1
      by_cases one : j = 1
      · exact one.symm ▸ first
      · exact first.trans (pair (i := 1) (j := j) (by decide) (by omega)).2
    · exact (pair hi lt).2
  · have eq : ‖v i‖ • onClock 1 (u i) = onClock ‖v i‖ (u i) := by
      unfold onClock
      rw [← mul_smul, ← mul_div_assoc, mul_one]
    rw [eq]
    have back := onClock_clock (norm_pos_iff.mpr (ne i)) rfl
    unfold u
    split
    · rw [onClock_add, back]
    · exact back

theorem fan_spin (v : Fin 4 → Plane) (ne : ∀ i, v i ≠ 0)
    (order : ∀ i j k, i < j → j < k → CycleCW (v i) (v j) (v k)) :
    ∃ d : Fin 4 → I → Plane, (∀ i, Continuous (d i)) ∧ (∀ i t, ‖d i t‖ = 1) ∧
      (∀ t, Function.Injective (fun i => d i t)) ∧
      (∀ i, ‖v i‖ • d i 1 = v i) ∧ d 2 0 = -d 0 0 ∧ d 3 0 = -d 1 0 := by
  obtain ⟨a, u, ordered, targets⟩ := fan_parameters v ne order
  let q (i : Fin 4) := a + (i.val : ℝ) * (π / 2)
  have quarters : StrictMono q := fun _ _ lt =>
    add_lt_add_right (mul_lt_mul_of_pos_right (Nat.cast_lt.mpr (Fin.lt_def.mp lt))
      pi_div_two_pos) a
  have range (i : Fin 4) : q i ∈ Ico a (a + 2 * π) := by
    have hi : (i.val : ℝ) < 4 := by exact_mod_cast i.isLt
    refine ⟨le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) pi_div_two_pos.le), ?_⟩
    apply add_lt_add_right
    linarith [mul_lt_mul_of_pos_right hi pi_div_two_pos]
  let angle (t : I) (i : Fin 4) := (1 - (t : ℝ)) * q i + (t : ℝ) * u i
  have inside (t : I) (i : Fin 4) : angle t i ∈ Ico a (a + 2 * π) :=
    convex_Ico a _ (range i) (targets i).1 (unitInterval.one_sub_nonneg t)
      (unitInterval.nonneg t) (sub_add_cancel _ _)
  have strict (t : I) : StrictMono (angle t) := by
    intro i j hij
    rcases (unitInterval.nonneg t).eq_or_lt with zero | pos
    · simp [angle, ← zero, quarters hij]
    · exact add_lt_add_of_le_of_lt
        (mul_le_mul_of_nonneg_left (quarters hij).le (unitInterval.one_sub_nonneg t))
        (mul_lt_mul_of_pos_left (ordered hij) pos)
  refine ⟨fun i t => onClock 1 (angle t i), ?_, fun _ _ => onClock_norm zero_lt_one _,
    ?_, ?_, ?_, ?_⟩
  · intro i
    exact (onClock_continuous 1).comp (show Continuous (fun t => angle t i) by
      unfold angle
      fun_prop)
  · intro t i j eq
    exact (strict t).injective (onClock_inj zero_lt_one a (inside t i) (inside t j) eq)
  · intro i
    simpa [angle] using (targets i).2
  · have half : q 2 = q 0 + π := by norm_num [q]; ring
    simp [angle, half, onClock_add_pi]
  · have half : q 3 = q 1 + π := by norm_num [q]; ring
    simp [angle, half, onClock_add_pi]

end Db666.D2Geometry

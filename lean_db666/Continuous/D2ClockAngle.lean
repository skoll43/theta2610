import D2BandChart
import D2PlaneZ
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-!
# Clockwise parametrization of the norm sphere

Start on the negative horizontal axis and turn clockwise. The principal
parameter belongs to the half-open interval [0, 2π). Normalization uses
the plane's maximum norm, so a complete turn runs around a square.
-/

open Set Real

namespace Db666.D2Geometry

open D2Plane

noncomputable def clock (p : Plane) : ℝ := π - (planeZ p).arg

theorem clock_range (p : Plane) : clock p ∈ Ico 0 (2 * π) := by
  unfold clock
  exact ⟨sub_nonneg.mpr (Complex.arg_le_pi _), by linarith [Complex.neg_pi_lt_arg (planeZ p)]⟩

private noncomputable def direction (t : ℝ) : Plane := (cos (π - t), sin (π - t))

private theorem direction_pos (t : ℝ) : 0 < ‖direction t‖ := by
  apply norm_pos_iff.mpr
  intro zero
  have eq : (direction t).1 ^ 2 + (direction t).2 ^ 2 = 1 := cos_sq_add_sin_sq _
  simp [zero] at eq

noncomputable def onClock (r t : ℝ) : Plane := (r / ‖direction t‖) • direction t

theorem onClock_continuous (r : ℝ) : Continuous (onClock r) := by
  have cont : Continuous direction := by unfold direction; fun_prop
  exact (continuous_const.div cont.norm (fun t => (direction_pos t).ne')).smul cont

theorem onClock_norm {r : ℝ} (hr : 0 < r) (t : ℝ) : ‖onClock r t‖ = r := by
  have pos := direction_pos t
  rw [onClock, norm_smul, Real.norm_of_nonneg (div_pos hr pos).le, div_mul_cancel₀ _ pos.ne']

theorem onClock_clock {r : ℝ} {p : Plane} (_hr : 0 < r) (hp : ‖p‖ = r) :
    onClock r (clock p) = p := by
  have polar : ‖planeZ p‖ • direction (clock p) = p := by
    rw [direction, clock, sub_sub_cancel]
    exact Prod.ext (Complex.norm_mul_cos_arg _) (Complex.norm_mul_sin_arg _)
  have size : r / ‖direction (clock p)‖ = ‖planeZ p‖ := by
    rw [eq_comm, eq_div_iff (direction_pos _).ne']
    simpa only [norm_smul, Real.norm_of_nonneg (norm_nonneg _)] using
      (congrArg norm polar).trans hp
  rw [onClock, size, polar]

theorem clock_onClock {r t : ℝ} (hr : 0 < r) (ht : t ∈ Ico 0 (2 * π)) :
    clock (onClock r t) = t := by
  have angle : π - t ∈ Ioc (-π) π := by constructor <;> linarith [ht.1, ht.2]
  have polar : planeZ (onClock r t) = ((r / ‖direction t‖ : ℝ) : ℂ) *
      (Complex.cos ↑(π - t) + Complex.sin ↑(π - t) * Complex.I) := by
    rw [← Complex.ofReal_cos, ← Complex.ofReal_sin]
    apply Complex.ext <;>
      simp only [planeZ, onClock, direction, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
        Complex.re_ofReal_mul, Complex.im_ofReal_mul, Complex.add_re, Complex.add_im,
        Complex.mul_I_re, Complex.mul_I_im, Complex.ofReal_re, Complex.ofReal_im,
        neg_zero, add_zero, zero_add]
  rw [clock, polar, Complex.arg_mul_cos_add_sin_mul_I (div_pos hr (direction_pos _)) angle,
    sub_sub_cancel]

theorem onClock_add (r t : ℝ) : onClock r (t + 2 * π) = onClock r t := by
  simp only [onClock, direction, sub_add_eq_sub_sub, cos_sub_two_pi, sin_sub_two_pi]

theorem det_clock (p q : Plane) :
    det p q = ‖planeZ p‖ * ‖planeZ q‖ * sin (clock p - clock q) := by
  rw [clock, clock, sub_sub_sub_cancel_left, sin_sub]
  change (planeZ p).re * (planeZ q).im - (planeZ p).im * (planeZ q).re = _
  rw [← Complex.norm_mul_cos_arg, ← Complex.norm_mul_sin_arg,
    ← Complex.norm_mul_sin_arg, ← Complex.norm_mul_cos_arg]
  ring

private theorem negative_sine {x : ℝ} (lo : -(2 * π) < x) (hi : x < 2 * π) :
    sin x < 0 ↔ (-π < x ∧ x < 0) ∨ π < x := by
  constructor
  · intro neg
    rcases lt_or_ge π x with gt | le
    · exact .inr gt
    refine .inl ⟨lt_of_not_ge fun h => ?_,
      lt_of_not_ge fun h => neg.not_ge (sin_nonneg_of_nonneg_of_le_pi h le)⟩
    rw [← sin_add_two_pi] at neg
    exact neg.not_ge (sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith))
  · rintro (⟨l, h⟩ | h)
    · exact sin_neg_of_neg_of_neg_pi_lt h l
    rw [← sin_sub_two_pi]
    exact sin_neg_of_neg_of_neg_pi_lt (by linarith) (by linarith)

private theorem complex_size {p : Plane} (hp : p ≠ 0) : 0 < ‖planeZ p‖ := by
  apply norm_pos_iff.mpr
  intro h
  exact hp (Prod.ext (congrArg Complex.re h) (congrArg Complex.im h))

private theorem clockwise_pair {p q : Plane} (hp : p ≠ 0) (hq : q ≠ 0) :
    det p q < 0 ↔ (-π < clock p - clock q ∧ clock p - clock q < 0) ∨ π < clock p - clock q := by
  have pos := mul_pos (complex_size hp) (complex_size hq)
  obtain ⟨p₀, p₁⟩ := clock_range p
  obtain ⟨q₀, q₁⟩ := clock_range q
  rw [det_clock, ← mul_zero (‖planeZ p‖ * ‖planeZ q‖), mul_lt_mul_iff_right₀ pos]
  rw [mul_zero]
  exact negative_sine (by linarith) (by linarith)

theorem cycle_clock {p q z : Plane} (hp : p ≠ 0) (hq : q ≠ 0) (hz : z ≠ 0) :
    CycleCW p q z ↔ (clock p < clock q ∧ clock q < clock z) ∨
      (clock q < clock z ∧ clock z < clock p) ∨ (clock z < clock p ∧ clock p < clock q) := by
  rw [CycleCW, clockwise_pair hp hq, clockwise_pair hq hz, clockwise_pair hz hp]
  obtain ⟨p₀, p₁⟩ := clock_range p
  obtain ⟨q₀, q₁⟩ := clock_range q
  obtain ⟨z₀, z₁⟩ := clock_range z
  grind

end Db666.D2Geometry

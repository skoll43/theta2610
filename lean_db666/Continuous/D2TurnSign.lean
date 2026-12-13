import D2PlaneZ

/-!
The three ratios of successive directions to the opposite incoming
directions multiply to −1. The sum of their principal arguments cannot
lie strictly between −π and π. Its sign reads the clockwise cyclic order.
-/

namespace Db666.D2Geometry

open D2Plane Real

variable {p q r : Plane}

private theorem arg_pos {z : ℂ} (hz : z ∈ Complex.slitPlane) :
    0 < z.arg ↔ 0 < z.im := by
  constructor
  · intro h
    refine (Complex.arg_nonneg_iff.mp h.le).lt_of_ne fun eq => h.ne' ?_
    have pos := (Complex.mem_slitPlane_iff.mp hz).resolve_right (not_not.mpr eq.symm)
    exact Complex.arg_eq_zero_iff.mpr ⟨pos.le, eq.symm⟩
  · intro h
    exact (Complex.arg_nonneg_iff.mpr h.le).lt_of_ne fun eq =>
      h.ne' (Complex.arg_eq_zero_iff.mp eq.symm).2

theorem turn_pos_iff (hp : planeZ p ≠ 0)
    (a : planeZ q / (-planeZ p) ∈ Complex.slitPlane) :
    0 < (planeZ q / (-planeZ p)).arg ↔ det p q < 0 := by
  rw [arg_pos a, Complex.div_im, ← sub_div, Complex.normSq_neg,
    div_pos_iff_of_pos_right (Complex.normSq_pos.mpr hp)]
  simp only [Complex.neg_re, Complex.neg_im, planeZ, det]
  constructor <;> intro h <;> linarith

/-- The logarithm of the product forces a gap around zero. This argument
uses only nonvanishing, even if one of the ratios lies on the branch cut. -/
theorem turnSum_gap (hp : planeZ p ≠ 0) (hq : planeZ q ≠ 0) (hr : planeZ r ≠ 0) :
    turnSum p q r ≤ -π ∨ π ≤ turnSum p q r := by
  let z := Complex.log (planeZ q / (-planeZ p)) + Complex.log (planeZ r / (-planeZ q)) +
    Complex.log (planeZ p / (-planeZ r))
  have exp : Complex.exp z = -1 := by
    unfold z
    rw [Complex.exp_add, Complex.exp_add,
      Complex.exp_log (div_ne_zero hq (neg_ne_zero.mpr hp)),
      Complex.exp_log (div_ne_zero hr (neg_ne_zero.mpr hq)),
      Complex.exp_log (div_ne_zero hp (neg_ne_zero.mpr hr))]
    field_simp
  have im : z.im = turnSum p q r := by simp only [z, Complex.add_im, Complex.log_im, turnSum]
  rw [← im]
  rcases le_or_gt z.im (-π) with low | high
  · exact .inl low
  refine .inr (le_of_not_gt fun small => ?_)
  have eq := Complex.log_exp high small.le
  rw [exp, Complex.log_neg_one] at eq
  have same := congrArg Complex.im eq
  rw [Complex.mul_I_im, Complex.ofReal_re] at same
  exact small.ne' same

private theorem majority {x y z : ℝ}
    (hx : -π < x ∧ x < π) (hy : -π < y ∧ y < π) (hz : -π < z ∧ z < π)
    (gap : x + y + z ≤ -π ∨ π ≤ x + y + z) :
    0 < x + y + z ↔ (0 < x ∧ 0 < y) ∨ (0 < y ∧ 0 < z) ∨ (0 < z ∧ 0 < x) := by
  constructor
  · intro pos
    have le := gap.resolve_left (not_le.mpr ((neg_neg_of_pos pi_pos).trans pos))
    rcases lt_or_ge 0 x with xp | xn
    · rcases lt_or_ge 0 y with yp | yn
      · exact .inl ⟨xp, yp⟩
      · exact .inr (.inr ⟨by linarith [hx.2], xp⟩)
    · exact .inr (.inl ⟨by linarith [hz.2], by linarith [hy.2]⟩)
  · intro h
    refine pi_pos.trans_le (gap.resolve_left (not_le.mpr ?_))
    rcases h with ⟨x, y⟩ | ⟨y, z⟩ | ⟨z, x⟩ <;> linarith [hx.1, hy.1, hz.1]

theorem turnSum_pos_iff (hp : planeZ p ≠ 0) (hq : planeZ q ≠ 0) (hr : planeZ r ≠ 0)
    (a : planeZ q / (-planeZ p) ∈ Complex.slitPlane)
    (b : planeZ r / (-planeZ q) ∈ Complex.slitPlane)
    (c : planeZ p / (-planeZ r) ∈ Complex.slitPlane) :
    0 < turnSum p q r ↔ CycleCW p q r := by
  have range {z : ℂ} (h : z ∈ Complex.slitPlane) : -π < z.arg ∧ z.arg < π :=
    ⟨Complex.neg_pi_lt_arg _, (Complex.arg_le_pi _).lt_of_ne (Complex.slitPlane_arg_ne_pi h)⟩
  rw [CycleCW, ← turn_pos_iff hp a, ← turn_pos_iff hq b, ← turn_pos_iff hr c]
  exact majority (range a) (range b) (range c) (turnSum_gap hp hq hr)

end Db666.D2Geometry

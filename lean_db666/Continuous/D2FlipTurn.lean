import D2TripodGerm

/-!
# Symmetries of the tripod turn

Reversing the cyclic order swaps the ends of every secant. The product
retraces its original path with a minus sign. Subtracting the terminal
logarithm from the reversed lift restores the initial value zero.
-/

open scoped unitInterval

namespace Db666.D2Geometry.Tripod

open D2Plane

variable {f g h : I → Plane}

private noncomputable def lifted (a : Tripod f g h) : C(I, ℂ) :=
  Complex.isCoveringMap_exp.liftPath a.product 0 a.base

private theorem exp_lifted (a : Tripod f g h) (t : I) :
    Complex.exp (a.lifted t) = (a.product t).val :=
  congrArg Subtype.val (congrFun
    (Complex.isCoveringMap_exp.liftPath_lifts a.product 0 a.base) t)

private theorem lifted_zero (a : Tripod f g h) : a.lifted 0 = 0 :=
  ((Complex.isCoveringMap_exp.eq_liftPath_iff a.base).mp rfl).2.2

private theorem turn_of_log (a : Tripod f g h) {L : I → ℂ} (cont : Continuous L)
    (exp : ∀ t, Complex.exp (L t) = (a.product t).val) (start : L 0 = 0) :
    a.turn = (L 1).im := by
  have lift : L = ⇑(Complex.isCoveringMap_exp.liftPath a.product 0 a.base) :=
    (Complex.isCoveringMap_exp.eq_liftPath_iff a.base).mpr
      ⟨cont, funext fun t => Subtype.ext (exp t), start⟩
  rw [turn, ← lift]

private theorem flip_diff (p q : Plane) : planeZ (p - q) = -planeZ (q - p) := by
  rw [← neg_sub q p]
  apply Complex.ext <;> rfl

private theorem swap_product (a : Tripod f g h) (b : Tripod f h g) (t : I) :
    (b.product t).val = -(a.product (unitInterval.symm t)).val := by
  let s := unitInterval.symm t
  change secant f h t * secant h g t * secant g f t =
    -(secant f g s * secant g h s * secant h f s)
  simp only [s, secant, unitInterval.symm_symm]
  rw [flip_diff (h t) (f s), flip_diff (g t) (h s), flip_diff (f t) (g s)]
  ring

theorem swap_turn (a : Tripod f g h) (b : Tripod f h g) : b.turn = -a.turn := by
  let L := fun t => a.lifted (unitInterval.symm t) - a.lifted 1
  have cont : Continuous L :=
    (a.lifted.continuous.comp unitInterval.continuous_symm).sub continuous_const
  have exp (t : I) : Complex.exp (L t) = (b.product t).val := by
    rw [show L t = _ from rfl, Complex.exp_sub, a.exp_lifted, a.exp_lifted,
      a.product_end, div_neg, div_one, a.swap_product b]
  rw [b.turn_of_log cont exp (by simp [L])]
  change (L 1).im = -(a.lifted 1).im
  simp [L, a.lifted_zero]

theorem turn_ne_zero (a : Tripod f g h) : a.turn ≠ 0 := by
  intro hz
  change (a.lifted 1).im = 0 at hz
  have eq := congrArg Complex.re ((a.exp_lifted 1).trans a.product_end)
  rw [Complex.exp_re, hz, Real.cos_zero, mul_one, Complex.neg_re, Complex.one_re] at eq
  linarith [Real.exp_pos (a.lifted 1).re]

theorem rotate_turn (a : Tripod f g h) (b : Tripod g h f) : b.turn = a.turn := by
  refine b.turn_of_log a.lifted.continuous (fun t => ?_) a.lifted_zero
  refine (a.exp_lifted t).trans ?_
  change secant f g t * secant g h t * secant h f t =
    secant g h t * secant h f t * secant f g t
  ring

end Db666.D2Geometry.Tripod

import D2TripodGerm

/-!
# Tripods of consecutive coordinate axes in an embedded square

The four unit rays run east, north, west and south. Interpolating
each one towards its successor gives an injective linear homotopy
inside the square. Composing with a chart defined on that square
preserves the tripod property throughout.
-/

open Set
open scoped unitInterval

namespace Db666.D2Geometry

open D2Plane

noncomputable section

def axisRay (i : Fin 4) (t : I) : Plane :=
  match i with
  | 0 => (t, 0)
  | 1 => (0, t)
  | 2 => (-(t : ℝ), 0)
  | 3 => (0, -(t : ℝ))

@[simp] theorem axisRay_zero (i : Fin 4) : axisRay i 0 = 0 := by
  fin_cases i <;> simp [axisRay]

theorem axisRay_norm (i : Fin 4) (t : I) : ‖axisRay i t‖ = (t : ℝ) := by
  fin_cases i <;> simp [axisRay, Prod.norm_def, Real.norm_of_nonneg t.2.1, t.2.1]

theorem axisRay_mem (i : Fin 4) (t : I) : axisRay i t ∈ Metric.closedBall (0 : Plane) 1 := by
  rw [Metric.mem_closedBall, dist_zero_right, axisRay_norm]
  exact t.2.2

theorem axisRay_continuous (i : Fin 4) : Continuous (axisRay i) := by
  fin_cases i <;> unfold axisRay <;> simp only <;> fun_prop

theorem axisRay_scale (i : Fin 4) (t : I) : axisRay i t = (t : ℝ) • axisRay i 1 := by
  fin_cases i <;> apply Prod.ext <;> simp [axisRay]

private theorem distinct_tips : Function.Injective (fun i => axisRay i 1) := by
  intro i j eq
  fin_cases i <;> fin_cases j <;> first | rfl | norm_num [axisRay] at eq

variable (J : Plane → Plane)

theorem axis_injective (inj : InjOn J (Metric.closedBall 0 1)) (i : Fin 4) :
    Function.Injective (J ∘ axisRay i) := by
  intro a b h
  have eq := congrArg norm (inj (axisRay_mem i a) (axisRay_mem i b) h)
  rw [axisRay_norm, axisRay_norm] at eq
  exact Subtype.ext eq

theorem axes_fork (inj : InjOn J (Metric.closedBall 0 1)) {i j : Fin 4} (ij : i ≠ j) :
    Fork (J ∘ axisRay i) (J ∘ axisRay j) := by
  refine ⟨by simp, fun a b e => ?_⟩
  have eq := inj (axisRay_mem i a) (axisRay_mem j b) e
  have sizes := congrArg norm eq
  rw [axisRay_norm, axisRay_norm] at sizes
  have same : a = b := Subtype.ext sizes
  subst b
  by_cases zero : a = 0
  · exact ⟨zero, zero⟩
  rw [axisRay_scale i a, axisRay_scale j a, smul_right_inj (unitInterval.coe_ne_zero.mpr zero)] at eq
  exact (ij (distinct_tips eq)).elim

theorem axes_tripod (cont : ContinuousOn J (Metric.closedBall 0 1))
    (inj : InjOn J (Metric.closedBall 0 1)) (i j k : Fin 4)
    (ij : i ≠ j) (jk : j ≠ k) (ki : k ≠ i) :
    Tripod (J ∘ axisRay i) (J ∘ axisRay j) (J ∘ axisRay k) :=
  ⟨cont.comp_continuous (axisRay_continuous i) (axisRay_mem i),
   cont.comp_continuous (axisRay_continuous j) (axisRay_mem j),
   cont.comp_continuous (axisRay_continuous k) (axisRay_mem k),
   axes_fork J inj ij, axes_fork J inj jk, axes_fork J inj ki⟩

private def swing (s : I) (p : Plane) : Plane :=
  AffineMap.lineMap p (-p.2, p.1) (s : ℝ)

private theorem swing_mem (s : I) :
    MapsTo (swing s) (Metric.closedBall 0 1) (Metric.closedBall 0 1) := by
  intro p hp
  have hq : (-p.2, p.1) ∈ Metric.closedBall (0 : Plane) 1 := by
    rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def] at hp ⊢
    simpa only [norm_neg, max_comm] using hp
  exact (convex_closedBall (0 : Plane) 1).lineMap_mem hp hq s.2

private theorem swing_injective (s : I) : Function.Injective (swing s) := by
  intro p q eq
  have det : 0 < (1 - (s : ℝ)) ^ 2 + (s : ℝ) ^ 2 := by
    nlinarith [sq_nonneg (1 - 2 * (s : ℝ))]
  have x := congrArg (fun z => (1 - (s : ℝ)) * z.1 + (s : ℝ) * z.2) eq
  have y := congrArg (fun z => (1 - (s : ℝ)) * z.2 - (s : ℝ) * z.1) eq
  simp only [swing, AffineMap.lineMap_apply_module, Prod.fst_add, Prod.snd_add,
    Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at x y
  apply Prod.ext <;> apply mul_left_cancel₀ det.ne' <;> linarith

private theorem swing_zero (p : Plane) : swing 0 p = p :=
  AffineMap.lineMap_apply_zero _ _

private theorem swing_one (i : Fin 4) (t : I) : swing 1 (axisRay i t) = axisRay (i + 1) t := by
  have endpt (p : Plane) : swing 1 p = (-p.2, p.1) := AffineMap.lineMap_apply_one _ _
  rw [endpt]
  fin_cases i <;> norm_num [axisRay]

private theorem moving_cont (cont : ContinuousOn J (Metric.closedBall 0 1)) (i : Fin 4) :
    Continuous (Function.uncurry (fun s => (J ∘ swing s) ∘ axisRay i)) := by
  have axis : Continuous (fun u : I × I => axisRay i u.2) :=
    (axisRay_continuous i).comp continuous_snd
  have motion : Continuous (fun u : I × I => swing u.1 (axisRay i u.2)) :=
    axis.lineMap (axis.snd.neg.prodMk axis.fst) (continuous_subtype_val.comp continuous_fst)
  exact cont.comp_continuous motion (fun u => swing_mem u.1 (axisRay_mem i u.2))

/-- The turn of a triple of consecutive arms is independent of which
arm starts the triple. The chart is used only on the closed square. -/
theorem axes_turn (cont : ContinuousOn J (Metric.closedBall 0 1))
    (inj : InjOn J (Metric.closedBall 0 1)) (i : Fin 4) :
    (axes_tripod J cont inj i (i + 1) (i + 2) (by omega) (by omega) (by omega)).turn =
    (axes_tripod J cont inj (i + 1) (i + 2) (i + 3) (by omega) (by omega) (by omega)).turn := by
  have c (s : I) : ContinuousOn (J ∘ swing s) (Metric.closedBall 0 1) := by
    have cs : Continuous (swing s) :=
      continuous_id.lineMap (continuous_snd.neg.prodMk continuous_fst) continuous_const
    exact cont.comp cs.continuousOn (swing_mem s)
  have h (s : I) : InjOn (J ∘ swing s) (Metric.closedBall 0 1) :=
    fun _ hp _ hq eq => swing_injective s (inj (swing_mem s hp) (swing_mem s hq) eq)
  let a := fun s => axes_tripod (J ∘ swing s) (c s) (h s) i (i + 1) (i + 2)
    (by omega) (by omega) (by omega)
  have shift := Tripod.turn_invariant (moving_cont J cont i) (moving_cont J cont (i + 1))
    (moving_cont J cont (i + 2)) a
  refine (Tripod.turn_congr _ (a 0) ?_ ?_ ?_).trans
    (shift.trans (Tripod.turn_congr (a 1) _ ?_ ?_ ?_))
  · exact funext fun t => congrArg J (swing_zero (axisRay i t)).symm
  · exact funext fun t => congrArg J (swing_zero (axisRay (i + 1) t)).symm
  · exact funext fun t => congrArg J (swing_zero (axisRay (i + 2) t)).symm
  · exact funext fun t => congrArg J (swing_one i t)
  · funext t
    simp only [Function.comp_apply, swing_one, show i + 1 + 1 = i + 2 by omega]
  · funext t
    simp only [Function.comp_apply, swing_one, show i + 2 + 1 = i + 3 by omega]

end
end Db666.D2Geometry

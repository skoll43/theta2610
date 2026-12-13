import D2TripodTurn
import D2RayTurn

/-!
# Reading the tripod invariant at the branch point

Shorten all arms by the same positive factor. The resulting paths stay
on their first rays. The three ordinary logarithms now add to the
continuous logarithm of the product with initial value zero.
-/

open Set Filter Topology
open scoped unitInterval

namespace Db666.D2Geometry

open D2Plane

namespace Tripod

variable {f g h : I → Plane} {p q w : Plane}

theorem turn_congr {f' g' h' : I → Plane} (a : Tripod f g h) (b : Tripod f' g' h')
    (e : f = f') (d : g = g') (k : h = h') : a.turn = b.turn := by
  subst f' g' h'
  rfl

theorem ray_turn (a : Tripod f g h)
    (f₀ : ∀ t : I, t ≠ 0 → ∃ s : ℝ, 0 < s ∧ f t - f 0 = s • p)
    (g₀ : ∀ t : I, t ≠ 0 → ∃ s : ℝ, 0 < s ∧ g t - g 0 = s • q)
    (h₀ : ∀ t : I, t ≠ 0 → ∃ s : ℝ, 0 < s ∧ h t - h 0 = s • w) :
    0 < a.turn ↔ CycleCW p q w := by
  obtain ⟨hp,hq,sp,u,up⟩ := ray_secant a.fg a.first a.second f₀ g₀
  obtain ⟨_,hw,sq,v,vp⟩ := ray_secant a.gh a.second a.third g₀ h₀
  obtain ⟨_,_,sw,z,zp⟩ := ray_secant a.hf a.third a.first h₀ f₀
  let L := fun t => Complex.log (secant f g t) + Complex.log (secant g h t) +
    Complex.log (secant h f t)
  have lift : L = ⇑(Complex.isCoveringMap_exp.liftPath a.product 0 a.base) := by
    refine (Complex.isCoveringMap_exp.eq_liftPath_iff a.base).mpr ⟨?_,?_,?_⟩
    · exact (((a.fg.cont a.first a.second).clog u).add
        ((a.gh.cont a.second a.third).clog v)).add ((a.hf.cont a.third a.first).clog z)
    · funext t
      apply Subtype.ext
      change Complex.exp (L t) = secant f g t * secant g h t * secant h f t
      rw [show L t = _ from rfl, Complex.exp_add, Complex.exp_add, Complex.exp_log (a.fg.nonzero t),
        Complex.exp_log (a.gh.nonzero t), Complex.exp_log (a.hf.nonzero t)]
    · simp [L,a.fg.start,a.gh.start,a.hf.start]
  rw [turn, ← lift, ← turnSum_pos_iff hp hq hw sp sq sw]
  simp only [L,Complex.add_im,Complex.log_im,up,vp,zp,turnSum]

private theorem scale_ne {s t : I} (hs : 0 < s) (ht : t ≠ 0) : s * t ≠ 0 :=
  (show (0:ℝ) < (s:ℝ) * (t:ℝ) from mul_pos hs
    (show (0:ℝ) < (t:ℝ) from unitInterval.nonneg'.lt_of_ne ht.symm)).ne' ∘
      congrArg Subtype.val

private theorem short_fork (a : Fork f g) {s : I} (hs : 0 < s) :
    Fork (fun t => f (s * t)) (fun t => g (s * t)) := by
  refine ⟨by simpa using a.1,fun i j eq => ?_⟩
  obtain ⟨hi,hj⟩ := a.2 _ _ eq
  exact ⟨by_contra fun ne => scale_ne hs ne hi, by_contra fun ne => scale_ne hs ne hj⟩

private theorem shorten (a : Tripod f g h) {s : I} (hs : 0 < s) :
    Tripod (fun t => f (s * t)) (fun t => g (s * t)) (fun t => h (s * t)) :=
  ⟨a.first.comp (continuous_const.mul continuous_id),
   a.second.comp (continuous_const.mul continuous_id),
   a.third.comp (continuous_const.mul continuous_id),
   short_fork a.fg hs, short_fork a.gh hs, short_fork a.hf hs⟩

private theorem short_turn (a : Tripod f g h) {s : I} (hs : 0 < s) :
    (a.shorten hs).turn = a.turn := by
  let atScale := fun u : I => a.shorten (hs.trans_le (le_max_left s u))
  have cont : Continuous (fun x : I × I => max s x.1 * x.2) :=
    (continuous_const.max continuous_fst).mul continuous_snd
  have shift := turn_invariant (F := fun u t => f (max s u * t))
    (G := fun u t => g (max s u * t)) (H := fun u t => h (max s u * t))
    (a.first.comp cont) (a.second.comp cont) (a.third.comp cont) atScale
  refine (turn_congr _ (atScale 0) ?_ ?_ ?_).trans (shift.trans (turn_congr _ a ?_ ?_ ?_))
  all_goals funext t; simp only [max_eq_left hs.le,max_eq_right (unitInterval.le_one' (t := s)),one_mul]

theorem germ_turn (a : Tripod f g h) (df : StartsToward f 0 1 p)
    (dg : StartsToward g 0 1 q) (dh : StartsToward h 0 1 w) :
    0 < a.turn ↔ CycleCW p q w := by
  obtain ⟨δ,pos,sub⟩ := Metric.mem_nhds_iff.mp (df.and (dg.and dh))
  let s : I := ⟨min (δ/2) 1, by constructor <;> [positivity; exact min_le_right ..]⟩
  have hs : 0 < s := show (0:ℝ) < min (δ/2) 1 by positivity
  have short (t : I) : s * t ∈ Metric.ball (0:I) δ := by
    change dist ((↑(s*t) : ℝ)) (0:ℝ) < δ
    rw [dist_zero_right,Real.norm_of_nonneg (s*t).2.1]
    exact lt_of_le_of_lt (show (↑(s*t) : ℝ) ≤ (s : ℝ) from unitInterval.mul_le_left)
      ((min_le_left _ _).trans_lt (half_lt_self pos))
  have mem (t : I) : s * t ∈ uIcc (0:I) 1 := by
    rw [uIcc_of_le zero_le_one]
    exact ⟨unitInterval.nonneg',unitInterval.le_one'⟩
  rw [← a.short_turn hs]
  apply ray_turn
  · intro t ne
    simpa only [mul_zero] using (sub (short t)).1 (mem t) (scale_ne hs ne)
  · intro t ne
    simpa only [mul_zero] using (sub (short t)).2.1 (mem t) (scale_ne hs ne)
  · intro t ne
    simpa only [mul_zero] using (sub (short t)).2.2 (mem t) (scale_ne hs ne)

end Tripod
end Db666.D2Geometry

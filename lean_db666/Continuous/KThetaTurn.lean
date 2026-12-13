import D2TripodGerm
import D2ChordPath

/-!
# Opposite turns at the two ends of a theta

The individual paths need not be injective. Only intersections of
different paths matter for the three secants used to measure the turn.
-/

open Set
open scoped unitInterval

namespace Db666.D2Geometry

open D2Plane

def ThetaPair (f g : I → Plane) : Prop :=
  f 0 = g 0 ∧ f 1 = g 1 ∧ ∀ s t, f s = g t →
    (s = 0 ∧ t = 0) ∨ (s = 1 ∧ t = 1)

structure ThetaPaths (f g h : I → Plane) : Prop where
  first : Continuous f
  second : Continuous g
  third : Continuous h
  fg : ThetaPair f g
  gh : ThetaPair g h
  hf : ThetaPair h f

variable {f g h : I → Plane} {s t : I}

theorem ThetaPair.reverse (a : ThetaPair f g) :
    ThetaPair (f ∘ unitInterval.symm) (g ∘ unitInterval.symm) := by
  refine ⟨by simpa using a.2.1, by simpa using a.1, fun i j eq => ?_⟩
  rcases a.2.2 _ _ eq with ⟨left, right⟩ | ⟨left, right⟩
  · exact .inr ⟨unitInterval.symm_eq_zero.mp left, unitInterval.symm_eq_zero.mp right⟩
  · exact .inl ⟨unitInterval.symm_eq_one.mp left, unitInterval.symm_eq_one.mp right⟩

theorem ThetaPair.start (a : ThetaPair f g) (hs : s ∈ Ioo 0 1) :
    Fork (f ∘ chordTime 0 s) (g ∘ chordTime 0 s) := by
  refine ⟨by simpa using a.1, fun i j eq => ?_⟩
  rcases a.2.2 _ _ eq with ⟨left, right⟩ | ⟨left, _⟩
  · exact ⟨chordTime_injective hs.1.ne (left.trans (chordTime_zero _ _).symm),
      chordTime_injective hs.1.ne (right.trans (chordTime_zero _ _).symm)⟩
  have mem := chordTime_mem 0 s i
  rw [uIcc_of_le hs.1.le, left] at mem
  exact (hs.2.not_ge mem.2).elim

theorem ThetaPair.finish (a : ThetaPair f g) (hs : s ∈ Ioo 0 1) :
    Fork (f ∘ chordTime 1 s) (g ∘ chordTime 1 s) := by
  refine ⟨by simpa using a.2.1, fun i j eq => ?_⟩
  rcases a.2.2 _ _ eq with ⟨left, _⟩ | ⟨left, right⟩
  · have mem := chordTime_mem 1 s i
    rw [uIcc_of_ge hs.2.le, left] at mem
    exact (hs.1.not_ge mem.1).elim
  exact ⟨chordTime_injective hs.2.ne' (left.trans (chordTime_zero _ _).symm),
    chordTime_injective hs.2.ne' (right.trans (chordTime_zero _ _).symm)⟩

namespace ThetaPaths

variable (a : ThetaPaths f g h)

include a in
theorem reverse :
    ThetaPaths (f ∘ unitInterval.symm) (g ∘ unitInterval.symm) (h ∘ unitInterval.symm) :=
  ⟨a.first.comp unitInterval.continuous_symm, a.second.comp unitInterval.continuous_symm,
    a.third.comp unitInterval.continuous_symm, a.fg.reverse, a.gh.reverse, a.hf.reverse⟩

include a in
theorem start (hs : s ∈ Ioo 0 1) :
    Tripod (f ∘ chordTime 0 s) (g ∘ chordTime 0 s) (h ∘ chordTime 0 s) :=
  ⟨a.first.comp (chordTime_continuous ..), a.second.comp (chordTime_continuous ..),
    a.third.comp (chordTime_continuous ..), a.fg.start hs, a.gh.start hs, a.hf.start hs⟩

include a in
theorem finish (hs : s ∈ Ioo 0 1) :
    Tripod (f ∘ chordTime 1 s) (g ∘ chordTime 1 s) (h ∘ chordTime 1 s) :=
  ⟨a.first.comp (chordTime_continuous ..), a.second.comp (chordTime_continuous ..),
    a.third.comp (chordTime_continuous ..), a.fg.finish hs, a.gh.finish hs, a.hf.finish hs⟩

noncomputable section

/-- Keep the same normalization when the moving tips coincide at scale one. -/
private def step (f g : I → Plane) (u t : I) : ℂ :=
  planeZ (g (u * t) - f (u * unitInterval.symm t)) / planeZ (f 0 - f u)

private theorem denom (fg : ThetaPair f g) {u : I} (hu : 0 < u) :
    planeZ (f 0 - f u) ≠ 0 := by
  apply planeZ_sub_ne
  intro eq
  rcases fg.2.2 u 0 (eq.symm.trans fg.1) with left | right
  · exact hu.ne' left.1
  · exact zero_ne_one right.2

private theorem step_ne (fg : ThetaPair f g) {u : I} (hu : 0 < u) (t : I) :
    step f g u t ≠ 0 := by
  refine div_ne_zero (planeZ_sub_ne ?_) (denom fg hu)
  intro eq
  rcases fg.2.2 _ _ eq.symm with ⟨x, y⟩ | ⟨x, y⟩
  · have zero {v : I} (h : u * v = 0) : v = 0 := by
      by_contra ne
      have pos : (0 : ℝ) < (u : ℝ) * (v : ℝ) :=
        mul_pos hu (unitInterval.pos_iff_ne_zero.mpr ne)
      exact pos.ne' (congrArg Subtype.val h)
    exact zero_ne_one ((zero y).symm.trans (unitInterval.symm_eq_zero.mp (zero x)))
  · have one {v : I} (h : u * v = 1) : v = 1 :=
      le_antisymm unitInterval.le_one' (h.symm.trans_le unitInterval.mul_le_right)
    exact one_ne_zero ((one y).symm.trans (unitInterval.symm_eq_one.mp (one x)))

private theorem step_zero (fg : ThetaPair f g) {u : I} (hu : 0 < u) : step f g u 0 = 1 := by
  simp only [step, mul_zero, unitInterval.symm_zero, mul_one, ← fg.1, div_self (denom fg hu)]

private theorem step_one (fg : ThetaPair f g) (u : I) :
    step f g u 1 = -planeZ (g 0 - g u) / planeZ (f 0 - f u) := by
  simp only [step, mul_one, unitInterval.symm_one, mul_zero]
  congr 1
  rw [fg.1, ← neg_sub (g 0) (g u)]
  apply Complex.ext <;> rfl

private theorem step_reverse (f g : I → Plane) (t : I) :
    step (f ∘ unitInterval.symm) (g ∘ unitInterval.symm) 1 t =
      -step f g 1 (unitInterval.symm t) := by
  have flip : planeZ (f 1 - f 0) = -planeZ (f 0 - f 1) := by
    rw [← neg_sub (f 0) (f 1)]
    apply Complex.ext <;> rfl
  simp only [step, one_mul, Function.comp_apply, unitInterval.symm_symm,
    unitInterval.symm_zero, unitInterval.symm_one, flip, div_neg]

private theorem step_cont {X : Type} [TopologicalSpace X] {u t : X → I}
    (cf : Continuous f) (cg : Continuous g) (fg : ThetaPair f g)
    (cu : Continuous u) (ct : Continuous t) (pos : ∀ x, 0 < u x) :
    Continuous (fun x => step f g (u x) (t x)) :=
  (planeZ_continuous.comp ((cg.comp (cu.mul ct)).sub
    (cf.comp (cu.mul (unitInterval.continuous_symm.comp ct))))).div
    (planeZ_continuous.comp (continuous_const.sub (cf.comp cu))) (fun x => denom fg (pos x))

private def value (a : ThetaPaths f g h) {u : I} (hu : 0 < u) (t : I) :
    {z : ℂ // z ≠ 0} :=
  ⟨step f g u t * step g h u t * step h f u t,
    mul_ne_zero (mul_ne_zero (step_ne a.fg hu t) (step_ne a.gh hu t)) (step_ne a.hf hu t)⟩

private theorem value_cont {X : Type} [TopologicalSpace X] {u t : X → I}
    (cu : Continuous u) (ct : Continuous t) (pos : ∀ x, 0 < u x) :
    Continuous (fun x => a.value (pos x) (t x)) :=
  (((step_cont a.first a.second a.fg cu ct pos).mul
    (step_cont a.second a.third a.gh cu ct pos)).mul
      (step_cont a.third a.first a.hf cu ct pos)).subtype_mk _

private theorem value_zero {u : I} (hu : 0 < u) : (a.value hu 0).val = 1 := by
  simp [value, step_zero a.fg hu, step_zero a.gh hu, step_zero a.hf hu]

private theorem value_one {u : I} (hu : 0 < u) : (a.value hu 1).val = -1 := by
  simp only [value, step_one a.fg, step_one a.gh, step_one a.hf]
  have x := denom a.fg hu
  have y := denom a.gh hu
  have z := denom a.hf hu
  field_simp

private def whole (a : ThetaPaths f g h) : C(I, {z : ℂ // z ≠ 0}) :=
  ⟨a.value zero_lt_one, a.value_cont continuous_const continuous_id (fun _ => zero_lt_one)⟩

private theorem base : a.whole 0 =
    (⟨Complex.exp 0, Complex.exp_ne_zero 0⟩ : {z : ℂ // z ≠ 0}) :=
  Subtype.ext ((a.value_zero zero_lt_one).trans Complex.exp_zero.symm)

private def lift (a : ThetaPaths f g h) : C(I, ℂ) :=
  Complex.isCoveringMap_exp.liftPath a.whole 0 a.base

private theorem step_short (f g : I → Plane) (s t : I) :
    step f g s t = secant (f ∘ chordTime 0 s) (g ∘ chordTime 0 s) t := by
  have eq (v : I) : chordTime 0 s v = s * v := by
    apply Subtype.ext
    change (v : ℝ) * ((s : ℝ) - 0) + 0 = (s : ℝ) * v
    ring
  simp only [step, secant, Function.comp_apply, eq, mul_zero, mul_one]

private theorem short_value (hs : s ∈ Ioo 0 1) (t : I) :
    a.value hs.1 t = (a.start hs).product t := by
  apply Subtype.ext
  simp only [value, step_short, Tripod.product, ContinuousMap.coe_mk]

/-- At scale one the three tips coincide, but every secant is still
nonzero. Hence this last deformation has fixed endpoints in ℂ \ {0}. -/
private theorem whole_turn (hs : s ∈ Ioo 0 1) : (a.start hs).turn = (a.lift 1).im := by
  have pos (u : I) : 0 < max s u := hs.1.trans_le (le_max_left s u)
  have hom : (a.start hs).product.HomotopicRel a.whole {0,1} := by
    refine ⟨⟨⟨⟨fun x => a.value (pos x.1) x.2, ?_⟩, ?_, ?_⟩, ?_⟩⟩
    · exact a.value_cont (continuous_const.max continuous_fst) continuous_snd (fun x => pos x.1)
    · intro t
      change a.value (pos 0) t = (a.start hs).product t
      simpa only [max_eq_left hs.1.le] using a.short_value hs t
    · intro t
      change a.value (pos 1) t = a.value zero_lt_one t
      simp only [max_eq_right hs.2.le]
    · intro u t ht
      change a.value (pos u) t = (a.start hs).product t
      apply Subtype.ext
      rcases ht with rfl | ht
      · exact (a.value_zero _).trans (a.start hs).product_start.symm
      obtain rfl : t = 1 := ht
      exact (a.value_one _).trans (a.start hs).product_end.symm
  exact congrArg Complex.im (Complex.isCoveringMap_exp.liftPath_apply_one_eq_of_homotopicRel
    hom 0 (a.start hs).base a.base)

private theorem reverse_value (t : I) :
    (a.reverse.whole t).val = -(a.whole (unitInterval.symm t)).val := by
  simp only [whole, ContinuousMap.coe_mk, value, step_reverse]
  ring

/-- Reversing all three paths reverses the full secant product and
negates it. Its lift is therefore the reversed lift translated to zero. -/
private theorem reverse_lift : a.reverse.lift 1 = -a.lift 1 := by
  have exp_lift (t : I) : Complex.exp (a.lift t) = (a.whole t).val :=
    congrArg Subtype.val (congrFun (Complex.isCoveringMap_exp.liftPath_lifts
      a.whole 0 a.base) t)
  have eq : (fun t => a.lift (unitInterval.symm t) - a.lift 1) = ⇑a.reverse.lift := by
    refine (Complex.isCoveringMap_exp.eq_liftPath_iff a.reverse.base).mpr ⟨?_, ?_, ?_⟩
    · exact (a.lift.continuous.comp unitInterval.continuous_symm).sub continuous_const
    · funext t
      apply Subtype.ext
      change Complex.exp (a.lift (unitInterval.symm t) - a.lift 1) = (a.reverse.whole t).val
      have last : (a.whole 1).val = -1 := a.value_one zero_lt_one
      rw [Complex.exp_sub, exp_lift, exp_lift, last, div_neg, div_one, a.reverse_value]
    · simp
  have first : a.lift 0 = 0 := Complex.isCoveringMap_exp.liftPath_zero a.whole 0 a.base
  simpa only [unitInterval.symm_one, first, zero_sub] using (congrFun eq 1).symm

private theorem short_reverse (f : I → Plane) (t : I) :
    f ∘ chordTime 1 t = (f ∘ unitInterval.symm) ∘ chordTime 0 (unitInterval.symm t) := by
  funext v
  apply congrArg f
  apply Subtype.ext
  change (v : ℝ) * ((t : ℝ) - 1) + 1 = 1 - (v * (1 - (t : ℝ) - 0) + 0)
  ring

/-- For any two positive proper truncations, the turns seen from the
two vertices are opposite as real numbers. -/
theorem opposite (hs : s ∈ Ioo 0 1) (ht : t ∈ Ioo 0 1) :
    (a.start hs).turn = -(a.finish ht).turn := by
  have rev : unitInterval.symm t ∈ Ioo 0 1 :=
    ⟨unitInterval.pos_iff_ne_zero.mpr (mt unitInterval.symm_eq_zero.mp ht.2.ne),
      unitInterval.lt_one_iff_ne_one.mpr (mt unitInterval.symm_eq_one.mp ht.1.ne')⟩
  rw [a.whole_turn hs, Tripod.turn_congr (a.finish ht) (a.reverse.start rev)
    (short_reverse f t) (short_reverse g t) (short_reverse h t),
    a.reverse.whole_turn rev, a.reverse_lift, Complex.neg_im, neg_neg]

end

end ThetaPaths
end Db666.D2Geometry

import R3Sphere
import D2ClockAngle

/-!
# Parametrized boundary of a free face

The interface for the external relative Schönflies theorem is on the
product plane with the maximum norm. Both the triangle and the unit
square have the same abstract boundary, the additive circle.
-/

open Set Real
open scoped unitInterval

namespace Db666.R3

open D2Plane D2Geometry SphereReduction

abbrev rim := Metric.sphere (0 : Plane) 1

def RelativeSchoenflies : Prop :=
  ∀ {C D : Set Plane}, Nonempty (UnitAddCircle ≃ₜ ↥C) → Nonempty (UnitAddCircle ≃ₜ ↥D) →
    ∀ e : ↥C ≃ₜ ↥D, ∃ F : Plane ≃ₜ Plane, ∀ x : ↥C, F x = e x

theorem circle_of_periodic (γ : ℝ → Plane) (ct : Continuous γ)
    (per : Function.Periodic γ 1) (inj : InjOn γ (Ico 0 1)) :
    Nonempty (UnitAddCircle ≃ₜ ↥(range γ)) := by
  let f : UnitAddCircle → Plane := AddCircle.liftIco (1 : ℝ) 0 γ
  have ct' : Continuous f := AddCircle.liftIco_zero_continuous
    (by simpa using (per 0).symm) ct.continuousOn
  have eq (t : ℝ) : f t = γ t := by
    have mem : toIcoMod zero_lt_one 0 t ∈ Ico (0 : ℝ) 1 := by
      simpa using toIcoMod_mem_Ico zero_lt_one 0 t
    have wrap : Function.Periodic ((↑) : ℝ → UnitAddCircle) 1 := AddCircle.coe_add_period _
    have shift (g : ℝ → Plane) (hg : Function.Periodic g 1) : g (toIcoMod zero_lt_one 0 t) = g t :=
      hg.sub_zsmul_eq _
    exact (shift (fun r => f r) (wrap.comp f)).symm.trans
      ((AddCircle.liftIco_zero_coe_apply mem).trans (shift _ per))
  have reps (a : UnitAddCircle) : ∃ t ∈ Ico (0 : ℝ) 1, (t : UnitAddCircle) = a := by
    have cover := AddCircle.coe_image_Ico_eq (1 : ℝ) 0
    rw [zero_add] at cover
    exact (show a ∈ ((↑) : ℝ → UnitAddCircle) '' Ico 0 1 by rw [cover]; exact mem_univ _)
  have fi : Function.Injective f := by
    intro a b h
    obtain ⟨x,hx,rfl⟩ := reps a
    obtain ⟨y,hy,rfl⟩ := reps b
    rw [eq,eq] at h
    rw [inj hx hy h]
  have image : range f = range γ := by
    ext x
    constructor
    · rintro ⟨a,rfl⟩
      obtain ⟨t,_,rfl⟩ := reps a
      exact ⟨t,(eq t).symm⟩
    · rintro ⟨t,rfl⟩
      exact ⟨_,eq t⟩
  rw [← image]
  have c : Continuous (Equiv.ofInjective f fi) := ct'.subtype_mk fun a => mem_range_self a
  exact ⟨c.homeoOfEquivCompactToT2⟩

theorem rim_circle : Nonempty (UnitAddCircle ≃ₜ ↥rim) := by
  let γ := fun t : ℝ => onClock 1 (2 * π * t)
  have ct : Continuous γ := (onClock_continuous _).comp (continuous_const.mul continuous_id)
  have per : Function.Periodic γ 1 := by
    intro t
    simp only [γ, mul_add, mul_one, onClock_add]
  have inj : InjOn γ (Ico 0 1) := by
    have angle {t : ℝ} (ht : t ∈ Ico (0 : ℝ) 1) : clock (γ t) = 2 * π * t :=
      clock_onClock zero_lt_one ⟨mul_nonneg two_pi_pos.le ht.1,
        mul_lt_of_lt_one_right two_pi_pos ht.2⟩
    intro x hx y hy e
    exact mul_left_cancel₀ two_pi_pos.ne'
      ((angle hx).symm.trans ((congrArg clock e).trans (angle hy)))
  have img : range γ = rim := by
    ext p
    rw [rim, Metric.mem_sphere, dist_zero_right]
    constructor
    · rintro ⟨t,rfl⟩
      exact onClock_norm zero_lt_one _
    · intro hp
      refine ⟨clock p / (2 * π), ?_⟩
      dsimp only [γ]
      rw [mul_div_cancel₀ _ two_pi_pos.ne', onClock_clock zero_lt_one hp]
  rw [← img]
  exact circle_of_periodic γ ct per inj

theorem triangle_circle_homeo {U : Drawing} (A : Chart U) {t : Triple} (ht : t.Valid) :
    Nonempty (UnitAddCircle ≃ₜ ↥(triangle A ht)) := by
  obtain ⟨γ,c,p,i,h⟩ := triangle_jordan A (Concrete.exactArcs U) ht
  rw [← h]
  exact circle_of_periodic γ c p i

theorem extend_boundary (sf : RelativeSchoenflies) {U : Drawing} (A : Chart U)
    {t : Triple} (ht : t.Valid) (e : ↥(triangle A ht) ≃ₜ ↥rim) :
    ∃ F : Plane ≃ₜ Plane, (∀ x : ↥(triangle A ht), F x = e x) ∧
      ∀ x, ‖F x‖ = 1 ↔ x ∈ triangle A ht := by
  obtain ⟨F,h⟩ := sf (triangle_circle_homeo A ht) rim_circle e
  refine ⟨F,h,fun x => ?_⟩
  rw [← dist_zero_right (F x), ← Metric.mem_sphere]
  constructor
  · intro m
    obtain ⟨y,hy⟩ := e.surjective ⟨_,m⟩
    have eq : F y = F x := (h y).trans (congrArg Subtype.val hy)
    exact F.injective eq ▸ y.property
  · intro m
    rw [show F x = (e ⟨x,m⟩).val from h ⟨x,m⟩]
    exact (e ⟨x,m⟩).property

end Db666.R3

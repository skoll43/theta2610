import R3BoundedSide
import R3ModelSides

/-!
# The bounded triangular region in the replacement template

The sign of a maximum of two affine inequalities (one involving an
absolute value) distinguishes the open triangle from its boundary.
-/

open Set

namespace Db666.R3.Template

open D2Plane

noncomputable def level (b : Bool) (z : Plane) : ℝ :=
  max (|z.1| - phase b * z.2) (phase b * z.2 - 1)

theorem level_continuous (b : Bool) : Continuous (level b) := by
  unfold level
  fun_prop

theorem level_neg (b : Bool) (z : Plane) :
    level b z < 0 ↔ |z.1| < phase b * z.2 ∧ phase b * z.2 < 1 := by
  rw [level,max_lt_iff,sub_neg,sub_neg]

theorem level_compact (b : Bool) : IsCompact {z | level b z ≤ 0} := by
  apply (isCompact_closedBall (0 : Plane) 1).of_isClosed_subset
    (isClosed_le (level_continuous b) continuous_const)
  intro z hz
  have bounds : |z.1| ≤ phase b * z.2 ∧ phase b * z.2 ≤ 1 := by
    simpa only [mem_ofPred,level,max_le_iff,sub_nonpos] using hz
  rw [mem_closedBall_zero_iff,Prod.norm_def]
  refine max_le (bounds.1.trans bounds.2) ?_
  have pos := (abs_nonneg z.1).trans bounds.1
  have eq : phase b * z.2 = ‖z.2‖ := by
    rw [← abs_of_nonneg pos,abs_mul]
    have h : |phase b| = 1 := by cases b <;> norm_num [phase]
    rw [h, one_mul, Real.norm_eq_abs]
  exact eq.symm.trans_le bounds.2

theorem level_witness (b : Bool) : ∃ z, level b z < 0 := by
  refine ⟨(0,phase b / 2),(level_neg _ _).mpr ?_⟩
  cases b <;> norm_num [phase]

theorem level_rim (b : Bool) (z : Plane) : level b z = 0 ↔
    (|z.1| = phase b * z.2 ∧ phase b * z.2 ≤ 1) ∨ (|z.1| ≤ 1 ∧ phase b * z.2 = 1) := by
  rw [level,max_eq_iff]
  constructor
  · rintro (⟨h,k⟩|⟨h,k⟩)
    · exact .inl ⟨sub_eq_zero.mp h,sub_nonpos.mp (k.trans_eq h)⟩
    · exact .inr ⟨(sub_nonpos.mp (k.trans_eq h)).trans_eq (sub_eq_zero.mp h),sub_eq_zero.mp h⟩
  · rintro (⟨h,k⟩|⟨h,k⟩)
    · rw [h, sub_self]
      exact .inl ⟨rfl,sub_nonpos.mpr k⟩
    · rw [k, sub_self]
      exact .inr ⟨rfl,sub_nonpos.mpr h⟩

theorem level_inside {b : Bool} (H : Plane ≃ₜ Plane)
    (rim : ∀ z, level b (H z) = 0 ↔ ‖z‖ = 1) (x : Plane) :
    level b (H x) < 0 ↔ ‖x‖ < 1 := by
  obtain ⟨y,h⟩ := level_witness b
  exact bounded_side ((level_continuous b).comp H.continuous) rim
    (H.isCompact_preimage.mpr (level_compact _))
    ⟨H.symm y,by simpa using h⟩ x

end Db666.R3.Template

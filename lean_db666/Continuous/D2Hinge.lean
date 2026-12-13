import D2Frames

/-!
# Affine changes and vertical hinges

Both moves extend to the sphere by fixing infinity. A hinge is affine on
each closed half-plane, so it transports a straight segment with its
original parameter whenever both endpoints lie in the same half-plane.
-/

open Set

namespace Db666.D2Geometry

open D2Plane

noncomputable section

def blend (p q : Plane) (t : ℝ) : Plane :=
  ((1 - t) * p.1 + t * q.1, (1 - t) * p.2 + t * q.2)

inductive Move where
  | affine (L : PositiveFrame) (b : Plane)
  | hinge (a m : ℝ)

namespace Move

def eval (M : Move) (p : Plane) : Plane :=
  match M with
  | affine L b => L.map p + b
  | hinge a m => (p.1, p.2 + m * max 0 (p.1 - a))

def Safe (M : Move) (p q : Plane) : Prop :=
  match M with
  | affine _ _ => True
  | hinge a _ => (p.1 ≤ a ∧ q.1 ≤ a) ∨ (a ≤ p.1 ∧ a ≤ q.1)

theorem continuous_eval (M : Move) : Continuous M.eval := by
  change Continuous (fun p => M.eval p)
  cases M <;> simp only [eval, PositiveFrame.map] <;> fun_prop

private def unmap (L : PositiveFrame) (p : Plane) : Plane :=
  ((L.row2.2 * p.1 - L.row1.2 * p.2) / det L.row1 L.row2,
   (L.row1.1 * p.2 - L.row2.1 * p.1) / det L.row1 L.row2)

private theorem unmap_map (L : PositiveFrame) (p : Plane) : unmap L (L.map p) = p := by
  apply Prod.ext <;> simp only [unmap, PositiveFrame.map] <;>
    rw [div_eq_iff L.positive.ne'] <;> unfold det <;> ring

private theorem map_unmap (L : PositiveFrame) (p : Plane) : L.map (unmap L p) = p := by
  apply Prod.ext <;> simp only [unmap, PositiveFrame.map, ← mul_div_assoc, ← add_div] <;>
    rw [div_eq_iff L.positive.ne'] <;> unfold det <;> ring

private def undo (M : Move) (p : Plane) : Plane :=
  match M with
  | affine L b => unmap L (p - b)
  | hinge a m => (p.1, p.2 - m * max 0 (p.1 - a))

private def planeHomeo (M : Move) : Plane ≃ₜ Plane where
  toFun := M.eval
  invFun := M.undo
  left_inv p := by cases M <;> simp [eval, undo, unmap_map]
  right_inv p := by cases M <;> simp [eval, undo, map_unmap]
  continuous_toFun := M.continuous_eval
  continuous_invFun := by
    change Continuous (fun p => M.undo p)
    cases M <;> simp only [undo, unmap] <;> fun_prop

def homeo (M : Move) : Sphere ≃ₜ Sphere := M.planeHomeo.onePointCongr

@[simp] theorem homeo_coe (M : Move) (p : Plane) : M.homeo p = (M.eval p : Sphere) := rfl

theorem blend_eval (M : Move) {p q : Plane} (h : M.Safe p q) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) :
    M.eval (blend p q t) = blend (M.eval p) (M.eval q) t := by
  cases M with
  | affine L b =>
    apply Prod.ext <;> simp only [eval, blend, PositiveFrame.map, Prod.fst_add, Prod.snd_add] <;>
      ring
  | hinge a m =>
    have hw := sub_nonneg.mpr ht.2
    simp only [eval, blend, Prod.mk.injEq, true_and]
    rcases h with ⟨hp, hq⟩ | ⟨hp, hq⟩
    · have le : (1 - t) * p.1 + t * q.1 ≤ a := by
        calc
          _ ≤ (1 - t) * a + t * a :=
            add_le_add (mul_le_mul_of_nonneg_left hp hw) (mul_le_mul_of_nonneg_left hq ht.1)
          _ = a := by ring
      simp only [max_eq_left (sub_nonpos.mpr hp), max_eq_left (sub_nonpos.mpr hq),
        max_eq_left (sub_nonpos.mpr le), mul_zero, add_zero]
    · have ge : a ≤ (1 - t) * p.1 + t * q.1 := by
        calc
          _ = (1 - t) * a + t * a := by ring
          _ ≤ _ :=
            add_le_add (mul_le_mul_of_nonneg_left hp hw) (mul_le_mul_of_nonneg_left hq ht.1)
      rw [max_eq_right (sub_nonneg.mpr hp), max_eq_right (sub_nonneg.mpr hq),
        max_eq_right (sub_nonneg.mpr ge)]
      ring

end Move
end
end Db666.D2Geometry

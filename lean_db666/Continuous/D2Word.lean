import D2Hinge

/-!
# Finite sequences of affine maps and hinges

Moves act from left to right. Safety tests a segment at every stage,
while regularity excludes the hinge lines only at one moving point.
Near a regular point the entire word has a single positive linear part.
-/

open Set Filter Topology

namespace Db666.D2Geometry

open D2Plane

noncomputable section

def PositiveFrame.shear (m : ℝ) : PositiveFrame :=
  ⟨(1, 0), (m, 1), by simp [det]⟩

theorem PositiveFrame.shear_zero (p : Plane) : (shear 0).map p = p := by
  simp [shear, map]

def PositiveFrame.comp (L R : PositiveFrame) : PositiveFrame where
  row1 := (L.row1.1 * R.row1.1 + L.row1.2 * R.row2.1,
           L.row1.1 * R.row1.2 + L.row1.2 * R.row2.2)
  row2 := (L.row2.1 * R.row1.1 + L.row2.2 * R.row2.1,
           L.row2.1 * R.row1.2 + L.row2.2 * R.row2.2)
  positive := by
    convert mul_pos L.positive R.positive using 1
    simp only [det]
    ring

theorem PositiveFrame.map_comp (L R : PositiveFrame) (p : Plane) :
    (L.comp R).map p = L.map (R.map p) := by
  apply Prod.ext <;> simp only [comp, map] <;> ring

def Move.Regular (M : Move) (p : Plane) : Prop :=
  match M with
  | affine _ _ => True
  | hinge a _ => p.1 ≠ a

theorem Move.local_map (M : Move) {p : Plane} (h : M.Regular p) :
    ∃ L : PositiveFrame, ∀ᶠ q in 𝓝 p, M.eval q = M.eval p + L.map (q - p) := by
  cases M with
  | affine L b =>
    refine ⟨L, Eventually.of_forall fun q => ?_⟩
    apply Prod.ext <;>
      simp only [eval, PositiveFrame.map, Prod.fst_add, Prod.snd_add, Prod.fst_sub,
        Prod.snd_sub] <;> ring
  | hinge a m =>
    have fst : Tendsto Prod.fst (𝓝 p) (𝓝 p.1) := continuous_fst.continuousAt
    rcases lt_or_gt_of_ne (show p.1 ≠ a from h) with hp | hp
    · refine ⟨PositiveFrame.shear 0, ?_⟩
      filter_upwards [fst.eventually_lt_const hp] with q hq
      rw [PositiveFrame.shear_zero]
      simp [eval, max_eq_left (sub_nonpos.mpr hp.le), max_eq_left (sub_nonpos.mpr hq.le)]
    · refine ⟨PositiveFrame.shear m, ?_⟩
      filter_upwards [fst.eventually_const_lt hp] with q hq
      apply Prod.ext <;>
        simp only [eval, PositiveFrame.map, PositiveFrame.shear, Prod.fst_add, Prod.snd_add,
          Prod.fst_sub, Prod.snd_sub, max_eq_right (sub_nonneg.mpr hp.le),
          max_eq_right (sub_nonneg.mpr hq.le)] <;> ring

abbrev Word := List Move

namespace Word

def eval : Word → Plane → Plane
  | [], p => p
  | M :: W, p => eval W (M.eval p)

def homeo : Word → Sphere ≃ₜ Sphere
  | [] => Homeomorph.refl _
  | M :: W => M.homeo.trans (homeo W)

theorem homeo_coe (W : Word) (p : Plane) : W.homeo p = (W.eval p : Sphere) := by
  induction W generalizing p with
  | nil => rfl
  | cons M W ih =>
    rw [homeo, Homeomorph.trans_apply, M.homeo_coe, ih, eval]

def Safe : Word → Plane → Plane → Prop
  | [], _, _ => True
  | M :: W, p, q => M.Safe p q ∧ Safe W (M.eval p) (M.eval q)

theorem blend_eval (W : Word) {p q : Plane} (h : W.Safe p q)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    W.eval (blend p q t) = blend (W.eval p) (W.eval q) t := by
  induction W generalizing p q with
  | nil => rfl
  | cons M W ih =>
    rw [Safe] at h
    rw [eval, M.blend_eval h.1 ht, ih h.2, eval, eval]

def Regular : Word → Plane → Prop
  | [], _ => True
  | M :: W, p => M.Regular p ∧ Regular W (M.eval p)

theorem local_map (W : Word) {p : Plane} (h : W.Regular p) :
    ∃ L : PositiveFrame, ∀ᶠ q in 𝓝 p, W.eval q = W.eval p + L.map (q - p) := by
  induction W generalizing p with
  | nil =>
    refine ⟨PositiveFrame.shear 0, Eventually.of_forall fun q => ?_⟩
    simp [eval, PositiveFrame.shear_zero]
  | cons M W ih =>
    rw [Regular] at h
    obtain ⟨R, first⟩ := M.local_map h.1
    obtain ⟨L, rest⟩ := ih h.2
    refine ⟨L.comp R, ?_⟩
    filter_upwards [first, M.continuous_eval.continuousAt.eventually rest] with q hq hrest
    rw [eval, hrest, eval, PositiveFrame.map_comp, hq, add_sub_cancel_left]

end Word
end
end Db666.D2Geometry

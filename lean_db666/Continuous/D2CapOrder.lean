import D2Rectangle

/-!
# Clockwise order at an end cap

The inward cut edge is the positive horizontal ray. Use the maximum norm
to normalize the other rays. The three sides run from right to left below,
then upward, then left to right above. At the opposite endpoint use the
half-turn `p ↦ -p` on both directions.
-/

namespace Db666.D2Geometry

open D2Plane

def Cap (p : Plane) : Prop := max |p.1| |p.2| = 1 ∧ p.1 < |p.2|

noncomputable def capKey (p : Plane) : ℝ :=
  if p.2 = -1 then 1 - p.1 else if p.1 = -1 then 3 + p.2 else 5 + p.1

def RayCW (p q : Plane) : Prop :=
  (p.2 < 0 ∧ 0 ≤ q.2) ∨ ((p.2 < 0 ↔ q.2 < 0) ∧ p.1 * q.2 - p.2 * q.1 < 0)

theorem rayCW_scale {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (p q : Plane) :
    RayCW (a • p) (b • q) ↔ RayCW p q := by
  have neg {x y : ℝ} (h : 0 < x) : x * y < 0 ↔ y < 0 := by
    rw [← not_le, mul_nonneg_iff_of_pos_left h, not_le]
  simp only [RayCW, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, neg ha, neg hb,
    mul_nonneg_iff_of_pos_left hb]
  rw [mul_mul_mul_comm a p.1 b q.2, mul_mul_mul_comm a p.2 b q.1, ← mul_sub, neg (mul_pos ha hb)]

/-- Each corner is assigned to the side that ends there. Thus the three
key intervals are disjoint, including the two common corner directions. -/
private theorem sides {p : Plane} (hp : Cap p) :
    (p.2 = -1 ∧ -1 ≤ p.1 ∧ p.1 < 1 ∧ capKey p = 1 - p.1) ∨
    (p.1 = -1 ∧ -1 < p.2 ∧ p.2 ≤ 1 ∧ capKey p = 3 + p.2) ∨
    (p.2 = 1 ∧ -1 < p.1 ∧ p.1 < 1 ∧ capKey p = 5 + p.1) := by
  obtain ⟨level, cone⟩ := hp
  have hx := (le_max_left |p.1| |p.2|).trans_eq level
  have hy := (le_max_right |p.1| |p.2|).trans_eq level
  have border : |p.1| = 1 ∨ |p.2| = 1 := by
    rw [max_eq_iff] at level
    grind
  rw [abs_eq zero_le_one, abs_eq zero_le_one] at border
  have strict := cone.trans_le hy
  rw [abs_le] at hx hy
  unfold capKey
  split_ifs <;> grind

theorem capKey_inj {p q : Plane} (hp : Cap p) (hq : Cap q) :
    capKey p = capKey q ↔ p = q := by
  have sp := sides hp
  have sq := sides hq
  refine ⟨fun h => Prod.ext ?_ ?_, by rintro rfl; rfl⟩ <;> grind

private theorem ray_of_key {p q : Plane} (hp : Cap p) (hq : Cap q)
    (lt : capKey p < capKey q) : RayCW p q := by
  rcases sides hp with ⟨py, pl, pu, kp⟩ | ⟨px, pl, pu, kp⟩ | ⟨py, pl, pu, kp⟩ <;>
    rcases sides hq with ⟨qy, ql, qu, kq⟩ | ⟨qx, ql, qu, kq⟩ | ⟨qy, ql, qu, kq⟩ <;>
    rw [kp, kq] at lt
  · unfold RayCW
    rw [py, qy]
    right
    exact ⟨Iff.rfl, by linarith⟩
  · -- Bottom to the lower part of the vertical side.
    rcases lt_or_ge q.2 0 with h | h
    · right
      refine ⟨by grind, ?_⟩
      rw [py, qx]
      linarith [mul_le_mul_of_nonpos_right pl h.le]
    · exact Or.inl ⟨by linarith, h⟩
  · exact Or.inl ⟨by linarith, by linarith⟩
  · linarith
  · unfold RayCW
    rw [px, qx]
    have det : -1 * q.2 - p.2 * -1 < 0 := by linarith
    grind
  · -- Upper part of the vertical side to the top.
    rcases lt_or_ge p.2 0 with h | h
    · exact Or.inl ⟨h, by linarith⟩
    right
    refine ⟨by grind, ?_⟩
    rw [px, qy]
    rcases h.eq_or_lt with hz | hz
    · rw [← hz]
      norm_num
    · linarith [mul_lt_mul_of_pos_left ql hz]
  · linarith
  · linarith
  · unfold RayCW
    rw [py, qy]
    right
    exact ⟨Iff.rfl, by linarith⟩

theorem capKey_lt_iff {p q : Plane} (hp : Cap p) (hq : Cap q) :
    capKey p < capKey q ↔ RayCW p q := by
  refine ⟨ray_of_key hp hq, fun h => ?_⟩
  rcases lt_trichotomy (capKey p) (capKey q) with lt | eq | gt
  · exact lt
  · have he := (capKey_inj hp hq).mp eq
    subst q
    simp [RayCW, mul_comm] at h
    exact (h.1.not_ge h.2).elim
  · have rev := ray_of_key hq hp gt
    unfold RayCW at h rev
    rcases h with h | ⟨h, d⟩ <;> rcases rev with g | ⟨g, e⟩
    · grind
    · grind
    · grind
    · linarith

end Db666.D2Geometry

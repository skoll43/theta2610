import D2Hinge
import D2CapOrder

/-!
# D2-01. Cyclic order of directions under a change of chart

The order of three rays is read from the three oriented determinants.
At a hinge through the origin, a pair on the same side undergoes a
common linear map. When the third ray is across the hinge, the
determinant of this pair suffices to decide the cyclic order.
-/

namespace Db666.D2Geometry

open D2Plane

def CycleCW (p q r : Plane) : Prop :=
  (det p q < 0 ∧ det q r < 0) ∨ (det q r < 0 ∧ det r p < 0) ∨
  (det r p < 0 ∧ det p q < 0)

namespace CycleCW

variable {p q r : Plane}

theorem rotate (h : CycleCW p q r) : CycleCW q r p := by
  rcases h with h | h | h
  · exact .inr (.inr h)
  · exact .inl h
  · exact .inr (.inl h)

theorem map (h : CycleCW p q r) (L : PositiveFrame) :
    CycleCW (L.map p) (L.map q) (L.map r) := by
  simp only [CycleCW, L.det_map, (verticalScale_sign _ L.positive _).2.2]
  exact h

private def Mixed (x y z : ℝ) : Prop :=
  (0 ≤ x ∧ 0 ≤ y ∧ (0 < x ∨ 0 < y) ∧ z < 0) ∨
  (x ≤ 0 ∧ y ≤ 0 ∧ (x < 0 ∨ y < 0) ∧ 0 < z)

private theorem weighted {x y z : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (strict : 0 < x ∨ 0 < y) (hz : z < 0)
    (balance : x * det q r + y * det r p + z * det p q = 0) :
    CycleCW p q r ↔ det p q < 0 := by
  constructor
  · rintro (⟨hpq, _⟩ | ⟨hqr, hrp⟩ | ⟨_, hpq⟩)
    · exact hpq
    · by_contra! nonneg
      have hz' := mul_nonpos_of_nonpos_of_nonneg hz.le nonneg
      rcases strict with h | h
      · linarith [mul_neg_of_pos_of_neg h hqr, mul_nonpos_of_nonneg_of_nonpos hy hrp.le]
      · linarith [mul_neg_of_pos_of_neg h hrp, mul_nonpos_of_nonneg_of_nonpos hx hqr.le]
    · exact hpq
  · intro hpq
    by_cases hqr : det q r < 0
    · exact .inl ⟨hpq, hqr⟩
    refine .inr (.inr ⟨?_, hpq⟩)
    by_contra! hrp
    linarith [mul_nonneg hx (le_of_not_gt hqr), mul_nonneg hy hrp, mul_pos_of_neg_of_neg hz hpq]

private theorem mixed_iff (h : Mixed p.1 q.1 r.1) :
    CycleCW p q r ↔ det p q < 0 := by
  have eq : p.1 * det q r + q.1 * det r p + r.1 * det p q = 0 := by
    unfold det
    ring
  rcases h with ⟨hp, hq, strict, hr⟩ | ⟨hp, hq, strict, hr⟩
  · exact weighted hp hq strict hr eq
  · refine weighted (neg_nonneg.mpr hp) (neg_nonneg.mpr hq)
      (strict.imp neg_pos.mpr neg_pos.mpr) (neg_neg_of_pos hr) ?_
    simp only [neg_mul]
    linarith

private theorem common_det (m : ℝ)
    (h : (0 ≤ p.1 ∧ 0 ≤ q.1) ∨ (p.1 ≤ 0 ∧ q.1 ≤ 0)) :
    det ((Move.hinge 0 m).eval p) ((Move.hinge 0 m).eval q) = det p q := by
  simp only [Move.eval, det, sub_zero]
  rcases h with ⟨hp, hq⟩ | ⟨hp, hq⟩
  · rw [max_eq_right hp, max_eq_right hq]
    ring
  · simp [max_eq_left hp, max_eq_left hq]

private theorem mixed_hinge (h : CycleCW p q r) (m : ℝ) (s : Mixed p.1 q.1 r.1) :
    CycleCW ((Move.hinge 0 m).eval p) ((Move.hinge 0 m).eval q)
      ((Move.hinge 0 m).eval r) := by
  apply (mixed_iff (p := (Move.hinge 0 m).eval p) (q := (Move.hinge 0 m).eval q)
    (r := (Move.hinge 0 m).eval r) s).mpr
  rw [common_det m (s.imp (fun a => ⟨a.1, a.2.1⟩) (fun a => ⟨a.1, a.2.1⟩))]
  exact (mixed_iff s).mp h

theorem hinge (h : CycleCW p q r) (m : ℝ) :
    CycleCW ((Move.hinge 0 m).eval p) ((Move.hinge 0 m).eval q)
      ((Move.hinge 0 m).eval r) := by
  have sides : (0 ≤ p.1 ∧ 0 ≤ q.1 ∧ 0 ≤ r.1) ∨
      (p.1 ≤ 0 ∧ q.1 ≤ 0 ∧ r.1 ≤ 0) ∨
      Mixed p.1 q.1 r.1 ∨ Mixed q.1 r.1 p.1 ∨ Mixed r.1 p.1 q.1 := by
    unfold Mixed
    grind
  rcases sides with ⟨hp, hq, hr⟩ | ⟨hp, hq, hr⟩ | s | s | s
  · rw [CycleCW, common_det m (.inl ⟨hp, hq⟩), common_det m (.inl ⟨hq, hr⟩),
      common_det m (.inl ⟨hr, hp⟩)]
    exact h
  · rw [CycleCW, common_det m (.inr ⟨hp, hq⟩), common_det m (.inr ⟨hq, hr⟩),
      common_det m (.inr ⟨hr, hp⟩)]
    exact h
  · exact mixed_hinge h m s
  · exact (mixed_hinge h.rotate m s).rotate.rotate
  · exact (mixed_hinge h.rotate.rotate m s).rotate

end CycleCW
end Db666.D2Geometry

import D2Cyclic
import D2Word
import D2Stars

/-!
# Transport of the cyclic order at a vertex

Each safe segment issues from the same vertex. Away from a hinge line
all such segments have the same linear part. On the line the relative
directions undergo a hinge through the origin. The argument applies
successively to the moving vertex throughout a word.
-/

namespace Db666.D2Geometry

open D2Plane

namespace CycleCW

variable {p q r : Plane}

theorem scale (h : CycleCW p q r) {a b d : ℝ} (ha : 0 < a) (hb : 0 < b) (hd : 0 < d) :
    CycleCW (a • p) (b • q) (d • r) := by
  have pair {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (u v : Plane) :
      det (s • u) (t • v) < 0 ↔ det u v < 0 := by
    have eq : det (s • u) (t • v) = s * t * det u v := by
      simp only [det, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      ring
    rw [eq, (verticalScale_sign _ (mul_pos hs ht) _).2.2]
  simpa only [CycleCW, pair ha hb, pair hb hd, pair hd ha] using h

/-- Cut the cyclic order immediately after the positive horizontal ray. -/
theorem right (h : CycleCW (1, 0) p q) : RayCW p q := by
  simp only [CycleCW, det, one_mul, zero_mul, sub_zero, mul_zero, mul_one,
    zero_sub, neg_lt_zero] at h
  rcases h with ⟨hp, hpq⟩ | ⟨hpq, hq⟩ | ⟨hq, hp⟩
  · rcases lt_or_ge q.2 0 with hq | hq
    · exact .inr ⟨iff_of_true hp hq, hpq⟩
    · exact .inl ⟨hp, hq⟩
  · rcases lt_or_ge p.2 0 with hp | hp
    · exact .inl ⟨hp, hq.le⟩
    · exact .inr ⟨iff_of_false hp.not_gt hq.not_gt, hpq⟩
  · exact .inl ⟨hp, hq.le⟩

/-- At a leftward reference ray use a half turn before cutting the order. -/
theorem left (h : CycleCW (-1, 0) p q) : RayCW (-p) (-q) := by
  apply right
  simpa [CycleCW, det] using h

end CycleCW

variable {o p q r : Plane}

theorem Move.cycle (M : Move) (hp : M.Safe o p) (hq : M.Safe o q) (hr : M.Safe o r)
    (h : CycleCW (p - o) (q - o) (r - o)) :
    CycleCW (M.eval p - M.eval o) (M.eval q - M.eval o) (M.eval r - M.eval o) := by
  cases M with
  | affine L b =>
    have diff (u : Plane) :
        (Move.affine L b).eval u - (Move.affine L b).eval o = L.map (u - o) := by
      apply Prod.ext <;>
        simp only [Move.eval, PositiveFrame.map, Prod.fst_add, Prod.snd_add,
          Prod.fst_sub, Prod.snd_sub] <;> ring
    rw [diff, diff, diff]
    exact h.map L
  | hinge a m =>
    rcases lt_trichotomy o.1 a with ho | ho | ho
    · have diff {u : Plane} (safe : (Move.hinge a m).Safe o u) :
          (Move.hinge a m).eval u - (Move.hinge a m).eval o = u - o := by
        have hu : u.1 ≤ a := (safe.resolve_right fun s => ho.not_ge s.1).2
        simp [Move.eval, max_eq_left (sub_nonpos.mpr ho.le), max_eq_left (sub_nonpos.mpr hu)]
      rw [diff hp, diff hq, diff hr]
      exact h
    · have diff (u : Plane) : (Move.hinge a m).eval u - (Move.hinge a m).eval o =
          (Move.hinge 0 m).eval (u - o) := by
        apply Prod.ext <;> simp [Move.eval, ho]
        ring
      rw [diff, diff, diff]
      exact h.hinge m
    · have diff {u : Plane} (safe : (Move.hinge a m).Safe o u) :
          (Move.hinge a m).eval u - (Move.hinge a m).eval o =
            (PositiveFrame.shear m).map (u - o) := by
        have hu : a ≤ u.1 := (safe.resolve_left fun s => ho.not_ge s.1).2
        apply Prod.ext <;>
          simp [Move.eval, PositiveFrame.map, PositiveFrame.shear,
            max_eq_right (sub_nonneg.mpr ho.le), max_eq_right (sub_nonneg.mpr hu)]
        ring
      rw [diff hp, diff hq, diff hr]
      exact h.map (PositiveFrame.shear m)

theorem Word.cycle (W : Word) (hp : W.Safe o p) (hq : W.Safe o q) (hr : W.Safe o r)
    (h : CycleCW (p - o) (q - o) (r - o)) :
    CycleCW (W.eval p - W.eval o) (W.eval q - W.eval o) (W.eval r - W.eval o) := by
  induction W generalizing o p q r with
  | nil => exact h
  | cons M W ih =>
    rw [Word.Safe] at hp hq hr
    exact ih hp.2 hq.2 hr.2 (M.cycle hp.1 hq.1 hr.1 h)

end Db666.D2Geometry

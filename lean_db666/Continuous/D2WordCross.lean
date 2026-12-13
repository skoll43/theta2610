import D2Word

/-!
# A safe transverse crossing is regular

A safe segment can touch a hinge line at an interior parameter only if
the entire segment lies on that line. At a transverse crossing this is
impossible for the two segments together. Consequently each move acts
on both segments by the same affine map and preserves transversality.
-/

open Set

namespace Db666.D2Geometry

open D2Plane

private theorem weighted_zero {x y t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (le : (1 - t) * x + t * y ≤ 0) :
    x = 0 ∧ y = 0 := by
  have hp := sub_pos.mpr ht.2
  have u := mul_nonneg hp.le hx
  have v := mul_nonneg ht.1.le hy
  obtain ⟨ux, vy⟩ := (add_eq_zero_iff_of_nonneg u v).mp (le.antisymm (add_nonneg u v))
  exact ⟨(mul_eq_zero_iff_left hp.ne').mp ux, (mul_eq_zero_iff_left ht.1.ne').mp vy⟩

private theorem hinge_sides {a b : Plane} {x m t : ℝ}
    (safe : (Move.hinge x m).Safe a b) (ht : t ∈ Ioo (0 : ℝ) 1) :
    ((blend a b t).1 ≤ x → a.1 ≤ x ∧ b.1 ≤ x) ∧
    (x ≤ (blend a b t).1 → x ≤ a.1 ∧ x ≤ b.1) := by
  simp only [blend]
  rcases safe with ⟨ha, hb⟩ | ⟨ha, hb⟩
  · refine ⟨fun _ => ⟨ha, hb⟩, fun h => ?_⟩
    obtain ⟨u, v⟩ := weighted_zero ht (sub_nonneg.mpr ha) (sub_nonneg.mpr hb)
      (by linarith only [h])
    exact ⟨(sub_eq_zero.mp u).le, (sub_eq_zero.mp v).le⟩
  · refine ⟨fun h => ?_, fun _ => ⟨ha, hb⟩⟩
    obtain ⟨u, v⟩ := weighted_zero ht (sub_nonneg.mpr ha) (sub_nonneg.mpr hb)
      (by linarith only [h])
    exact ⟨(sub_eq_zero.mp u).le, (sub_eq_zero.mp v).le⟩

theorem Move.regular_and_transverse {a b c d : Plane} {t s : ℝ} (M : Move)
    (hab : M.Safe a b) (hcd : M.Safe c d) (ht : t ∈ Ioo (0 : ℝ) 1)
    (hs : s ∈ Ioo (0 : ℝ) 1) (eq : blend a b t = blend c d s)
    (tr : det (b - a) (d - c) ≠ 0) :
    M.Regular (blend a b t) ∧ det (M.eval b - M.eval a) (M.eval d - M.eval c) ≠ 0 := by
  cases M with
  | affine L z =>
    have diff (p q : Plane) : (affine L z).eval p - (affine L z).eval q = L.map (p - q) := by
      apply Prod.ext <;>
        simp only [eval, PositiveFrame.map, Prod.fst_add, Prod.snd_add, Prod.fst_sub,
          Prod.snd_sub] <;> ring
    refine ⟨trivial, ?_⟩
    rw [diff, diff, L.det_map]
    exact mul_ne_zero L.positive.ne' tr
  | hinge x m =>
    have ab := hinge_sides hab ht
    have cd := hinge_sides hcd hs
    rw [← eq] at cd
    constructor
    · intro on
      obtain ⟨a₁, b₁⟩ := ab.1 on.le
      obtain ⟨a₂, b₂⟩ := ab.2 on.ge
      obtain ⟨c₁, d₁⟩ := cd.1 on.le
      obtain ⟨c₂, d₂⟩ := cd.2 on.ge
      apply tr
      simp [det, a₁.antisymm a₂, b₁.antisymm b₂, c₁.antisymm c₂, d₁.antisymm d₂]
    · suffices det ((hinge x m).eval b - (hinge x m).eval a)
          ((hinge x m).eval d - (hinge x m).eval c) = det (b - a) (d - c) from
        this ▸ tr
      rcases le_total (blend a b t).1 x with h | h
      · obtain ⟨ha, hb⟩ := ab.1 h
        obtain ⟨hc, hd⟩ := cd.1 h
        simp [eval, max_eq_left (sub_nonpos.mpr ha), max_eq_left (sub_nonpos.mpr hb),
          max_eq_left (sub_nonpos.mpr hc), max_eq_left (sub_nonpos.mpr hd)]
      · obtain ⟨ha, hb⟩ := ab.2 h
        obtain ⟨hc, hd⟩ := cd.2 h
        simp only [eval, det, Prod.fst_sub, Prod.snd_sub,
          max_eq_right (sub_nonneg.mpr ha), max_eq_right (sub_nonneg.mpr hb),
          max_eq_right (sub_nonneg.mpr hc), max_eq_right (sub_nonneg.mpr hd)]
        ring

theorem Word.regular_of_cross {a b c d : Plane} {t s : ℝ} (W : Word)
    (hab : W.Safe a b) (hcd : W.Safe c d) (ht : t ∈ Ioo (0 : ℝ) 1)
    (hs : s ∈ Ioo (0 : ℝ) 1) (eq : blend a b t = blend c d s)
    (tr : det (b - a) (d - c) ≠ 0) : W.Regular (blend a b t) := by
  induction W generalizing a b c d with
  | nil => trivial
  | cons M W ih =>
    rw [Safe] at hab hcd
    obtain ⟨reg, trans⟩ := M.regular_and_transverse hab.1 hcd.1 ht hs eq tr
    rw [Regular, M.blend_eval hab.1 (Ioo_subset_Icc_self ht)]
    refine ⟨reg, ih hab.2 hcd.2 ?_ trans⟩
    rw [← M.blend_eval hab.1 (Ioo_subset_Icc_self ht),
      ← M.blend_eval hcd.1 (Ioo_subset_Icc_self hs), eq]

end Db666.D2Geometry

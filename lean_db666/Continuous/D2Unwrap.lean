import D2PortKey

/-!
Choose a cut in a finite set of cyclic coordinates. Start with the
smallest port key and add one period to each coordinate below its
coordinate. Finiteness then leaves a gap for the cut strictly between
the last and first points.
-/

open Set

namespace Db666.D2Geometry

private theorem least_key {α : Type} [Finite α] [Nonempty α]
    {k : α → PortKey} (inj : Function.Injective k) :
    ∃ m, ∀ x, x ≠ m → (k m).lt (k x) := by
  let _ : LE PortKey := ⟨fun x y => x = y ∨ x.lt y⟩
  let _ : IsTrans PortKey (· ≤ ·) := by
    constructor
    rintro x y z (rfl | h) (rfl | g)
    · exact .inl rfl
    · exact .inr g
    · exact .inr h
    · exact .inr (PortKey.lt_trans h g)
  obtain ⟨m, _, minimal⟩ := Set.Finite.exists_minimalFor k univ finite_univ univ_nonempty
  refine ⟨m, fun x ne => ?_⟩
  rcases PortKey.lt_trichotomy (k m) (k x) with lt | eq | gt
  · exact lt
  · exact False.elim (ne (inj eq.symm))
  · exact (minimal (mem_univ x) (.inr gt)).resolve_left (inj.ne ne.symm)

private noncomputable def liftAfter (L p x : ℝ) : ℝ := if x < p then x + L else x

private theorem liftAfter_lt {L p x y : ℝ} (hx : x ∈ Ico 0 L) (hy : y ∈ Ico 0 L)
    (nx : x ≠ p) (ny : y ≠ p) :
    liftAfter L p x < liftAfter L p y ↔
      (p < x ∧ x < y) ∨ (x < y ∧ y < p) ∨ (y < p ∧ p < x) := by
  have xy : x < y + L := hx.2.trans_le (le_add_of_nonneg_left hy.1)
  have yx : y < x + L := hy.2.trans_le (le_add_of_nonneg_left hx.1)
  unfold liftAfter
  rcases lt_or_gt_of_ne nx with l | l <;> rcases lt_or_gt_of_ne ny with r | r <;>
    simp [l, l.not_gt, r, r.not_gt, xy, yx.not_gt]

theorem unwrap_keys {α : Type} [Finite α] {k : α → PortKey} {g : α → ℝ} {L : ℝ}
    (pos : 0 < L) (inj : Function.Injective k) (ginj : Function.Injective g)
    (range : ∀ x, g x ∈ Ico 0 L)
    (cycle : ∀ x y z, x ≠ y → y ≠ z → z ≠ x →
      (PortKey.cw (k x) (k y) (k z) ↔
        (g x < g y ∧ g y < g z) ∨ (g y < g z ∧ g z < g x) ∨ (g z < g x ∧ g x < g y))) :
    ∃ (a : ℝ) (u : α → ℝ), (∀ x, a < u x ∧ u x < a + L) ∧
      (∀ x, u x = g x ∨ u x = g x + L) ∧
      (∀ x y, (k x).lt (k y) ↔ u x < u y) := by
  cases isEmpty_or_nonempty α with
  | inl empty =>
    exact ⟨0, g, fun x => empty.elim x, fun x => empty.elim x, fun x => empty.elim x⟩
  | inr nonempty =>
    obtain ⟨m, least⟩ := least_key inj
    let u (x : α) := liftAfter L (g m) (g x)
    have um : u m = g m := by simp [u, liftAfter]
    have bounds (x : α) : g m ≤ u x ∧ u x < g m + L := by
      by_cases eq : x = m
      · rw [eq, um]
        exact ⟨le_rfl, lt_add_of_pos_right _ pos⟩
      unfold u liftAfter
      split
      · rename_i h
        exact ⟨(range m).2.le.trans (le_add_of_nonneg_left (range x).1),
          add_lt_add_left h L⟩
      · exact ⟨le_of_not_gt (by assumption),
          (range x).2.trans_le (le_add_of_nonneg_left (range m).1)⟩
    have first (x : α) (ne : x ≠ m) : u m < u x := by
      rw [um]
      unfold u liftAfter
      split
      · exact (range m).2.trans_le (le_add_of_nonneg_left (range x).1)
      · exact (le_of_not_gt (by assumption)).lt_of_ne (ginj.ne ne.symm)
    obtain ⟨last, greatest⟩ := Finite.exists_max u
    obtain ⟨a, gap, start⟩ := exists_between (sub_lt_iff_lt_add.mpr (bounds last).2)
    refine ⟨a, u, fun x => ⟨start.trans_le (bounds x).1,
      (greatest x).trans_lt (sub_lt_iff_lt_add.mp gap)⟩, ?_, ?_⟩
    · intro x
      unfold u liftAfter
      split <;> simp
    · intro x y
      by_cases eq : x = y
      · subst y
        exact iff_of_false (fun h => PortKey.lt_asymm h h) (lt_irrefl _)
      by_cases xm : x = m
      · subst x
        exact iff_of_true (least y (Ne.symm eq)) (first y (Ne.symm eq))
      by_cases ym : y = m
      · subst y
        exact iff_of_false (PortKey.lt_asymm (least x eq)) (first x eq).not_gt
      have cmp := cycle m x y (Ne.symm xm) eq ym
      have lin := liftAfter_lt (range x) (range y) (ginj.ne xm) (ginj.ne ym)
      simpa only [PortKey.cw, least x xm, PortKey.lt_asymm (least y ym), true_and,
        and_false, false_and, or_false] using cmp.trans lin.symm

end Db666.D2Geometry

import D2FiniteImage

/-!
# Splitting one affine block at a hinge

If the two endpoints lie on opposite sides of a hinge, the first
coordinate takes the hinge value somewhere on the block. Splitting
there keeps every regular interior point inside one of the new blocks.
An empty interval produces no blocks.
-/

open Set
open scoped unitInterval

namespace Db666.D2Geometry

open D2Plane

namespace LinearOn

variable {f : I → Plane} {a b : I}

private theorem split_unsafe (h : LinearOn f a b) (hab : a ≤ b) (m : Move)
    (unsafeEnds : ¬ m.Safe (f a) (f b)) :
    ∃ u ∈ Icc a b, m.Safe (f a) (f u) ∧ m.Safe (f u) (f b) ∧ ¬ m.Regular (f u) := by
  cases m with
  | affine => exact (unsafeEnds trivial).elim
  | hinge x k =>
    have cont : ContinuousOn (fun t => (f t).1) (Icc a b) := by
      obtain ⟨p, v, line⟩ := h
      have hc : Continuous (fun t : I => p.1 + (t : ℝ) * v.1) :=
        continuous_const.add (continuous_subtype_val.mul continuous_const)
      exact hc.continuousOn.congr fun t ht => congrArg Prod.fst (line t ht)
    have mid : x ∈ (fun t => (f t).1) '' Icc a b := by
      rcases le_total (f a).1 x with lo | hi
      · exact intermediate_value_Icc hab cont
          ⟨lo, le_of_not_ge fun h => unsafeEnds (.inl ⟨lo, h⟩)⟩
      · exact intermediate_value_Icc' hab cont
          ⟨le_of_not_ge fun h => unsafeEnds (.inr ⟨hi, h⟩), hi⟩
    obtain ⟨u, hu, eq⟩ := mid
    change (f u).1 = x at eq
    refine ⟨u, hu, ?_, ?_, fun regular => regular eq⟩
    · exact (le_total (f a).1 x).imp (fun lo => ⟨lo, eq.le⟩) (fun hi => ⟨hi, eq.ge⟩)
    · exact (le_total (f b).1 x).imp (fun lo => ⟨eq.le, lo⟩) (fun hi => ⟨eq.ge, hi⟩)

theorem oneMove_bounded (h : LinearOn f a b) (m : Move) :
    ∃ s : Finset (I × I), s.card ≤ 2 ∧
      (∀ x ∈ s, x.1 ∈ Icc a b ∧ x.2 ∈ Icc a b ∧ m.Safe (f x.1) (f x.2)) ∧
      (∀ t ∈ Icc a b, ∃ x ∈ s, t ∈ Icc x.1 x.2) ∧
      (∀ t ∈ Ioo a b, m.Regular (f t) → ∃ x ∈ s, t ∈ Ioo x.1 x.2) := by
  by_cases hab : a ≤ b
  · have ha := left_mem_Icc.mpr hab
    have hb := right_mem_Icc.mpr hab
    by_cases safe : m.Safe (f a) (f b)
    · refine ⟨{(a,b)}, by simp, ?_, ?_, ?_⟩
      · intro x hx
        obtain rfl := Finset.mem_singleton.mp hx
        exact ⟨ha, hb, safe⟩
      · exact fun t ht => ⟨(a,b), by simp, ht⟩
      · exact fun t ht _ => ⟨(a,b), by simp, ht⟩
    obtain ⟨u, hu, left, right, crease⟩ := h.split_unsafe hab m safe
    refine ⟨{(a,u), (u,b)}, ?_, ?_, ?_, ?_⟩
    · simpa only [Finset.card_singleton] using Finset.card_insert_le (a,u) {(u,b)}
    · intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact ⟨ha, hu, left⟩
      · exact ⟨hu, hb, right⟩
    · intro t ht
      rcases le_total t u with lo | hi
      · exact ⟨(a,u), by simp, ht.1, lo⟩
      · exact ⟨(u,b), by simp, hi, ht.2⟩
    · intro t ht regular
      have ne : t ≠ u := fun eq => crease (eq ▸ regular)
      rcases lt_or_gt_of_ne ne with lo | hi
      · exact ⟨(a,u), by simp, ht.1, lo⟩
      · exact ⟨(u,b), by simp, hi, ht.2⟩
  · refine ⟨∅, by simp, by simp, ?_, ?_⟩
    · exact fun _ ht => (hab (ht.1.trans ht.2)).elim
    · exact fun _ ht => (hab (ht.1.trans ht.2).le).elim

theorem oneMove (h : LinearOn f a b) (m : Move) :
    ∃ s : Finset (I × I),
      (∀ x ∈ s, x.1 ∈ Icc a b ∧ x.2 ∈ Icc a b ∧ m.Safe (f x.1) (f x.2)) ∧
      (∀ t ∈ Icc a b, ∃ x ∈ s, t ∈ Icc x.1 x.2) ∧
      (∀ t ∈ Ioo a b, m.Regular (f t) → ∃ x ∈ s, t ∈ Ioo x.1 x.2) := by
  obtain ⟨s, _, hs⟩ := h.oneMove_bounded m
  exact ⟨s, hs⟩

end LinearOn
end Db666.D2Geometry

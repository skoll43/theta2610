import R3Extensions

/-!
# Coordinate clocks near a corner

Extend the scalar reading of each positive semiaxis independently,
allowing reversal of either coordinate. Postcomposition with the two
inverse clocks fixes short initial segments of both axes pointwise and
preserves both coordinate zero sets everywhere.
-/

open Set Filter Topology

namespace Db666.R3

open D2Plane

private theorem increasing_clock {f : ℝ → ℝ} (ct : Continuous f) (z : f 0 = 0)
    {r : ℝ} (pos : 0 < r) (inc : StrictMonoOn f (Icc 0 r)) :
    ∃ H : ℝ ≃ₜ ℝ, H 0 = 0 ∧ ∀ᶠ x : ℝ in 𝓝[≥] 0, H x = f x := by
  let k := fun x : ℝ => if x < 0 then x else if r < x then f r + (x - r) else f x
  have left {x : ℝ} (hx : x < 0) : k x = x := ite_eq_left hx
  have mid {x : ℝ} (hx : x ∈ Icc 0 r) : k x = f x := by
    simp only [k, ite_eq_right hx.1.not_gt, ite_eq_right hx.2.not_gt]
  have right {x : ℝ} (hx : r < x) : k x = f r + (x - r) := by
    simp only [k, ite_eq_right (pos.trans hx).not_gt, ite_eq_left hx]
  have high : 0 < f r :=
    z.symm.trans_lt (inc (left_mem_Icc.mpr pos.le) (right_mem_Icc.mpr pos.le) pos)
  have mono : StrictMono k := by
    intro x y xy
    rcases lt_or_ge y 0 with hy | hy
    · rw [left (xy.trans hy), left hy]
      exact xy
    rcases lt_or_ge r x with hx | hx
    · rw [right hx, right (hx.trans xy)]
      linarith
    rcases lt_or_ge x 0 with neg | xp
    · rw [left neg]
      rcases lt_or_ge r y with ry | yr
      · rw [right ry]
        linarith
      rw [mid ⟨hy, yr⟩]
      exact neg.trans_le (z.symm.trans_le
        (inc.monotoneOn (left_mem_Icc.mpr pos.le) ⟨hy, yr⟩ hy))
    rw [mid ⟨xp, hx⟩]
    rcases lt_or_ge r y with ry | yr
    · rw [right ry]
      exact lt_of_le_of_lt (inc.monotoneOn ⟨xp, hx⟩ (right_mem_Icc.mpr pos.le) hx)
        (lt_add_of_pos_right _ (sub_pos.mpr ry))
    rw [mid ⟨hy, yr⟩]
    exact inc ⟨xp, hx⟩ ⟨hy, yr⟩ xy
  have onto : Function.Surjective k := by
    intro y
    rcases lt_or_ge y 0 with h | h
    · exact ⟨y, left h⟩
    rcases lt_or_ge (f r) y with h' | h'
    · refine ⟨r + (y - f r), ?_⟩
      rw [right (lt_add_of_pos_right _ (sub_pos.mpr h'))]
      ring
    obtain ⟨x, hx, eq⟩ := intermediate_value_Icc pos.le ct.continuousOn
      (show y ∈ Icc (f 0) (f r) from ⟨z.trans_le h, h'⟩)
    exact ⟨x, (mid hx).trans eq⟩
  refine ⟨(mono.orderIsoOfSurjective k onto).toHomeomorph,
    (mid (left_mem_Icc.mpr pos.le)).trans z, ?_⟩
  exact (eventually_mem_set.mpr (Icc_mem_nhdsGE pos)).mono fun _ hx => mid hx

/-- Extend a one-sided local clock to a homeomorphism of the line. -/
theorem axis_clock (f : ℝ → ℝ) (ct : Continuous f) (z : f 0 = 0)
    (inj : ∃ r : ℝ, 0 < r ∧ InjOn f (Icc 0 r)) :
    ∃ H : ℝ ≃ₜ ℝ, H 0 = 0 ∧ ∀ᶠ x : ℝ in 𝓝[≥] 0, H x = f x := by
  obtain ⟨r, pos, hi⟩ := inj
  rcases le_total (f 0) (f r) with up | down
  · exact increasing_clock ct z pos
      (ContinuousOn.strictMonoOn_of_injOn_Icc pos.le up ct.continuousOn hi)
  have anti := ContinuousOn.strictAntiOn_of_injOn_Icc pos.le down ct.continuousOn hi
  obtain ⟨H, zero, eq⟩ := increasing_clock (f := fun x => -f x) ct.neg
    (by rw [z, neg_zero]) pos anti.neg
  refine ⟨H.trans (Homeomorph.neg ℝ), ?_, ?_⟩
  · change -H 0 = 0
    rw [zero, neg_zero]
  filter_upwards [eq] with x hx
  change -H x = f x
  rw [hx, neg_neg]

/-- Normalize the parametrizations of both positive semiaxes without
changing the inverse image of either full coordinate axis. -/
theorem fix_positive_axes (H : Plane ≃ₜ Plane) (z : H 0 = 0)
    (hor : ∀ᶠ s : ℝ in 𝓝[≥] 0, (H (s,0)).2 = 0)
    (vert : ∀ᶠ s : ℝ in 𝓝[≥] 0, (H (0,s)).1 = 0) :
    ∃ K : Plane ≃ₜ Plane, K 0 = 0 ∧
      (∀ᶠ s : ℝ in 𝓝[≥] 0, K (s,0) = (s,0)) ∧
      (∀ᶠ s : ℝ in 𝓝[≥] 0, K (0,s) = (0,s)) ∧
      (∀ p, ((K p).1 = 0 ↔ (H p).1 = 0) ∧ ((K p).2 = 0 ↔ (H p).2 = 0)) := by
  let f := fun s : ℝ => (H (s,0)).1
  let g := fun s : ℝ => (H (0,s)).2
  have fi : ∃ r : ℝ, 0 < r ∧ InjOn f (Icc 0 r) := by
    obtain ⟨r, pos, small⟩ := mem_nhdsGE_iff_exists_Icc_subset.mp hor
    refine ⟨r, pos, fun x hx y hy eq => ?_⟩
    exact congrArg Prod.fst (H.injective (Prod.ext eq ((small hx).trans (small hy).symm)))
  have gi : ∃ r : ℝ, 0 < r ∧ InjOn g (Icc 0 r) := by
    obtain ⟨r, pos, small⟩ := mem_nhdsGE_iff_exists_Icc_subset.mp vert
    refine ⟨r, pos, fun x hx y hy eq => ?_⟩
    exact congrArg Prod.snd (H.injective (Prod.ext ((small hx).trans (small hy).symm) eq))
  obtain ⟨F, fz, hf⟩ := axis_clock f
    (H.continuous.comp (continuous_id.prodMk continuous_const)).fst (congrArg Prod.fst z) fi
  obtain ⟨G, gz, hg⟩ := axis_clock g
    (H.continuous.comp (continuous_const.prodMk continuous_id)).snd (congrArg Prod.snd z) gi
  let K := H.trans (F.symm.prodCongr G.symm)
  have first (p : Plane) (s : ℝ) : (K p).1 = s ↔ (H p).1 = F s := F.symm_apply_eq
  have second (p : Plane) (s : ℝ) : (K p).2 = s ↔ (H p).2 = G s := G.symm_apply_eq
  have zero (p : Plane) :
      ((K p).1 = 0 ↔ (H p).1 = 0) ∧ ((K p).2 = 0 ↔ (H p).2 = 0) := by
    rw [first, second, fz, gz]
    exact ⟨Iff.rfl, Iff.rfl⟩
  refine ⟨K, Prod.ext ((zero 0).1.mpr (congrArg Prod.fst z))
    ((zero 0).2.mpr (congrArg Prod.snd z)), ?_, ?_, zero⟩
  · filter_upwards [hf, hor] with s eq flat
    exact Prod.ext ((first _ s).mpr eq.symm) ((zero _).2.mpr flat)
  · filter_upwards [hg, vert] with s eq flat
    exact Prod.ext ((zero _).1.mpr flat) ((second _ s).mpr eq.symm)

end Db666.R3

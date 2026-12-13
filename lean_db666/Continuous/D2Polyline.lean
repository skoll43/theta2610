import D2Shear

/-!
# One-sided directions of polygonal paths

The closed parameter intervals may overlap, and their enumeration need
not follow the path. Finiteness of the cover gives a nontrivial linear
piece in every available direction, including at subdivision points.
-/

open Set Filter Topology
open scoped unitInterval

namespace Db666.D2Geometry

open D2Plane

def LinearOn (f : I → Plane) (a b : I) : Prop :=
  ∃ p v : Plane, ∀ z ∈ Icc a b, f z = (p.1 + (z : ℝ) * v.1, p.2 + (z : ℝ) * v.2)

structure Polyline (f : I → Plane) where
  blocks : Finset (I × I)
  cover : ∀ t, ∃ b ∈ blocks, t ∈ Icc b.1 b.2
  linear : ∀ b ∈ blocks, LinearOn f b.1 b.2

namespace Polyline

variable {f : I → Plane}

/-- Choose a point just above t before any new interval starts.
The block covering that point already covers t. -/
private theorem block_above {α β : Type} [LinearOrder α] [DenselyOrdered α]
    [TopologicalSpace α] [OrderTopology α] (blocks : Finset β) (lo hi : β → α)
    (cover : ∀ z, ∃ u ∈ blocks, z ∈ Icc (lo u) (hi u)) {t b : α} (ht : t < b) :
    ∃ u ∈ blocks, lo u ≤ t ∧ t < hi u := by
  have near : ∀ᶠ z in 𝓝 t, ∀ u ∈ blocks, lo u ≤ z → lo u ≤ t := by
    apply blocks.eventually_all.mpr
    intro u _
    rcases le_or_gt (lo u) t with h | h
    · exact Eventually.of_forall fun _ _ => h
    · filter_upwards [Iio_mem_nhds h] with z hz hle using (not_le_of_gt hz hle).elim
  obtain ⟨w, hw, gap⟩ := exists_Ico_subset_of_mem_nhds near ⟨b, ht⟩
  obtain ⟨z, htz, hzw⟩ := exists_between hw
  obtain ⟨u, hu, hl, hr⟩ := cover z
  exact ⟨u, hu, gap ⟨htz.le, hzw⟩ u hu hl, htz.trans_le hr⟩

theorem rightBlock (D : Polyline f) {t b : I} (ht : t < b) :
    ∃ u ∈ D.blocks, u.1 ≤ t ∧ t < u.2 :=
  block_above D.blocks Prod.fst Prod.snd D.cover ht

theorem leftBlock (D : Polyline f) {t b : I} (ht : b < t) :
    ∃ u ∈ D.blocks, u.1 < t ∧ t ≤ u.2 := by
  have cover : ∀ z : Iᵒᵈ, ∃ u ∈ D.blocks, z ∈ Icc (α := Iᵒᵈ) u.2 u.1 := by
    intro z
    obtain ⟨u, hu, hl, hr⟩ := D.cover z
    exact ⟨u, hu, hr, hl⟩
  obtain ⟨u, hu, hr, hl⟩ :=
    block_above (α := Iᵒᵈ) D.blocks Prod.snd Prod.fst cover (t := t) (b := b) ht
  exact ⟨u, hu, hl, hr⟩

theorem startBlock (D : Polyline f) : ∃ b ∈ D.blocks, b.1 = 0 ∧ 0 < b.2 := by
  obtain ⟨b, hb, hl, hr⟩ := D.rightBlock (show (0 : I) < 1 from zero_lt_one)
  exact ⟨b, hb, le_antisymm hl b.1.2.1, hr⟩

theorem endBlock (D : Polyline f) : ∃ b ∈ D.blocks, b.2 = 1 ∧ b.1 < 1 := by
  obtain ⟨b, hb, hl, hr⟩ := D.leftBlock (show (0 : I) < 1 from zero_lt_one)
  exact ⟨b, hb, le_antisymm b.2.2.2 hr, hl⟩

theorem right (D : Polyline f) {t b : I} (ht : t < b) :
    ∃ w ∈ Ioc t b, ∃ d : Plane, ∀ z ∈ Icc t w,
      f z = ((f t).1 + ((z : ℝ) - t) * d.1, (f t).2 + ((z : ℝ) - t) * d.2) := by
  obtain ⟨u, hu, hl, hr⟩ := D.rightBlock ht
  obtain ⟨p, v, line⟩ := D.linear u hu
  refine ⟨min u.2 b, ⟨lt_min hr ht, min_le_right ..⟩, v, ?_⟩
  intro z hz
  rw [line z (Icc_subset_Icc hl (min_le_left ..) hz), line t ⟨hl, hr.le⟩]
  apply Prod.ext <;> dsimp <;> ring

theorem left (D : Polyline f) {t b : I} (ht : b < t) :
    ∃ w ∈ Ico b t, ∃ d : Plane, ∀ z ∈ Icc w t,
      f z = ((f t).1 + ((t : ℝ) - z) * d.1, (f t).2 + ((t : ℝ) - z) * d.2) := by
  obtain ⟨u, hu, hl, hr⟩ := D.leftBlock ht
  obtain ⟨p, v, line⟩ := D.linear u hu
  refine ⟨max u.1 b, ⟨le_max_right .., max_lt hl ht⟩, (-v.1, -v.2), ?_⟩
  intro z hz
  rw [line z (Icc_subset_Icc (le_max_left ..) hr hz), line t ⟨hl.le, hr⟩]
  apply Prod.ext <;> dsimp <;> ring

end Polyline
end Db666.D2Geometry

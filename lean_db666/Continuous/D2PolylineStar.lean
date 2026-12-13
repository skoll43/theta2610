import D2StarDistance

/-!
At any point, a neighbourhood excludes every closed block that misses
the point. The remaining blocks are convex, so each contains the whole
segment from the point to any nearby point of that block.
-/

open Set Filter Topology
open scoped unitInterval

namespace Db666.D2Geometry

open D2Plane

theorem LocalStar.union {K L : Set Plane} {p : Plane} (h : LocalStar K p)
    (k : LocalStar L p) : LocalStar (K ∪ L) p := by
  filter_upwards [h, k] with q hq kq hmem a ha
  exact hmem.imp (fun e => hq e a ha) (fun e => kq e a ha)

theorem LinearOn.convex_image {f : I → Plane} {a b : I} (line : LinearOn f a b) :
    Convex ℝ (f '' Icc a b) := by
  rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩ r s hr hs eq
  have inside : r * (u : ℝ) + s * (v : ℝ) ∈ Icc (a : ℝ) b :=
    convex_Icc (𝕜 := ℝ) (a : ℝ) (b : ℝ) (show (u : ℝ) ∈ Icc (a : ℝ) b from hu)
      (show (v : ℝ) ∈ Icc (a : ℝ) b from hv) hr hs eq
  let z : I := ⟨r * (u : ℝ) + s * (v : ℝ),
    ⟨a.2.1.trans inside.1, inside.2.trans b.2.2⟩⟩
  have hz : z ∈ Icc a b := inside
  refine ⟨z, hz, ?_⟩
  obtain ⟨p, d, h⟩ := line
  rw [h z hz, h u hu, h v hv]
  have coeff : r = 1 - s := by linarith
  apply Prod.ext <;> simp [z, coeff] <;> ring

private theorem star_block {K : Set Plane} (closed : IsClosed K) (convex : Convex ℝ K)
    (p : Plane) : LocalStar K p := by
  by_cases hp : p ∈ K
  · refine Eventually.of_forall fun q hq a ha => ?_
    have h := convex hp hq (sub_nonneg.mpr ha.2) ha.1 (sub_add_cancel 1 a)
    rw [smul_sub, ← add_sub_assoc]
    rwa [sub_smul, one_smul, sub_add_eq_add_sub] at h
  · filter_upwards [closed.isOpen_compl.mem_nhds hp] with q hq hmem
    exact (hq hmem).elim

theorem Polyline.star {f : I → Plane} (D : Polyline f) (hf : Continuous f)
    (p : Plane) : LocalStar (range f) p := by
  have all : ∀ᶠ q in 𝓝 p, ∀ b ∈ D.blocks, q ∈ f '' Icc b.1 b.2 →
      ∀ a ∈ Icc (0 : ℝ) 1, p + a • (q - p) ∈ f '' Icc b.1 b.2 :=
    D.blocks.eventually_all.mpr fun b hb =>
      star_block (isCompact_Icc.image hf).isClosed (D.linear b hb).convex_image p
  filter_upwards [all] with q hq
  rintro ⟨t, rfl⟩ a ha
  obtain ⟨b, hb, ht⟩ := D.cover t
  exact image_subset_range _ _ (hq b hb ⟨t, ht, rfl⟩ a ha)

end Db666.D2Geometry

import D2Mesh
import D2Capsule

/-!
# Bands along a simple polygonal arc

List all block endpoints in parameter order, including both terminals.
Consecutive nodes span affine pieces. Two nonconsecutive pieces have
disjoint compact images, so one range of positive widths keeps every
such pair of capsules disjoint.
-/

open Set Filter Topology
open scoped unitInterval

namespace Db666.D2Geometry

open D2Plane

/-- Index the mesh by natural numbers. Values above the last index play
no role in the chain. -/
private theorem enumerate_nodes {s : Finset I} (hz : (0 : I) ∈ s) (ho : (1 : I) ∈ s) :
    ∃ (n : ℕ) (t : ℕ → I), 0 < n ∧ t 0 = 0 ∧ t n = 1 ∧
      (∀ i j, i < j → j ≤ n → t i < t j) ∧
      ∀ i, i < n → Consecutive s (t i) (t (i + 1)) := by
  have card : 1 < s.card := Finset.one_lt_card.mpr ⟨0, hz, 1, ho, zero_ne_one⟩
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (show s.card ≠ 0 by omega)
  let e := s.orderIsoOfFin hn
  let t : ℕ → I := fun i => if h : i ≤ n then (e ⟨i, Nat.lt_succ_of_le h⟩).val else 1
  have val (i : ℕ) (hi : i ≤ n) : t i = (e ⟨i, Nat.lt_succ_of_le hi⟩).val :=
    dite_eq_left hi
  have mono (i j : ℕ) (lt : i < j) (le : j ≤ n) : t i < t j := by
    rw [val i (lt.le.trans le), val j le]
    exact e.strictMono (Fin.mk_lt_mk.mpr lt)
  refine ⟨n, t, by omega, ?_, ?_, mono, ?_⟩
  · apply le_antisymm _ unitInterval.nonneg'
    rw [val 0 (Nat.zero_le _)]
    exact (e.le_symm_apply (y := ⟨0, hz⟩)).mp (Nat.zero_le _)
  · apply le_antisymm unitInterval.le_one'
    rw [val n le_rfl]
    exact (e.symm_apply_le (y := ⟨1, ho⟩)).mp (Nat.le_of_lt_succ (e.symm ⟨1, ho⟩).isLt)
  · intro i hi
    have gap := mono i (i + 1) (Nat.lt_succ_self i) hi
    rw [val i hi.le, val (i + 1) hi] at gap ⊢
    refine ⟨(e _).property, (e _).property, gap, ?_⟩
    intro z hz' between
    have lo : i < (e.symm ⟨z, hz'⟩).val :=
      (e.lt_symm_apply (x := ⟨i, Nat.lt_succ_of_le hi.le⟩) (y := ⟨z, hz'⟩)).mpr between.1
    have hi' : (e.symm ⟨z, hz'⟩).val < i + 1 :=
      (e.symm_apply_lt (x := ⟨i + 1, Nat.succ_lt_succ hi⟩) (y := ⟨z, hz'⟩)).mpr between.2
    omega

/-- A common lower bound for distances is attained on the compact product. -/
theorem thick_disjoint {K L : Set Plane} (hk : IsCompact K) (hl : IsCompact L)
    (disj : Disjoint K L) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), Disjoint (thick K r) (thick L r) := by
  rcases eq_empty_or_nonempty K with rfl | nk
  · exact Eventually.of_forall fun r => by simp [thick]
  rcases eq_empty_or_nonempty L with rfl | nl
  · exact Eventually.of_forall fun r => by simp [thick]
  obtain ⟨⟨p,q⟩, ⟨hp,hq⟩, least⟩ :=
    (hk.prod hl).exists_isMinOn (nk.prod nl) continuous_dist.continuousOn
  have ne : p ≠ q := fun eq => Set.disjoint_left.mp disj hp (eq.symm ▸ hq)
  have pos := half_pos (dist_pos.mpr ne)
  filter_upwards [Ioo_mem_nhdsGT pos] with r hr
  rw [Set.disjoint_left]
  rintro z ⟨x, hx, zx⟩ ⟨y, hy, zy⟩
  have low : dist p q ≤ dist x y := isMinOn_iff.mp least (x, y) ⟨hx, hy⟩
  have high : dist x y ≤ r + r := (dist_triangle_left x y z).trans
    (add_le_add (Metric.mem_closedBall.mp zx) (Metric.mem_closedBall.mp zy))
  linarith [hr.2]

private theorem cover_nodes {t : ℕ → I} (start : t 0 = 0) (z : I) :
    ∀ k, z ≤ t k → z = t 0 ∨ ∃ i < k, z ∈ Icc (t i) (t (i + 1)) := by
  intro k
  induction k with
  | zero =>
    intro le
    exact .inl (le_antisymm le (start.symm ▸ unitInterval.nonneg'))
  | succ k ih =>
    intro le
    rcases le_or_gt z (t k) with hz | hz
    · rcases ih hz with first | ⟨i, hi, mem⟩
      · exact .inl first
      · exact .inr ⟨i, Nat.lt_succ_of_lt hi, mem⟩
    · exact .inr ⟨k, Nat.lt_succ_self k, hz.le, le⟩

theorem Polyline.chain {f : I → Plane} (D : Polyline f) (hf : Continuous f)
    (inj : Function.Injective f) :
    ∃ (n : ℕ) (v : ℕ → Plane), 0 < n ∧ v 0 = f 0 ∧ v n = f 1 ∧
      (∀ r : ℝ, thick (range f) r = Metric.closedBall (v 0) r ∪
        ⋃ i, ⋃ (_ : i < n), capsule (v i) (v (i + 1)) r) ∧
      (∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ i j : ℕ, i + 1 < j → j < n →
        Disjoint (capsule (v i) (v (i + 1)) r) (capsule (v j) (v (j + 1)) r)) := by
  let s : Finset I := insert 0 (insert 1 (D.blocks.image Prod.fst ∪ D.blocks.image Prod.snd))
  have nodes : ∀ u ∈ D.blocks, u.1 ∈ s ∧ u.2 ∈ s := by
    intro u hu
    simp only [s, Finset.mem_insert, Finset.mem_union]
    exact ⟨.inr (.inr (.inl (Finset.mem_image_of_mem _ hu))),
      .inr (.inr (.inr (Finset.mem_image_of_mem _ hu)))⟩
  obtain ⟨n, t, pos, start, last, mono, step⟩ :=
    enumerate_nodes (s := s) (by simp [s]) (by simp [s])
  let v := f ∘ t
  let block (i : ℕ) := f '' Icc (t i) (t (i + 1))
  have eq (i : ℕ) (hi : i < n) (r : ℝ) :
      thick (block i) r = capsule (v i) (v (i + 1)) r :=
    ((step i hi).linear D nodes).thick_eq (step i hi).2.2.1.le r
  refine ⟨n, v, pos, congrArg f start, congrArg f last, ?_, ?_⟩
  · intro r
    ext x
    simp only [Set.mem_union, Set.mem_iUnion]
    constructor
    · rintro ⟨_, ⟨z, rfl⟩, hx⟩
      rcases cover_nodes start z n (by rw [last]; exact unitInterval.le_one') with
        rfl | ⟨i, hi, mem⟩
      · exact .inl hx
      · refine .inr ⟨i, hi, ?_⟩
        rw [← eq i hi]
        exact ⟨f z, ⟨z, mem, rfl⟩, hx⟩
    · rintro (hx | ⟨i, hi, hx⟩)
      · exact ⟨v 0, ⟨t 0, rfl⟩, hx⟩
      · rw [← eq i hi] at hx
        obtain ⟨y, ⟨z, _, hzy⟩, hy⟩ := hx
        exact ⟨y, ⟨z, hzy⟩, hy⟩
  · have pairs : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ i j : Fin n, i.val + 1 < j.val →
        Disjoint (thick (block i.val) r) (thick (block j.val) r) := by
      refine eventually_all.mpr fun i => eventually_all.mpr fun j =>
        eventually_imp_distrib_left.mpr fun gap => ?_
      have compact (k : ℕ) : IsCompact (block k) := isCompact_Icc.image hf
      apply thick_disjoint (compact i.val) (compact j.val)
      apply Set.disjoint_image_of_injective inj
      exact Set.disjoint_left.mpr fun _ h₁ h₂ =>
        (mono _ _ gap j.isLt.le).not_ge (h₂.1.trans h₁.2)
    filter_upwards [pairs] with r allPairs i j gap hj
    have hi : i < n := by omega
    rw [← eq i hi, ← eq j hj]
    exact allPairs ⟨i, hi⟩ ⟨j, hj⟩ gap

end Db666.D2Geometry

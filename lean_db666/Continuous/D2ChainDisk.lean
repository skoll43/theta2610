import D2Glue
import D2Capsule

/-!
A chain of capsules with disjoint nonconsecutive links is the image of
the starting closed ball under a homeomorphism isotopic to the identity.
Its interior is the union of the corresponding open pieces. Both statements
include the chain with no links.
-/

open Set Metric Filter Topology

namespace Db666.D2Geometry

open D2Plane

variable {r : ℝ} {A B K : Set Plane} {p : Plane}

/-- A point interior to the union can be moved a little farther out on
its ray. Scaling back puts it in the interior of the same solid. -/
theorem Solid.interior_union (h : Solid A p) (k : Solid B p) :
    interior (A ∪ B) = interior A ∪ interior B := by
  refine Subset.antisymm ?_ (union_subset (interior_mono subset_union_left)
    (interior_mono subset_union_right))
  intro x hx
  have ray : Continuous (fun t : ℝ => p + t • (x - p)) := by fun_prop
  have near : ∀ᶠ t in 𝓝 (1 : ℝ), p + t • (x - p) ∈ A ∪ B :=
    (ray.tendsto 1) (by simpa only [one_smul, add_sub_cancel] using
      mem_interior_iff_mem_nhds.mp hx)
  obtain ⟨t, ht, hit⟩ := near.exists_gt
  have shrink {C : Set Plane} (s : Solid C p) (mem : p + t • (x - p) ∈ C) :
      x ∈ interior C := by
    have pos := zero_le_one.trans ht.le
    rw [← s.mem, depth_scale _ _ _ pos] at mem
    rw [← s.inside]
    refine lt_of_not_ge fun le => ht.not_ge ?_
    exact (le_mul_of_one_le_right pos le).trans mem
  exact hit.imp (shrink h) (shrink k)

private theorem interior_attach (h : Solid A p) (k : Solid B p) (ck : IsCompact K)
    (sep : Disjoint K B) :
    interior (K ∪ A ∪ B) = interior (K ∪ A) ∪ interior B := by
  refine Subset.antisymm ?_ (union_subset (interior_mono subset_union_left)
    (interior_mono subset_union_right))
  intro x hx
  have near := mem_interior_iff_mem_nhds.mp hx
  by_cases hb : x ∈ B
  · have off : x ∉ K := fun h => disjoint_left.mp sep h hb
    have both : x ∈ interior (A ∪ B) := by
      apply mem_interior_iff_mem_nhds.mpr
      filter_upwards [near, ck.isClosed.isOpen_compl.mem_nhds off] with y hy hy'
      exact hy.imp_left fun e => e.resolve_left hy'
    rw [h.interior_union k] at both
    exact both.imp_left (fun e => interior_mono subset_union_right e)
  · left
    apply mem_interior_iff_mem_nhds.mpr
    filter_upwards [near, k.compact.isClosed.isOpen_compl.mem_nhds hb] with y hy hy'
    exact hy.resolve_right hy'

private theorem solid_left (x y : Plane) (hr : 0 < r) : Solid (capsule x y r) x := by
  refine ⟨capsule_compact .., capsule_convex .., interior_mono (capsule_left x y r) ?_⟩
  rw [interior_closedBall _ hr.ne']
  exact mem_ball_self hr

private theorem prefix_compact (v : ℕ → Plane) (r : ℝ) (n : ℕ) :
    IsCompact (⋃ i, ⋃ (_ : i < n), capsule (v i) (v (i+1)) r) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [biUnion_lt_succ]
    exact ih.union (capsule_compact ..)

/-- When appending a link, only the previous link can meet it. With
at least one link, the first capsule already contains the initial ball. -/
private theorem chain_step (v : ℕ → Plane) (hr : 0 < r) (n : ℕ)
    (sep : ∀ i : ℕ, i + 1 < n →
      Disjoint (capsule (v i) (v (i+1)) r) (capsule (v n) (v (n+1)) r)) :
    ∃ K A : Set Plane,
      (closedBall (v 0) r ∪ ⋃ i, ⋃ (_ : i < n), capsule (v i) (v (i+1)) r) = K ∪ A ∧
      Solid A (v n) ∧ IsCompact K ∧ Disjoint K (capsule (v n) (v (n+1)) r) := by
  cases n with
  | zero =>
    refine ⟨∅, closedBall (v 0) r, by simp,
      ⟨isCompact_closedBall .., convex_closedBall .., ?_⟩, isCompact_empty, by simp⟩
    rw [interior_closedBall _ hr.ne']
    exact mem_ball_self hr
  | succ n =>
    refine ⟨⋃ i, ⋃ (_ : i < n), capsule (v i) (v (i+1)) r, capsule (v n) (v (n+1)) r,
      ?_, ⟨capsule_compact .., capsule_convex .., ?_⟩, prefix_compact _ _ n, ?_⟩
    · have incl : closedBall (v 0) r ⊆ ⋃ i, ⋃ (_ : i < n + 1), capsule (v i) (v (i+1)) r :=
        fun _ hz => mem_iUnion₂.mpr ⟨0, Nat.zero_lt_succ n, capsule_left _ _ _ hz⟩
      rw [union_eq_right.mpr incl, biUnion_lt_succ]
    · apply interior_mono (capsule_right _ _ _)
      rw [interior_closedBall _ hr.ne']
      exact mem_ball_self hr
    · exact disjoint_iUnion_left.mpr fun i => disjoint_iUnion_left.mpr fun hi =>
        sep i (Nat.succ_lt_succ hi)

theorem chain_interior {n : ℕ} (v : ℕ → Plane) {r : ℝ} (hr : 0 < r)
    (sep : ∀ i j : ℕ, i + 1 < j → j < n →
      Disjoint (capsule (v i) (v (i+1)) r) (capsule (v j) (v (j+1)) r)) :
    interior (closedBall (v 0) r ∪ ⋃ i, ⋃ (_ : i < n), capsule (v i) (v (i+1)) r) =
      ball (v 0) r ∪ ⋃ i, ⋃ (_ : i < n), interior (capsule (v i) (v (i+1)) r) := by
  induction n with
  | zero => simp [interior_closedBall _ hr.ne']
  | succ n ih =>
    have prev := ih fun i j gap hj => sep i j gap (Nat.lt_succ_of_lt hj)
    obtain ⟨K, A, eq, solid, ck, off⟩ :=
      chain_step v hr n (fun i gap => sep i n gap (Nat.lt_succ_self _))
    rw [biUnion_lt_succ, ← union_assoc, biUnion_lt_succ, ← union_assoc, ← prev, eq,
      interior_attach solid (solid_left _ _ hr) ck off]

theorem chain_disk_isotopy {n : ℕ} (v : ℕ → Plane) {r : ℝ} (hr : 0 < r)
    (sep : ∀ i j : ℕ, i + 1 < j → j < n →
      Disjoint (capsule (v i) (v (i+1)) r) (capsule (v j) (v (j+1)) r)) :
    ∃ H : Plane ≃ₜ Plane, H '' closedBall (v 0) r =
      (closedBall (v 0) r ∪ ⋃ i, ⋃ (_ : i < n), capsule (v i) (v (i+1)) r) ∧
      IsotopicToId H := by
  induction n with
  | zero => exact ⟨Homeomorph.refl _, by simp, IsotopicToId.refl⟩
  | succ n ih =>
    obtain ⟨H, img, h⟩ := ih fun i j gap hj => sep i j gap (Nat.lt_succ_of_lt hj)
    obtain ⟨K, A, eq, solid, ck, off⟩ :=
      chain_step v hr n (fun i gap => sep i n gap (Nat.lt_succ_self _))
    obtain ⟨L, attach, fixed, l⟩ := attach_solid_isotopy solid (solid_left _ _ hr) ck off
    have unchanged : L '' K = K := by
      have same : EqOn L id K := fun _ hx => fixed _ hx
      rw [same.image_eq, image_id]
    refine ⟨H.trans L, ?_, h.trans l⟩
    change (fun x => L (H x)) '' closedBall (v 0) r = _
    rw [← image_image, biUnion_lt_succ, ← union_assoc, img, eq, image_union, unchanged,
      attach, union_assoc]

theorem chain_disk {n : ℕ} (v : ℕ → Plane) {r : ℝ} (hr : 0 < r)
    (sep : ∀ i j : ℕ, i + 1 < j → j < n →
      Disjoint (capsule (v i) (v (i+1)) r) (capsule (v j) (v (j+1)) r)) :
    ∃ H : Plane ≃ₜ Plane, H '' closedBall (v 0) r =
      closedBall (v 0) r ∪ ⋃ i, ⋃ (_ : i < n), capsule (v i) (v (i+1)) r := by
  obtain ⟨H, img, _⟩ := chain_disk_isotopy v hr sep
  exact ⟨H, img⟩

end Db666.D2Geometry

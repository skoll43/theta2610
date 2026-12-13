import R3Patch

/-!
# Isolating a triangular face in square coordinates

A compactness argument makes the width uniform over all edges. The
permitted parameter neighborhoods may be prescribed separately on each
edge before choosing this width.
-/

open Set Topology Filter
open scoped unitInterval

namespace Db666.R3

open D2Plane D2Geometry SphereReduction Theta2610Encoder

variable {U : Drawing} {A : Chart U} {t : Triple}

structure Square (A : Chart U) {t : Triple} (ht : t.Valid) where
  F : Plane ≃ₜ Plane
  boundary : ∀ x, ‖F x‖ = 1 ↔ x ∈ triangle A ht
  exterior : ∀ x ∈ drawing A \ triangle A ht, 1 < ‖F x‖

namespace Square

variable {ht : t.Valid} (S : Square A ht)

private theorem compact_away {K : Set Plane} (c : IsCompact K)
    (far : ∀ x ∈ K, 1 < ‖S.F x‖) :
    ∀ᶠ r : ℝ in 𝓝[>] 1, ∀ x ∈ K, r < ‖S.F x‖ := by
  by_cases ne : K.Nonempty
  · obtain ⟨p,hp,low⟩ := c.exists_isMinOn ne S.F.continuous.norm.continuousOn
    filter_upwards [Ioo_mem_nhdsGT (far p hp)] with r hr x hx
    exact hr.2.trans_le (low hx)
  exact Eventually.of_forall fun _ x hx => (ne ⟨x,hx⟩).elim

/-- A uniform threshold that excludes the full images of all fifteen
other edges. Every original vertex is in this remainder. -/
theorem away (free : Free (read A) t) :
    ∀ᶠ r : ℝ in 𝓝[>] 1, ∀ x ∈ remainder A t, r < ‖S.F x‖ := by
  have all : ∀ᶠ r : ℝ in 𝓝[>] 1, ∀ e : Edge, t.Outside e →
      ∀ x ∈ range (A.path e), r < ‖S.F x‖ := by
    refine eventually_all.mpr fun e => eventually_imp_distrib_left.mpr fun out => ?_
    refine S.compact_away (isCompact_range (A.continuous e)) fun x hx => S.exterior x ?_
    exact remainder_avoids A (Concrete.exactArcs U) ht free ⟨e,out,hx⟩
  filter_upwards [all] with r hr x hx
  obtain ⟨e,out,mem⟩ := hx
  exact hr e out x mem

private theorem endpoint (ht : t.Valid) (e : Edge) {s : I} (h : s = 0 ∨ s = 1) :
    A.path e s ∈ remainder A t := by
  have rev {i j : Edge} (c : Cross i j) : Cross j i :=
    (theta2610SimpleGraph.mustCross_symm _ _).trans c
  rcases label_cases t e with out | ⟨i,rfl⟩
  · exact remainder_mem A out s
  cases i
  · exact endpoint_in_remainder A ht.2.2.1 ht.2.2.2.1 (fun _ a b c => ⟨a,b,c⟩) h
  · exact endpoint_in_remainder A (rev ht.2.2.1) ht.2.2.2.2 (fun _ b a c => ⟨a,b,c⟩) h
  · exact endpoint_in_remainder A (rev ht.2.2.2.1) (rev ht.2.2.2.2) (fun _ c a b => ⟨a,b,c⟩) h

theorem small (free : Free (read A) t) :
    ∀ᶠ r : ℝ in 𝓝[>] 1,
      (∀ e : Edge, t.Outside e → ∀ s : I, r < ‖S.F (A.path e s)‖) ∧
      ∀ e : Edge, ∀ s : I, s = 0 ∨ s = 1 → r < ‖S.F (A.path e s)‖ := by
  filter_upwards [S.away free] with r h
  exact ⟨fun _ out s => h _ (remainder_mem A out s),fun e _ hs => h _ (endpoint ht e hs)⟩

theorem collar (free : Free (read A) t) :
    ∃ r : ℝ, 1 < r ∧
      (∀ e : Edge, t.Outside e → ∀ s : I, r < ‖S.F (A.path e s)‖) ∧
      ∀ e : Edge, ∀ s : I, s = 0 ∨ s = 1 → r < ‖S.F (A.path e s)‖ :=
  ((eventually_mem_nhdsWithin : ∀ᶠ r : ℝ in 𝓝[>] 1, r ∈ Ioi (1:ℝ)).and (S.small free)).exists

theorem one_le {x : Plane} (h : x ∈ drawing A) : 1 ≤ ‖S.F x‖ := by
  by_cases mem : x ∈ triangle A ht
  · exact ((S.boundary x).mpr mem).ge
  · exact (S.exterior x ⟨h,mem⟩).le

/-- The radius can be chosen after prescribing a different parameter
neighborhood on each edge. No restriction on the signs is needed. -/
theorem local_times (N : Edge → Set I) (op : ∀ e, IsOpen (N e))
    (cover : ∀ e s, A.path e s ∈ triangle A ht → s ∈ N e) :
    ∀ᶠ r : ℝ in 𝓝[>] 1, ∀ e s, ‖S.F (A.path e s)‖ ≤ r → s ∈ N e := by
  refine eventually_all.mpr fun e => ?_
  have far := S.compact_away ((op e).isClosed_compl.isCompact.image (A.continuous e))
    (by
      rintro _ ⟨s,hs,rfl⟩
      exact S.exterior _ ⟨mem_iUnion.mpr ⟨e,mem_range_self s⟩,fun h => hs (cover e s h)⟩)
  filter_upwards [far] with r hr s h
  by_contra out
  exact h.not_gt (hr _ ⟨s,out,rfl⟩)

/-- The entire outer annulus, including points away from the graph,
eventually lies in any chosen open neighborhood of the triangle. -/
theorem local_plane {N : Set Plane} (op : IsOpen N) (cover : triangle A ht ⊆ N) :
    ∀ᶠ r : ℝ in 𝓝[>] 1, ∀ x : Plane, 1 ≤ ‖S.F x‖ → ‖S.F x‖ ≤ r → x ∈ N := by
  have compact := (isCompact_closedBall (0 : Plane) 2).image S.F.symm.continuous
  have closed : IsClosed {x : Plane | 1 ≤ ‖S.F x‖} :=
    isClosed_le continuous_const S.F.continuous.norm
  have far := S.compact_away ((compact.inter_right closed).inter_right op.isClosed_compl)
    (fun x hx => (show 1 ≤ ‖S.F x‖ from hx.1.2).lt_of_ne fun eq =>
      hx.2 (cover ((S.boundary x).mp eq.symm)))
  filter_upwards [far, Ioo_mem_nhdsGT (show (1:ℝ) < 2 by norm_num)] with r hr bound x lo hi
  by_contra out
  exact hi.not_gt (hr x ⟨⟨⟨S.F x,mem_closedBall_zero_iff.mpr (hi.trans bound.2.le),
    S.F.symm_apply_apply x⟩,lo⟩,out⟩)

end Square
end Db666.R3

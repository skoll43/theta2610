import D2ArcSystem

/-!
Round neighbourhoods of the marked points cut each continuous gap into
two terminal pieces and a middle piece. Last exits and first entries
allow the original arc to revisit a small ball arbitrarily often.
-/

open Set Filter Topology
open scoped unitInterval

namespace Db666.D2Geometry.ArcSystem

open D2Plane

variable {E : Type} (A : ArcSystem E)

def Node (p : Plane) : Prop := ∃ e, ∃ t ∈ A.mesh e, A.f e t = p

structure RadialCut (i : A.Gap) (r : ℝ) where
  l : I
  rgt : I
  al : i.a < l
  lr : l < rgt
  rb : rgt < i.b
  left : dist (A.f i.e l) (A.f i.e i.a) = r
  right : dist (A.f i.e rgt) (A.f i.e i.b) = r
  outside : ∀ p, A.Node p → ∀ t ∈ Icc l rgt, r ≤ dist (A.f i.e t) p
  last : ∀ t ∈ Ioc l rgt, r < dist (A.f i.e t) (A.f i.e i.a)
  first : ∀ t ∈ Ico l rgt, r < dist (A.f i.e t) (A.f i.e i.b)

theorem nodes_finite [Finite E] : {p | A.Node p}.Finite := by
  have all := finite_iUnion fun e => (A.mesh e).finite_toSet.image (A.f e)
  exact all.subset fun _ h => mem_iUnion.mpr h

variable {A}

theorem Gap.not_node (i : A.Gap) {t : I} (ht : t ∈ Ioo i.a i.b) :
    ¬ A.Node (A.f i.e t) := by
  rintro ⟨e, u, hu, eq⟩
  apply i.seq.2.2.2 t _ ht
  by_cases ne : i.e ≠ e
  · exact A.hit ne eq.symm
  · have he := not_not.mp ne
    subst e
    exact A.inj _ eq ▸ hu

/-- Use the same extremum argument in the opposite order for first entries. -/
private theorem last_level {α : Type} [TopologicalSpace α] [ConditionallyCompleteLinearOrder α]
    [OrderTopology α] [DenselyOrdered α] [CompactSpace α] {a m : α} (am : a < m)
    {f : α → ℝ} (cf : Continuous f) {r : ℝ} (low : f a < r) (high : r < f m) :
    ∃ l ∈ Ioo a m, f l = r ∧ ∀ t ∈ Ioc l m, r < f t := by
  let hits := Icc a m ∩ {t | f t = r}
  have compact : IsCompact hits :=
    (isClosed_Icc.inter (isClosed_eq cf continuous_const)).isCompact
  obtain ⟨u, hu, eq⟩ := intermediate_value_Icc am.le cf.continuousOn
    (show r ∈ Icc (f a) (f m) from ⟨low.le, high.le⟩)
  obtain ⟨l, hl⟩ := compact.exists_isGreatest ⟨u, hu, eq⟩
  have same : f l = r := hl.1.2
  have al := hl.1.1.1.lt_of_ne (fun e => low.ne ((congrArg f e).trans same))
  have lm := hl.1.1.2.lt_of_ne (fun e => high.ne (same.symm.trans (congrArg f e)))
  refine ⟨l, ⟨al, lm⟩, same, fun t ht => lt_of_not_ge fun le => ?_⟩
  obtain ⟨v, hv, hit⟩ := intermediate_value_Icc ht.2 cf.continuousOn
    (show r ∈ Icc (f t) (f m) from ⟨le, high.le⟩)
  exact (ht.1.trans_le hv.1).not_ge (hl.2 ⟨⟨al.le.trans (ht.1.le.trans hv.1), hv.2⟩, hit⟩)

private theorem Gap.away [Finite E] (i : A.Gap) {s : Set I} (compact : IsCompact s)
    (p : Plane) (only : ∀ t ∈ s, A.Node (A.f i.e t) → A.f i.e t = p) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ q, A.Node q → q ≠ p →
      ∀ t ∈ s, r < dist (A.f i.e t) q := by
  refine (eventually_all_finite A.nodes_finite).mpr fun q hq =>
    eventually_imp_distrib_left.mpr fun ne => ?_
  have off : q ∉ A.f i.e '' s := by
    rintro ⟨t, ht, rfl⟩
    exact ne (only t ht hq)
  have near := (compact.image (A.cont i.e)).isClosed.isOpen_compl.mem_nhds off
  obtain ⟨δ, pos, sub⟩ := Metric.mem_nhds_iff.mp near
  filter_upwards [Ioo_mem_nhdsGT pos] with r hr t ht
  exact hr.2.trans_le (le_of_not_gt fun h => sub (Metric.mem_ball.mpr h) ⟨t, ht, rfl⟩)

private theorem Gap.radial [Finite E] (i : A.Gap) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), Nonempty (A.RadialCut i r) := by
  obtain ⟨m, am, mb⟩ := exists_between i.lt
  have left := i.away (isCompact_Icc (a := i.a) (b := m)) (A.f i.e i.a) (by
    intro t ht node
    rcases ht.1.eq_or_lt with eq | lt
    · exact congrArg _ eq.symm
    exact (i.not_node ⟨lt, ht.2.trans_lt mb⟩ node).elim)
  have right := i.away (isCompact_Icc (a := m) (b := i.b)) (A.f i.e i.b) (by
    intro t ht node
    rcases ht.2.eq_or_lt with eq | lt
    · exact congrArg _ eq
    exact (i.not_node ⟨am.trans_le ht.1, lt⟩ node).elim)
  have na : A.Node (A.f i.e i.a) := ⟨i.e, i.a, i.seq.1, rfl⟩
  have nb : A.Node (A.f i.e i.b) := ⟨i.e, i.b, i.seq.2.1, rfl⟩
  have ne := (A.inj i.e).ne i.lt.ne
  filter_upwards [self_mem_nhdsWithin, left, right] with r hr hl hr'
  change 0 < r at hr
  obtain ⟨l, ⟨al, lm⟩, leq, last⟩ := last_level am
    ((A.cont i.e).dist (continuous_const (y := A.f i.e i.a))) (by simpa using hr)
    (hr' _ na ne m ⟨le_rfl, mb.le⟩)
  obtain ⟨u, ⟨ub, mu⟩, ueq, first⟩ := last_level (α := Iᵒᵈ) (a := i.b) (m := m) mb
    ((A.cont i.e).dist (continuous_const (y := A.f i.e i.b))) (by simpa using hr)
    (hl _ nb ne.symm m ⟨am.le, le_rfl⟩)
  change I at u
  change u < i.b at ub
  change m < u at mu
  have after (t : I) (ht : t ∈ Ioc l u) : r < dist (A.f i.e t) (A.f i.e i.a) := by
    rcases le_total t m with h | h
    · exact last t ⟨ht.1, h⟩
    exact hr' _ na ne t ⟨h, ht.2.trans ub.le⟩
  have before (t : I) (ht : t ∈ Ico l u) : r < dist (A.f i.e t) (A.f i.e i.b) := by
    rcases le_total t m with h | h
    · exact hl _ nb ne.symm t ⟨al.le.trans ht.1, h⟩
    exact first t ⟨ht.2, h⟩
  refine ⟨⟨l, u, al, lm.trans mu, ub, leq, ueq, ?_, after, before⟩⟩
  intro p hp t ht
  by_cases pa : p = A.f i.e i.a
  · subst p
    rcases ht.1.eq_or_lt with rfl | lt
    · exact leq.ge
    exact (after t ⟨lt, ht.2⟩).le
  by_cases pb : p = A.f i.e i.b
  · subst p
    rcases ht.2.eq_or_lt with rfl | lt
    · exact ueq.ge
    exact (before t ⟨ht.1, lt⟩).le
  rcases le_total t m with h | h
  · exact (hl p hp pa t ⟨al.le.trans ht.1, h⟩).le
  exact (hr' p hp pb t ⟨h, ht.2.trans ub.le⟩).le

theorem radial_cuts [Finite E] (A : ArcSystem E) :
    ∀ᶠ r : ℝ in 𝓝[>] 0,
      (∀ p, A.Node p → ∀ q, A.Node q → p ≠ q → r + r < dist p q) ∧
      ∀ i : A.Gap, Nonempty (A.RadialCut i r) := by
  refine eventually_and.mpr ⟨?_, eventually_all.mpr Gap.radial⟩
  refine (eventually_all_finite A.nodes_finite).mpr fun p _ =>
    (eventually_all_finite A.nodes_finite).mpr fun q _ =>
    eventually_imp_distrib_left.mpr fun ne => ?_
  filter_upwards [Ioo_mem_nhdsGT (half_pos (dist_pos.mpr ne))] with r hr
  linarith [hr.2]

/-- Every possible choice of cuts approaches the two original endpoints.
Compactness and injectivity give this uniform control without a bound
on how many times the curve meets the circle. -/
theorem Gap.radial_near (i : A.Gap) {U V : Set I} (ha : U ∈ 𝓝 i.a) (hb : V ∈ 𝓝 i.b) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ d : A.RadialCut i r, d.l ∈ U ∧ d.rgt ∈ V := by
  have near {p : I} {W : Set I} (hp : W ∈ 𝓝 p) :
      ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ t : I, dist (A.f i.e t) (A.f i.e p) = r → t ∈ W := by
    have emb := (A.cont i.e).isClosedEmbedding (A.inj i.e)
    rw [emb.isEmbedding.isInducing.nhds_eq_comap] at hp
    obtain ⟨B, mem, sub⟩ := Filter.mem_comap.mp hp
    obtain ⟨δ, pos, small⟩ := Metric.mem_nhds_iff.mp mem
    filter_upwards [Ioo_mem_nhdsGT pos] with r hr t eq
    exact sub (small (Metric.mem_ball.mpr (eq.trans_lt hr.2)))
  filter_upwards [near ha, near hb] with r left right d
  exact ⟨left d.l d.left, right d.rgt d.right⟩

end Db666.D2Geometry.ArcSystem

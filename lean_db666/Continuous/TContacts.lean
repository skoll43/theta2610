import TShape

/-!
# The contacts of a residual edge with a triangular outline

A residual edge can meet the closed outline at an interior parameter
only in the open interval of a side. Locally at such a crossing the
outline agrees with the entire arc on that side.
-/

open Set Filter Topology
open scoped unitInterval

namespace Db666.ThetaT

open D2Geometry SphereReduction Theta2610Encoder R3 D2Plane

variable {U : Drawing} {t : Shape} {s : Side} {e f g : Edge}

private theorem other_axis (he : t.Outside e) (hs : s ∈ t.sides) : e ≠ s.axis := by
  simp [Shape.sides] at hs
  rcases hs with rfl | rfl | rfl
  · exact he.1
  · exact he.2.1
  · exact he.2.2

private theorem rev_cross (h : Cross e f) : Cross f e :=
  (theta2610SimpleGraph.mustCross_symm f e).trans h

private theorem used_corners (ht : t.Good) (he : t.Outside e) (hs : s ∈ t.used e) :
    s.corners e := by
  obtain ⟨mem, cross⟩ := List.mem_filter.mp hs
  obtain ⟨_, _, _, ha, hb⟩ := ht
  simp [Shape.sides] at mem
  rcases mem with rfl | rfl | rfl
  · exact ⟨rev_cross cross, ha, he.2.2⟩
  · exact ⟨rev_cross cross, hb, he.2.2⟩
  · exact ⟨rev_cross cross, rev_cross ha, rev_cross hb, he.1.symm, he.2.1.symm⟩

private theorem time_lt (U : Drawing) (hf : Cross e f) (hg : Cross e g) :
    time U e f < time U e g ↔ param U e f < param U e g := by
  unfold time
  rw [(Concrete.parameters U).crossingTime_eq_parameter _ _ hf,
    (Concrete.parameters U).crossingTime_eq_parameter _ _ hg, param_eq U hf, param_eq U hg]
  rfl

private theorem different (U : Drawing) (hf : Cross e f) (hg : Cross e g) (ne : f ≠ g) :
    param U e f ≠ param U e g := by
  rw [param_eq U hf, param_eq U hg]
  exact mt ((Concrete.parameters U).crossingParameter_injective _ _ _ hf hg) ne

private theorem on_interval (U : Drawing) (hs : s.corners e) :
    (param U s.axis e ∈ uIcc (s.start U) (s.finish U) → inside U e s) ∧
    (inside U e s → param U s.axis e ∈
      Ioo (min (s.start U) (s.finish U)) (max (s.start U) (s.finish U))) := by
  cases s with
  | spoke j r tail =>
    obtain ⟨hj, hr, ne⟩ := hs
    have dis := different U hj hr ne
    have mid : 0 < param U j e ∧ param U j e < 1 := by
      rw [param_eq U hj]
      exact (Concrete.parameters U).crossingParameter_interior _ _ hj
    cases tail
    · simp only [Side.axis, Side.start, Side.finish, inside, Bool.false_eq_true, ↓reduceIte,
        mem_uIcc, mem_Ioo, min_lt_iff, lt_max_iff, time_lt U hr hj]
      grind
    · simp only [Side.axis, Side.start, Side.finish, inside, ↓reduceIte,
        mem_uIcc, mem_Ioo, min_lt_iff, lt_max_iff, time_lt U hj hr]
      grind
  | base r a b =>
    obtain ⟨hr, ha, hb, na, nb⟩ := hs
    have da := different U ha hr na
    have db := different U hb hr nb
    simp only [Side.axis, Side.start, Side.finish, inside, mem_uIcc, mem_Ioo,
      min_lt_iff, lt_max_iff, time_lt U ha hr, time_lt U hb hr,
      time_lt U hr ha, time_lt U hr hb]
    grind

private theorem param_center (A : Chart U) (h : Cross e f) :
    A.path e (param U e f) = A.path f (param U f e) := by
  rw [param_eq U h, param_eq U (rev_cross h)]
  exact A.crossing_center h

/-- In the interior of a residual edge all contacts with the closed
outline are accounted for by the strict side tests. -/
theorem outline_iff {U : Drawing} (A : R3.Chart U) {t : Shape} (ht : t.Good)
    {e : Edge} (he : t.Outside e)
    {x : I} (hx : x ∈ Ioo (0 : I) 1) :
    A.path e x ∈ t.outline A ↔ ∃ s ∈ t.used e, inside U e s ∧ x = param U e s.axis := by
  constructor
  · rintro ⟨s, mem, y, hy, eq⟩
    have ne := other_axis he mem
    let P := Concrete.parameters U
    have k := (P.kTime_iff (Concrete.exactArcs U) ne x).mp ⟨y, A.path_eq.mp eq⟩
    have hc : Cross e s.axis := (P.kTime_interior_iff ne).mp (k ▸ hx)
    have used : s ∈ t.used e := List.mem_filter.mpr ⟨mem, hc⟩
    have time' : x = param U e s.axis := by
      rw [param_eq U hc]
      exact k.trans (P.kTime_cross ne hc)
    refine ⟨s, used, (on_interval U (used_corners ht he used)).1 ?_, time'⟩
    have same : y = param U s.axis e := A.injective s.axis
      (eq.trans ((congrArg (A.path e) time').trans (param_center A hc)))
    exact same ▸ hy
  · rintro ⟨s, hs, hi, rfl⟩
    obtain ⟨mem,hc⟩ := List.mem_filter.mp hs
    exact ⟨s, mem, param U s.axis e, Ioo_subset_Icc_self
      ((on_interval U (used_corners ht he hs)).2 hi), (param_center A hc).symm⟩

/-- At a counted crossing the other sides and the two omitted tails of
the supporting edge can all be excluded by one neighborhood. -/
theorem outline_near {U : Drawing} (A : R3.Chart U) {t : Shape} (ht : t.Good)
    {e : Edge} (he : t.Outside e) {s : Side} (hs : s ∈ t.used e) (hi : inside U e s) :
    ∀ᶠ z in 𝓝 (A.path e (param U e s.axis)), z ∈ t.outline A ↔ z ∈ range (A.path s.axis) := by
  obtain ⟨mem, hc⟩ := List.mem_filter.mp hs
  let p := A.path e (param U e s.axis)
  have isolate : ∀ᶠ z in 𝓝 p, ∀ q ∈ t.sides, z ∈ range (A.path q.axis) → q.axis = s.axis := by
    refine (eventually_all_finite t.sides.finite_toSet).mpr ?_
    intro q hq
    by_cases same : q.axis = s.axis
    · exact Eventually.of_forall fun _ _ => same
    have away : p ∉ range (A.path q.axis) := by
      rintro ⟨u, eq⟩
      unfold p at eq
      rw [param_eq U hc] at eq
      rcases A.crossing_visits (Concrete.exactArcs U) hc eq with a | b
      · exact other_axis he hq a.1.symm
      · exact same b.1
    filter_upwards [(isCompact_range (A.continuous q.axis)).isClosed.isOpen_compl.mem_nhds away]
      with z far hz
    exact (far hz).elim
  let D := Ioo (min (s.start U) (s.finish U)) (max (s.start U) (s.finish U))
  have closed : IsClosed (A.path s.axis '' Dᶜ) :=
    (isOpen_Ioo.isClosed_compl.isCompact.image (A.continuous s.axis)).isClosed
  have away : p ∉ A.path s.axis '' Dᶜ := by
    rintro ⟨y, hy, eq⟩
    have same : y = param U s.axis e := A.injective _ (eq.trans (param_center A hc))
    exact hy (same.symm ▸ (on_interval U (used_corners ht he hs)).2 hi)
  filter_upwards [isolate, closed.isOpen_compl.mem_nhds away] with z only far
  constructor
  · rintro ⟨q, hq, y, _, eq⟩
    rw [← only q hq ⟨y,eq⟩]
    exact ⟨y, eq⟩
  · rintro ⟨y, eq⟩
    have mid : y ∈ D := by_contra fun bad => far ⟨y, bad, eq⟩
    exact ⟨s, mem, y, Ioo_subset_Icc_self mid, eq⟩

end Db666.ThetaT

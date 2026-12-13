import D2Slices

/-!
The components of an edge inside the closed cut neighbourhood. The
parameter intervals from D2Slices give actual connected components of
the intersection in the ambient space. We count distinct components
by taking the image of the points of the intersection under its
connected-component map.
-/

open Set
open scoped unitInterval

namespace Db666.D2Geometry

variable {X : Type} {g : I → X} {h : X → ℝ}
  {r : ℝ} {a b l d x y : I}

private theorem sublevel_image {U : Set I} (sublevel : ∀ z, (h ∘ g) z ≤ r ↔ z ∈ U) :
    range g ∩ {s | h s ≤ r} = g '' U := by
  have he : g ⁻¹' {s | h s ≤ r} = U := Set.ext sublevel
  rw [inter_comm, ← image_preimage_eq_inter_range, he]

variable [TopologicalSpace X]

/-- If the one window describes the entire sublevel, there is a single
component containing the contact. Injectivity is unnecessary here. -/
theorem Piece.component (p : Piece (h ∘ g) r x a b)
    (sublevel : ∀ z, (h ∘ g) z ≤ r ↔ z ∈ Icc a b) (hg : Continuous g) :
    let K := range g ∩ {s | h s ≤ r}
    connectedComponentIn K (g x) = g '' Icc a b ∧ K = g '' Icc a b := by
  dsimp only
  rw [sublevel_image sublevel]
  exact ⟨(isPreconnected_Icc.image g hg.continuousOn).connectedComponentIn
    (mem_image_of_mem g ⟨p.before, p.after⟩), rfl⟩

private theorem component_image {K A : Set X} {z : X}
    (hz : z ∈ K) (h : connectedComponentIn K z = A) :
    connectedComponentIn K '' A = {A} := by
  apply Subset.antisymm
  · rintro _ ⟨w, hw, rfl⟩
    rw [← h] at hw
    exact mem_singleton_iff.mpr ((connectedComponentIn_eq hw).symm.trans h)
  · exact singleton_subset_iff.mpr ⟨z, h ▸ mem_connectedComponentIn hz, h⟩

theorem Piece.component_count (p : Piece (h ∘ g) r x a b)
    (sublevel : ∀ z, (h ∘ g) z ≤ r ↔ z ∈ Icc a b) (hg : Continuous g) :
    let K := range g ∩ {s | h s ≤ r}
    (connectedComponentIn K '' K).ncard = 1 := by
  obtain ⟨eq, cover⟩ := p.component sublevel hg
  have hx : g x ∈ range g ∩ {s | h s ≤ r} :=
    ⟨mem_range_self x, p.inside x ⟨p.before, p.after⟩⟩
  dsimp only
  rw [component_image hx (eq.trans cover.symm), ncard_singleton]

/-- A preconnected closed part of a separation is maximal through
each of its own points. -/
private theorem component_of_separation {K A B : Set X} {s : X}
    (ca : IsClosed A) (cb : IsClosed B) (ha : IsPreconnected A)
    (hs : s ∈ A) (sep : Disjoint A B) (cover : K = A ∪ B) :
    connectedComponentIn K s = A := by
  have sub : A ⊆ K := cover.symm ▸ subset_union_left
  apply Subset.antisymm _ (ha.subset_connectedComponentIn hs sub)
  have inside : connectedComponentIn K s ⊆ A ∪ B :=
    (connectedComponentIn_subset K s).trans cover.subset
  intro z hz
  rcases inside hz with h | h
  · exact h
  · obtain ⟨_, _, hA, hB⟩ := isPreconnected_closed_iff.mp
      isPreconnected_connectedComponentIn A B ca cb inside
        ⟨s, mem_connectedComponentIn (sub hs), hs⟩ ⟨z, hz, h⟩
    exact (disjoint_left.mp sep hA hB).elim

variable [T2Space X]

/-- Each contact labels its own component, regardless of the order
of the two intervals on the stored edge. -/
theorem Two.components (p : Two (h ∘ g) r x y a b l d)
    (hg : Continuous g) (inj : Function.Injective g) :
    let K := range g ∩ {s | h s ≤ r}
    connectedComponentIn K (g x) = g '' Icc a b ∧
    connectedComponentIn K (g y) = g '' Icc l d ∧
    Disjoint (g '' Icc a b) (g '' Icc l d) ∧
    K = g '' Icc a b ∪ g '' Icc l d := by
  have cover := (sublevel_image p.sublevel).trans (image_union g _ _)
  have sep : Disjoint (g '' Icc a b) (g '' Icc l d) := by
    apply (disjoint_image_iff inj).mpr
    apply disjoint_left.mpr
    intro z hz hw
    rcases p.gap with gap | gap
    · exact gap.lt.not_ge (hw.1.trans hz.2)
    · exact gap.lt.not_ge (hz.1.trans hw.2)
  have ca : IsClosed (g '' Icc a b) := (isCompact_Icc.image hg).isClosed
  have cb : IsClosed (g '' Icc l d) := (isCompact_Icc.image hg).isClosed
  refine ⟨?_, ?_, sep, cover⟩
  · exact component_of_separation ca cb (isPreconnected_Icc.image g hg.continuousOn)
      (mem_image_of_mem g ⟨p.first.before, p.first.after⟩) sep cover
  · exact component_of_separation cb ca (isPreconnected_Icc.image g hg.continuousOn)
      (mem_image_of_mem g ⟨p.second.before, p.second.after⟩) sep.symm
      (cover.trans (union_comm _ _))

theorem Two.component_count (p : Two (h ∘ g) r x y a b l d)
    (hg : Continuous g) (inj : Function.Injective g) :
    let K := range g ∩ {s | h s ≤ r}
    (connectedComponentIn K '' K).ncard = 2 := by
  obtain ⟨first, second, sep, cover⟩ := p.components hg inj
  have hx : g x ∈ range g ∩ {s | h s ≤ r} :=
    ⟨mem_range_self x, p.first.inside x ⟨p.first.before, p.first.after⟩⟩
  have hy : g y ∈ range g ∩ {s | h s ≤ r} :=
    ⟨mem_range_self y, p.second.inside y ⟨p.second.before, p.second.after⟩⟩
  have ne : g '' Icc a b ≠ g '' Icc l d := by
    intro e
    have hmem : g x ∈ g '' Icc a b := mem_image_of_mem g ⟨p.first.before, p.first.after⟩
    exact disjoint_left.mp sep hmem (e ▸ hmem)
  let K := range g ∩ {s | h s ≤ r}
  have eq : connectedComponentIn K '' K = {g '' Icc a b, g '' Icc l d} := by
    calc
      _ = connectedComponentIn K '' (g '' Icc a b ∪ g '' Icc l d) :=
        congrArg (Set.image (connectedComponentIn K)) cover
      _ = _ := by
        rw [image_union, component_image hx first, component_image hy second]
        exact singleton_union
  change (connectedComponentIn K '' K).ncard = 2
  rw [eq, ncard_pair ne]

end Db666.D2Geometry

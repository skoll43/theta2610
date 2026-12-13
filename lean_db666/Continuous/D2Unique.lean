import D2Normalize

/-!
Every real port belongs to exactly one of the eight stretches. The choice
of the vertical scaling precedes the choice of the common width. Neither
a generic position relative to seams nor a rule for ties is input.
-/

open Set Filter Topology
open scoped unitInterval

namespace Db666.D2Geometry

open D2Incidence D2Plane ContinuousCrossingOrder

variable {S : S2JordanSchoenfliesModel} {G : SimpleGraphFin}
variable [TopologicalSpace S.Point] {T : TopologicalS2Thrackle S G}
variable {P : ParameterizedEdges T} {c : Cut G} {A : Straight P c} {r : ℝ}

/-- Recover the interval which accounts for a given port. -/
theorem CutDisk.port_piece (disk : CutDisk P c A.φ r)
    (e : Fin G.numEdges) (he : c.Residual e)
    (z : I) (hz : height (A.φ (P.edgePath e z)) = r) :
    ∃ t a b, c.OnPath T (P.edgePath e t) ∧
      Piece (height ∘ A.φ ∘ P.edgePath e) r t a b ∧ z ∈ Icc a b := by
  by_cases hu : Incident G e c.u
  · obtain ⟨t,a,b,ht,part,inside,_⟩ := disk.adapted.legs e he hu
    refine ⟨t, a, b, ?_, part, (inside z).mp hz.le⟩
    rw [ht, c.vertex_on_path]
    exact .inl rfl
  obtain ⟨x,y,a,b,l,d,pair,code,_⟩ := disk.adapted.chords e he hu
  rcases (pair.sublevel z).mp hz.le with h | h
  · exact ⟨x,a,b,.inl (((code.first.unique _).mpr rfl).2),pair.first,h⟩
  · exact ⟨y,l,d,.inr (((code.second.unique _).mpr rfl).2),pair.second,h⟩

theorem unique_stretch {p : Sphere} (hr : 0 < r) (small : r < 1/2) (level : height p = r)
    (away : ∀ i, p ≠ breakPoint r i) : ∃! i, p ∈ stretch r i := by
  obtain ⟨i,hi⟩ := (perimeter r hr small p).mp level
  refine ⟨i,hi,?_⟩
  intro j hj
  by_contra ne
  have next {k l : Fin 8} (hk : p ∈ stretch r k) (hl : p ∈ stretch r l) : k+1 ≠ l := by
    rintro rfl
    have h : p ∈ stretch r k ∩ stretch r (k+1) := ⟨hk,hl⟩
    rw [next_inter r hr small] at h
    exact away _ h
  exact disjoint_left.mp (nonadjacent r hr small j i ne (next hj hi) (next hi hj)) hj hi

def UniquePorts (A : Straight P c) (r : ℝ) : Prop :=
  ∀ e, c.Residual e → ∀ z, height (A.φ (P.edgePath e z)) = r →
    (∀ i, A.φ (P.edgePath e z) ≠ breakPoint r i) ∧
      ∃! i, A.φ (P.edgePath e z) ∈ stretch r i

theorem Straight.unique_ports (A : Straight P c) (exactArcs : ExactArcs T)
    (strict : A.Strict) : ∀ᶠ r in 𝓝[>] (0 : ℝ), UniquePorts A r := by
  let avoids := fun r e t => ∀ a b, Piece (height ∘ A.φ ∘ P.edgePath e) r t a b →
    ∀ z ∈ Icc a b, height (A.φ (P.edgePath e z)) = r →
      ∀ i, A.φ (P.edgePath e z) ≠ breakPoint r i
  have localData := eventually_contacts (F := 𝓝[>] (0 : ℝ)) P c exactArcs avoids
    (fun e he t ht => no_seams (A.radial e he t ht) (strict e he t ht))
  filter_upwards [localData, (A.chart exactArcs).small_cuts exactArcs] with r h d e he z hz
  have disk : CutDisk P c A.φ r := d
  obtain ⟨t,a,b,ht,part,hz'⟩ := CutDisk.port_piece (A := A) disk e he z hz
  have away := h e he t ht a b part z hz' hz
  exact ⟨away, unique_stretch disk.adapted.width.1 disk.narrow hz away⟩

structure RegularCut (A : Straight P c) (r : ℝ) : Prop where
  disk : CutDisk P c A.φ r
  marked : Marked A r
  ordered : Ordered A r
  unique : UniquePorts A r

theorem Straight.regular (A : Straight P c) (exactArcs : ExactArcs T)
    (strict : A.Strict) : ∀ᶠ r in 𝓝[>] (0 : ℝ), RegularCut A r := by
  filter_upwards [(A.chart exactArcs).small_cuts exactArcs, A.marked exactArcs strict.fits,
    A.ordered exactArcs, A.unique_ports exactArcs strict] with r d m o u
  exact ⟨d,m,o,u⟩

theorem Straight.normalized_cut (A : Straight P c) (exactArcs : ExactArcs T) :
    ∃ (M : ℝ) (hm : 0 < M) (δ : ℝ), 0 < δ ∧
      ∀ r, 0 < r → r ≤ δ → RegularCut (A.scale M hm) r := by
  obtain ⟨M,hm,h⟩ := A.normalize exactArcs
  obtain ⟨δ,hd,all⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp ((A.scale M hm).regular exactArcs h)
  exact ⟨M,hm,δ,hd,fun _ hr hr' => all ⟨hr,hr'⟩⟩

end Db666.D2Geometry

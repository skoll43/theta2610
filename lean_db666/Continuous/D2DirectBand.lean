import D2MetricBand
import D2TubeDisk
import D2Localized
import D2ContactWindows
import D2Coherence

/-!
# D2-01. Direct construction of adapted disks and bands

For the prescribed drawing the very same capped distance realizes the
disk, the proper chords and the local contact pieces. The subdivision of
the boundary into eight closed arcs here is unmarked. Identifying its
arcs with the oriented banks and sectors requires additional work.
-/

open Set Filter Topology
open scoped unitInterval

namespace Db666.D2Geometry

open D2Incidence D2Plane ContinuousCrossingOrder

variable {S : S2JordanSchoenfliesModel} {G : SimpleGraphFin}
variable [TopologicalSpace S.Point] {T : TopologicalS2Thrackle S G}
variable {P : ParameterizedEdges T} {c : Cut G}

variable {h : S.Point → ℝ} {r : ℝ}

theorem Piece.unique {f : I → ℝ} {a b l d t : I}
    (p : Piece f r t a b) (q : Piece f r t l d) : a = l ∧ b = d := by
  have left {a b l d : I} (p : Piece f r t a b) (q : Piece f r t l d) : a ≤ l := by
    by_contra! lt
    have ⟨_,lt',eq⟩ := p.incoming (lt_of_le_of_lt unitInterval.nonneg' lt |>.trans_le p.before)
    exact (q.strict ⟨lt,lt'.trans_le q.after⟩).ne eq
  have right {a b l d : I} (p : Piece f r t a b) (q : Piece f r t l d) : b ≤ d := by
    by_contra! lt
    have ⟨lt',_,eq⟩ := q.outgoing (q.after.trans_lt (lt.trans_le unitInterval.le_one'))
    exact (p.strict ⟨p.before.trans_lt lt',lt⟩).ne eq
  exact ⟨le_antisymm (left p q) (left q p), le_antisymm (right p q) (right q p)⟩

/-- Every point inside the band belongs to a piece labelled by a true
contact. This also covers degenerate cases of a missing incoming branch. -/
theorem BandCut.cover (B : BandCut P c h r) {e} (he : c.Residual e) {z}
    (hz : h (P.edgePath e z) ≤ r) :
    ∃ t a b, c.OnPath T (P.edgePath e t) ∧
      Piece (h ∘ P.edgePath e) r t a b ∧ z ∈ Icc a b := by
  by_cases hu : Incident G e c.u
  · obtain ⟨t,a,b,eq,p,cov,_⟩ := B.legs e he hu
    exact ⟨t,a,b,eq.symm ▸ (c.vertex_on_path T _).mpr (.inl rfl),p,(cov z).mp hz⟩
  obtain ⟨x,y,a,b,l,d,two,code,_⟩ := B.chords e he hu
  rcases (two.sublevel z).mp hz with h | h
  · exact ⟨x,a,b,.inl (((code.first.unique _).mpr rfl).2),two.first,h⟩
  · exact ⟨y,l,d,.inr (((code.second.unique _).mpr rfl).2),two.second,h⟩

theorem BandCut.piece_at (B : BandCut P c h r) (exactArcs : ExactArcs T)
    {e} (he : c.Residual e) {t} (ht : c.OnPath T (P.edgePath e t)) :
    ∃ a b, Piece (h ∘ P.edgePath e) r t a b := by
  have on := (range_iff P exactArcs e _).mp ⟨t,rfl⟩
  by_cases hu : Incident G e c.u
  · obtain ⟨u,a,b,eq,p,_⟩ := B.legs e he hu
    have same := P.injective e (((c.hub_only T he hu _).mp ⟨on,ht⟩).trans eq.symm)
    exact ⟨a,b,same.symm ▸ p⟩
  obtain ⟨x,y,a,b,l,d,two,code,_⟩ := B.chords e he hu
  rcases ht with hx|hy
  · have same := P.injective e ((code.first.unique _).mp ⟨on,hx⟩)
    exact ⟨a,b,same.symm ▸ two.first⟩
  · have same := P.injective e ((code.second.unique _).mp ⟨on,hy⟩)
    exact ⟨l,d,same.symm ▸ two.second⟩

namespace PlanarDrawing

/-- The width determines both disks and the components, with a common
boundary. The choice of its parametrization can vary with the width. -/
structure DirectBand (D : PlanarDrawing P) (c : Cut G) (r : ℝ) : Prop where
  adapted : Adapted P c (D.band c) r
  boundary : ∃ φ : S.Point ≃ₜ Sphere,
    Eight {x | D.band c x ≤ r} {x | r ≤ D.band c x}
      (fun i => φ ⁻¹' stretch r i) (fun i => φ.symm (breakPoint r i))
  pieces : ∀ e, c.Residual e → ∀ t, c.OnPath T (P.edgePath e t) →
    ∃! u : I × I, Piece (D.band c ∘ P.edgePath e) r t u.1 u.2
  count : ∀ e, c.Residual e →
    let K := range (P.edgePath e) ∩ {p | D.band c p ≤ r}
    (Incident G e c.u → (connectedComponentIn K '' K).ncard = 1) ∧
    (¬ Incident G e c.u → (connectedComponentIn K '' K).ncard = 2)

variable (D : PlanarDrawing P)

theorem direct_band (exactArcs : ExactArcs T) (c : Cut G) :
    ∀ᶠ r in 𝓝[>] (0:ℝ), D.DirectBand c r := by
  let _ := D.ψ.symm.t2Space
  have pair := (D.spine_poly c).tube_pair (D.spine_continuous c)
    (D.spine_injective exactArcs c) D.ψ
  filter_upwards [D.small_band exactArcs c, pair] with r B both
  refine ⟨B.adapted both.1,both.2,?_,B.count⟩
  intro e he t ht
  obtain ⟨a,b,p⟩ := B.piece_at exactArcs he ht
  exact ⟨(a,b),p,fun _ q => Prod.ext (q.unique p).1 (q.unique p).2⟩

/-- The same positive bound works simultaneously for every ordered cut,
with no input on crossing angles, star orders, or straightening maps. -/
theorem all_bands (exactArcs : ExactArcs T) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ r, 0 < r → r ≤ δ → ∀ c, D.DirectBand c r := by
  let _ := finite_cuts G
  obtain ⟨δ,hδ,all⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp
    (eventually_all.mpr (D.direct_band exactArcs))
  exact ⟨δ,hδ,fun _ hr h => all ⟨hr,h⟩⟩

end PlanarDrawing
end Db666.D2Geometry

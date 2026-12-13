import D2DirectBand

/-!
# Disjoint contact windows prescribed in advance

Choose the local chart radius first. Then choose one width, smaller
than that radius, for all bands. Inside each chart each incident residual
edge contributes exactly its labelled piece, including its actual ports.
-/

open Set Filter Topology
open scoped unitInterval

namespace Db666.D2Geometry

open D2Incidence D2Plane ContinuousCrossingOrder

variable {S : S2JordanSchoenfliesModel} {G : SimpleGraphFin}
variable [TopologicalSpace S.Point] {T : TopologicalS2Thrackle S G}
variable {P : ParameterizedEdges T} {c : Cut G}

open Metric

namespace PlanarDrawing

structure Windows (D : PlanarDrawing P) (c : Cut G) (U : Plane → Set Plane) (ρ : ℝ) : Prop where
  positive : 0 < ρ
  sub : ∀ p ∈ D.contacts c, closedBall p ρ ⊆ U p
  disjoint : ∀ p ∈ D.contacts c, ∀ q ∈ D.contacts c, p ≠ q →
    Disjoint (closedBall p ρ) (closedBall q ρ)
  avoid : ∀ p ∈ D.contacts c, ∀ e, p ∉ range (D.path e) →
    Disjoint (closedBall p ρ) (range (D.path e))

structure Localized (D : PlanarDrawing P) (c : Cut G) (ρ r : ℝ) : Prop where
  narrow : r < ρ
  direct : D.DirectBand c r
  piece : ∀ e, c.Residual e → ∀ t, c.OnPath T (P.edgePath e t) →
    ∀ a b, Piece (D.band c ∘ P.edgePath e) r t a b →
      (D.path e '' Icc a b ⊆ ball (D.path e t) ρ) ∧
      ∀ z, z ∈ Icc a b ↔
        D.band c (P.edgePath e z) ≤ r ∧ D.path e z ∈ closedBall (D.path e t) ρ
  cover : ∀ e, c.Residual e → ∀ z, D.band c (P.edgePath e z) ≤ r →
    ∃ t, c.OnPath T (P.edgePath e t) ∧ D.path e z ∈ ball (D.path e t) ρ

variable (D : PlanarDrawing P)

theorem localize (exactArcs : ExactArcs T) {U : Plane → Set Plane} {ρ : ℝ}
    (w : D.Windows c U ρ) :
    ∀ᶠ r in 𝓝[>] (0:ℝ), D.Localized c ρ r := by
  let V (e : Fin G.numEdges) (t : I) := D.path e ⁻¹' ball (D.path e t) ρ
  have localize := (D.bandLevel exactArcs c).localized exactArcs V (by
    intro e _ t _
    have hc : Continuous (D.path e) :=
      OnePoint.isOpenEmbedding_coe.isEmbedding.continuous_iff.mpr
        ((D.ψ.continuous.comp (P.edgePath e).continuous).congr (D.realize e))
    exact hc.continuousAt.preimage_mem_nhds (ball_mem_nhds _ w.positive))
  filter_upwards [Ioo_mem_nhdsGT w.positive, D.small_band exactArcs c,
    D.direct_band exactArcs c, localize] with r hr B direct sub
  refine ⟨hr.2,direct,?_,?_⟩
  · intro e he t ht a b piece
    have near := sub e he t ht a b piece
    refine ⟨image_subset_iff.mpr near, fun z => ⟨fun hz =>
      ⟨piece.inside _ hz,ball_subset_closedBall (near hz)⟩,?_⟩⟩
    rintro ⟨hz,hball⟩
    obtain ⟨u,l,d,hu,other,inside⟩ := B.cover he hz
    have same : D.path e t = D.path e u := by
      by_contra ne
      have sep := w.disjoint _ ⟨e,he,t,ht,rfl⟩ _ ⟨e,he,u,hu,rfl⟩ ne
      exact disjoint_left.mp sep hball
        (ball_subset_closedBall (sub e he u hu l d other inside))
    obtain rfl := P.injective e (D.path_eq.mp same)
    obtain ⟨rfl,rfl⟩ := piece.unique other
    exact inside
  · intro e he z hz
    obtain ⟨u,l,d,hu,part,inside⟩ := B.cover he hz
    exact ⟨u,hu,sub e he u hu l d part inside⟩

/-- All prescribed local windows, all ordered paths and every smaller
positive band width. Empty contact sets require no special bound. -/
theorem adapted_windows (exactArcs : ExactArcs T) (U : Cut G → Plane → Set Plane)
    (hu : ∀ c, ∀ p ∈ D.contacts c, U c p ∈ 𝓝 p) :
    ∃ ρ : ℝ, 0 < ρ ∧ (∀ c, D.Windows c (U c) ρ) ∧
      ∃ δ : ℝ, 0 < δ ∧ δ < ρ ∧ ∀ r, 0 < r → r ≤ δ → ∀ c, D.Localized c ρ r := by
  let _ := finite_cuts G
  have win : ∀ᶠ ρ in 𝓝[>] (0:ℝ), ∀ c, D.Windows c (U c) ρ := by
    apply eventually_all.mpr
    intro c
    filter_upwards [self_mem_nhdsWithin,D.windows c exactArcs (U c) (hu c)]
      with ρ pos h using ⟨pos,h.1,h.2.1,h.2.2⟩
  obtain ⟨ρ,hρ,w⟩ := ((eventually_mem_nhdsWithin).and win).exists
  have pos : 0 < ρ := hρ
  have all := eventually_all.mpr fun c => D.localize exactArcs (w c)
  obtain ⟨δ,hd,h⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp
    (all.and (Ioo_mem_nhdsGT pos))
  exact ⟨ρ,pos,w,δ,hd,(h ⟨hd,le_rfl⟩).2.2,fun _ hp hl => (h ⟨hp,hl⟩).1⟩

end PlanarDrawing
end Db666.D2Geometry

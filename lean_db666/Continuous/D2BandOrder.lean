import D2MetricBand
import D2Localized

/-!
# Order of spine parameters near distinct contacts

Every point of a short residual piece lies close to its own contact.
Compactness excludes all spine parameters outside a chosen neighbourhood
of that contact, even at a bend with more than one nearest point.
Finiteness gives a common width for all ordered pairs of contacts.
-/

open Set Filter Topology
open scoped unitInterval

namespace Db666.D2Geometry

open D2Incidence D2Plane ContinuousCrossingOrder

variable {S : S2JordanSchoenfliesModel} {G : SimpleGraphFin}
variable [TopologicalSpace S.Point] {T : TopologicalS2Thrackle S G}
variable {P : ParameterizedEdges T} {c : Cut G}

namespace PlanarDrawing

variable (D : PlanarDrawing P)

theorem band_projects (exactArcs : ExactArcs T) {e} (he : c.Residual e)
    {t s : I} (hit : D.path e t = D.spine c s) {U : Set I} (hu : U ∈ 𝓝 s) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ a b, Piece (D.band c ∘ P.edgePath e) r t a b →
      ∀ z ∈ Icc a b, ∀ i : I, dist (D.path e z) (D.spine c i) ≤ r → i ∈ U := by
  obtain ⟨V, sub, op, hs⟩ := mem_nhds_iff.mp hu
  have near : (D.spine c '' Vᶜ)ᶜ ∈ 𝓝 (D.path e t) := by
    refine (op.isClosed_compl.isCompact.image (D.spine_continuous c)).isClosed.compl_mem_nhds ?_
    rintro ⟨i, outside, eq⟩
    exact outside ((D.spine_injective exactArcs c (eq.trans hit)).symm ▸ hs)
  obtain ⟨δ, pos, ball⟩ := Metric.mem_nhds_iff.mp near
  have cont : Continuous (D.path e) :=
    OnePoint.isOpenEmbedding_coe.isEmbedding.continuous_iff.mpr
      ((D.ψ.continuous.comp (P.edgePath e).continuous).congr (D.realize e))
  have window := (cont.tendsto t) (Metric.ball_mem_nhds _ (half_pos pos))
  have zero : {z | (D.band c ∘ P.edgePath e) z = 0}.Finite :=
    (contact_times_finite P exactArcs he).subset fun _ eq => (D.band_axis exactArcs c _).mp eq
  have small := small_piece_subset ((D.band_continuous c).comp (P.edgePath e).continuous)
    (fun _ => tubeHeight_nonneg _ _) zero t window
  filter_upwards [small, Ioo_mem_nhdsGT (half_pos pos)] with r shrink hr a b piece z hz i hi
  apply sub
  by_contra outside
  have close : dist (D.path e z) (D.path e t) < δ / 2 := shrink a b piece hz
  have inside : D.spine c i ∈ Metric.ball (D.path e t) δ := by
    apply Metric.mem_ball.mpr
    apply (dist_triangle _ (D.path e z) _).trans_lt
    rw [dist_comm (D.spine c i)]
    linarith only [hi, close, hr.2]
  exact ball inside ⟨i, outside, rfl⟩

private theorem pairs_finite (exactArcs : ExactArcs T) {e} (he : c.Residual e) :
    {v : I × I | D.path e v.1 = D.spine c v.2}.Finite := by
  apply Set.Finite.of_finite_image (f := Prod.fst)
  · apply (contact_times_finite P exactArcs he).subset
    rintro _ ⟨⟨t, s⟩, hit, rfl⟩
    exact (D.on_spine exactArcs c e t).mp ⟨s, Eq.symm hit⟩
  · rintro ⟨t, s⟩ ht ⟨u, w⟩ hu (eq : t = u)
    subst u
    exact Prod.ext rfl (D.spine_injective exactArcs c ((Eq.symm ht).trans hu))

private theorem all_pairs {L R : Set (I × I)} (hl : L.Finite) (hr : R.Finite)
    {Q : ℝ → I → I → I → I → Prop}
    (h : ∀ t u s w, (t, s) ∈ L → (u, w) ∈ R → ∀ᶠ r in 𝓝[>] (0 : ℝ), Q r t u s w) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ t u s w, (t, s) ∈ L → (u, w) ∈ R → Q r t u s w := by
  have both : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ p ∈ L, ∀ q ∈ R, Q r p.1 q.1 p.2 q.2 :=
    (eventually_all_finite hl).mpr fun p hp =>
      (eventually_all_finite hr).mpr fun q hq => h _ _ _ _ hp hq
  exact both.mono fun _ check t u s w ht hu => check (t, s) ht (u, w) hu

/-- All admissible spine parameters respect the order of distinct contacts.
This is a linear order along the spine. -/
theorem band_order (exactArcs : ExactArcs T) (c : Cut G) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ e f, c.Residual e → c.Residual f → ∀ t u s w : I,
      D.path e t = D.spine c s → D.path f u = D.spine c w → s < w → ∀ a b l d,
      Piece (D.band c ∘ P.edgePath e) r t a b →
      Piece (D.band c ∘ P.edgePath f) r u l d →
      ∀ z ∈ Icc a b, ∀ y ∈ Icc l d, ∀ i j : I,
      dist (D.path e z) (D.spine c i) ≤ r → dist (D.path f y) (D.spine c j) ≤ r → i < j := by
  refine eventually_all.mpr fun e => eventually_all.mpr fun f =>
    eventually_imp_distrib_left.mpr fun he => eventually_imp_distrib_left.mpr fun hf => ?_
  apply all_pairs (D.pairs_finite exactArcs he) (D.pairs_finite exactArcs hf)
  intro t u s w left right
  apply eventually_imp_distrib_left.mpr
  intro lt
  obtain ⟨m, sm, mw⟩ := exists_between lt
  filter_upwards [D.band_projects exactArcs he (t := t) (s := s) left (Iio_mem_nhds sm),
    D.band_projects exactArcs hf (t := u) (s := w) right (Ioi_mem_nhds mw)]
    with r lo hi a b l d p q z hz y hy i j di dj
  exact lt_trans (lo a b p z hz i di) (hi l d q y hy j dj)

end PlanarDrawing
end Db666.D2Geometry

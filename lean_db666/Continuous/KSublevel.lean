import KContact
import D2MetricBand
import D2Localized

/-!
# K §2. One subarc in a small tube

The contact of two different edges is isolated in the stored parameter.
Local star-shapedness gives strict increase of distance on every outgoing
branch. Compactness of the rest of the edge rules out further components.
The same interval works with distance capped at one.
-/

open Set Filter Topology
open scoped unitInterval

namespace Db666.D2Geometry

open D2Plane ContinuousCrossingOrder

/-- The global sublevel description makes the list of exits exhaustive. -/
theorem Piece.exits {f : I → ℝ} {r : ℝ} {t a b : I} (p : Piece f r t a b)
    (cover : ∀ z, f z ≤ r ↔ z ∈ Icc a b) (z : I) :
    f z = r ↔ (z = a ∧ 0 < t) ∨ (z = b ∧ t < 1) := by
  by_cases hz : f z ≤ r
  · exact p.ports z ((cover z).mp hz)
  · have off := mt (cover z).mpr hz
    exact iff_of_false (fun eq => hz eq.le) fun h => off (h.elim
      (fun left => left.1.symm ▸ left_mem_Icc.mpr p.lt.le)
      (fun right => right.1.symm ▸ right_mem_Icc.mpr p.lt.le))

theorem Piece.outside_iff {f : I → ℝ} {r : ℝ} {a b : I}
    (cover : ∀ z, f z ≤ r ↔ z ∈ Icc a b) (z : I) :
    r < f z ↔ z < a ∨ b < z := by
  simp only [← not_le, cover, mem_Icc, not_and_or]

private theorem cap_piece {f : I → ℝ} {r : ℝ} {t a b : I}
    (p : Piece f r t a b) (hr : r < 1) : Piece (fun z => min 1 (f z)) r t a b := by
  have low (z : I) (mem : z ∈ Icc a b) := min_eq_right ((p.inside z mem).trans hr.le)
  refine ⟨p.before, p.after, fun ht => ?_, fun ht => ?_, fun z mem => ?_, fun z mem => ?_⟩
  · obtain ⟨ha, at', level⟩ := p.incoming ht
    exact ⟨ha, at', (low a (left_mem_Icc.mpr p.lt.le)).trans level⟩
  · obtain ⟨tb, hb, level⟩ := p.outgoing ht
    exact ⟨tb, hb, (low b (right_mem_Icc.mpr p.lt.le)).trans level⟩
  · exact (low z mem).trans_le (p.inside z mem)
  · exact (low z mem).congr_left.trans (p.ports z mem)

namespace PlanarDrawing

variable {S : S2JordanSchoenfliesModel} {G : SimpleGraphFin} [TopologicalSpace S.Point]
variable {T : TopologicalS2Thrackle S G} {P : ParameterizedEdges T}
variable (D : PlanarDrawing P) {f e : Fin G.numEdges}

noncomputable def kDist (e : Fin G.numEdges) (p : Plane) : ℝ :=
  Metric.infDist p (range (D.path e))

theorem kDist_continuous (e : Fin G.numEdges) : Continuous (D.kDist e) :=
  Metric.continuous_infDist_pt _

theorem kDist_zero (ex : ExactArcs T) (hfe : f ≠ e) (z : I) :
    D.kDist e (D.path f z) = 0 ↔ z = P.kTime f e hfe := by
  rw [kDist, ← (isCompact_range (D.path_continuous e)).isClosed.mem_iff_infDist_zero
    (range_nonempty _), D.kTime_iff ex hfe]

theorem kDist_rise (ex : ExactArcs T) (hfe : f ≠ e) :
    LocalRise (D.kDist e ∘ D.path f) (P.kTime f e hfe) := by
  have hc := D.path_continuous e
  exact (D.poly f).distance_rise (isCompact_range hc) ((D.kTime_iff ex hfe _).mpr rfl)
    ((D.poly e).star hc _) (Eventually.of_forall fun z => (D.kTime_iff ex hfe z).mp)

theorem k_window (ex : ExactArcs T) (hfe : f ≠ e) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), Nonempty (Window (D.kDist e ∘ D.path f) r 0 (P.kTime f e hfe) 1) :=
  window ((D.kDist_continuous e).comp (D.path_continuous f))
    unitInterval.nonneg' unitInterval.le_one' ((D.kDist_zero ex hfe _).mpr rfl)
    (fun z _ ne => Metric.infDist_nonneg.lt_of_ne fun he =>
      ne ((D.kDist_zero ex hfe z).mp he.symm)) (D.kDist_rise ex hfe)

theorem k_sublevel (ex : ExactArcs T) (hfe : f ≠ e) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∃ a b, Piece (D.kDist e ∘ D.path f) r (P.kTime f e hfe) a b ∧
      ∀ z, D.kDist e (D.path f z) ≤ r ↔ z ∈ Icc a b := by
  filter_upwards [D.k_window ex hfe] with r hr
  obtain ⟨w⟩ := hr
  exact ⟨_, _, w.piece id id, fun z => w.inside z ⟨unitInterval.nonneg', unitInterval.le_one'⟩⟩

theorem k_sublevel_tube (ex : ExactArcs T) (hfe : f ≠ e) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∃ a b,
      Piece (fun z => tubeHeight (range (D.path e)) (D.path f z)) r (P.kTime f e hfe) a b ∧
      ∀ z, tubeHeight (range (D.path e)) (D.path f z) ≤ r ↔ z ∈ Icc a b := by
  filter_upwards [D.k_sublevel ex hfe, Ioo_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1)] with r w hr
  obtain ⟨a, b, p, cover⟩ := w
  refine ⟨a, b, cap_piece p hr.2, fun z => ?_⟩
  rw [tubeHeight_coe, min_le_iff, or_iff_right hr.2.not_ge]
  exact cover z

theorem k_sublevels (ex : ExactArcs T) (e : Fin G.numEdges) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ f (hfe : f ≠ e), ∃ a b,
      Piece (fun z => tubeHeight (range (D.path e)) (D.path f z)) r (P.kTime f e hfe) a b ∧
      ∀ z, tubeHeight (range (D.path e)) (D.path f z) ≤ r ↔ z ∈ Icc a b :=
  eventually_all.mpr fun _ => eventually_all.mpr fun hfe => D.k_sublevel_tube ex hfe

theorem k_tube_zero (ex : ExactArcs T) (hfe : f ≠ e) (z : I) :
    tubeHeight (range (D.path e)) (D.path f z) = 0 ↔ z = P.kTime f e hfe := by
  rw [tubeHeight_zero (isCompact_range (D.path_continuous e)) (range_nonempty _),
    ← D.kTime_iff ex hfe]
  exact ⟨fun ⟨_, mem, he⟩ => (OnePoint.coe_injective he).symm ▸ mem,
    fun mem => ⟨_, mem, rfl⟩⟩

theorem k_piece_near (ex : ExactArcs T) (hfe : f ≠ e)
    {U : Set I} (near : U ∈ 𝓝 (P.kTime f e hfe)) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ a b,
      Piece (fun z => tubeHeight (range (D.path e)) (D.path f z)) r (P.kTime f e hfe) a b →
        Icc a b ⊆ U := by
  have ct := (tubeHeight_continuous (isCompact_range (D.path_continuous e))
    (range_nonempty _)).comp (OnePoint.continuous_coe.comp (D.path_continuous f))
  exact small_piece_subset ct (fun _ => tubeHeight_nonneg _ _)
    ((finite_singleton _).subset fun z hz => (D.k_tube_zero ex hfe z).mp hz) _ near

/-- The width can be chosen simultaneously for prescribed neighbourhoods
of every contact on all the other edges. -/
theorem k_pieces_near (ex : ExactArcs T) (e : Fin G.numEdges)
    (U : ∀ f : Fin G.numEdges, f ≠ e → Set I)
    (near : ∀ f hfe, U f hfe ∈ 𝓝 (P.kTime f e hfe)) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ f (hfe : f ≠ e) a b,
      Piece (fun z => tubeHeight (range (D.path e)) (D.path f z)) r (P.kTime f e hfe) a b →
        Icc a b ⊆ U f hfe :=
  eventually_all.mpr fun f => eventually_all.mpr fun hfe =>
    D.k_piece_near ex hfe (near f hfe)

end PlanarDrawing
end Db666.D2Geometry

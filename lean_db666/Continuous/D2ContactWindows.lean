import D2Spine

/-!
All residual contacts on a polygonal spine admit simultaneous disjoint
closed neighbourhoods. A single radius works in any prescribed local
charts and keeps each neighbourhood away from every edge missing its
centre. Several incident edges may give the same contact point.
-/

open Set Metric Filter Topology
open scoped unitInterval

namespace Db666.D2Geometry

open D2Incidence D2Plane ContinuousCrossingOrder

variable {S : S2JordanSchoenfliesModel} {G : SimpleGraphFin}
variable [TopologicalSpace S.Point] {T : TopologicalS2Thrackle S G}
variable {P : ParameterizedEdges T}

private theorem small_window {p : Plane} {U : Set Plane} (h : U ∈ 𝓝 p) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), closedBall p r ⊆ U := by
  obtain ⟨δ, pos, sub⟩ := Metric.mem_nhds_iff.mp h
  filter_upwards [Ioo_mem_nhdsGT pos] with r hr
  exact (closedBall_subset_ball hr.2).trans sub

namespace PlanarDrawing

variable (D : PlanarDrawing P) (c : Cut G)

def contacts : Set Plane :=
  {p | ∃ e, c.Residual e ∧ ∃ t : I, c.OnPath T (P.edgePath e t) ∧ D.path e t = p}

/-- Each residual edge contributes at most the two encounters with the
arms of the cut. The two projected points can coincide at the hub. -/
theorem contacts_finite (exactArcs : ExactArcs T) : (D.contacts c).Finite := by
  let hits (e : Fin G.numEdges) : Set Plane :=
    {p | c.Residual e ∧ ∃ t : I, c.OnPath T (P.edgePath e t) ∧ D.path e t = p}
  have finite (e : Fin G.numEdges) : (hits e).Finite := by
    by_cases he : c.Residual e
    · obtain ⟨x, y, only, _⟩ := c.encounters T he
      apply ((finite_singleton (D.proj y)).insert (D.proj x)).subset
      rintro _ ⟨_, t, on, rfl⟩
      have edge := (range_iff P exactArcs e _).mp ⟨t, rfl⟩
      rw [← D.proj_edge]
      exact ((only _).mp ⟨edge, on⟩).imp (congrArg D.proj) (congrArg D.proj)
    · simp [hits, he]
  exact (finite_iUnion finite).subset fun _ h => mem_iUnion.mpr h

theorem windows (exactArcs : ExactArcs T) (U : Plane → Set Plane)
    (hu : ∀ p ∈ D.contacts c, U p ∈ 𝓝 p) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ),
      (∀ p ∈ D.contacts c, closedBall p r ⊆ U p) ∧
      (∀ p ∈ D.contacts c, ∀ q ∈ D.contacts c, p ≠ q →
        Disjoint (closedBall p r) (closedBall q r)) ∧
      (∀ p ∈ D.contacts c, ∀ e, p ∉ range (D.path e) →
        Disjoint (closedBall p r) (range (D.path e))) := by
  have finite := D.contacts_finite c exactArcs
  refine eventually_and.mpr ⟨(eventually_all_finite finite).mpr
    (fun p hp => small_window (hu p hp)), eventually_and.mpr ⟨?_, ?_⟩⟩
  · refine (eventually_all_finite finite).mpr fun p _ =>
      (eventually_all_finite finite).mpr fun q _ =>
      eventually_imp_distrib_left.mpr fun ne => ?_
    filter_upwards [Ioo_mem_nhdsGT (half_pos (dist_pos.mpr ne))] with r hr
    exact closedBall_disjoint_closedBall (by linarith [hr.2])
  · refine (eventually_all_finite finite).mpr fun p _ =>
      eventually_all.mpr fun e => eventually_imp_distrib_left.mpr fun off => ?_
    have cont : Continuous (D.path e) :=
      OnePoint.isOpenEmbedding_coe.isEmbedding.continuous_iff.mpr
        ((D.ψ.continuous.comp (P.edgePath e).continuous).congr (D.realize e))
    have near : (range (D.path e))ᶜ ∈ 𝓝 p :=
      (isCompact_range cont).isClosed.isOpen_compl.mem_nhds off
    exact (small_window near).mono fun _ sub => disjoint_left.mpr fun _ h => sub h

end PlanarDrawing
end Db666.D2Geometry

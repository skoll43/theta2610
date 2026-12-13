import KContact
import D2Tube

/-!
# K §2. Separating residual intersections from the closed tube

There is one contact for each pair of distinct edges. The contacts not
on the cut have positive height. Taking a common small radius excludes
all of them, including from the boundary of the tube.
-/

open Set Filter Topology
open scoped unitInterval

namespace Db666.D2Geometry.PlanarDrawing

open D2Incidence D2Plane ContinuousCrossingOrder

variable {S : S2JordanSchoenfliesModel} {G : SimpleGraphFin}
variable [TopologicalSpace S.Point] {T : TopologicalS2Thrackle S G}
variable {P : ParameterizedEdges T} {D : PlanarDrawing P}
variable {f g e : Fin G.numEdges} {r : ℝ}

def KSeparate (D : PlanarDrawing P) (e : Fin G.numEdges) (r : ℝ) : Prop :=
  ∀ f g, f ≠ g → ∀ a b, D.path f a = D.path g b →
    tubeHeight (range (D.path e)) (D.path f a) ≤ r → D.path f a ∈ range (D.path e)

theorem k_axis (D : PlanarDrawing P) (ex : ExactArcs T) (e : Fin G.numEdges) (x : S.Point) :
    tubeHeight (range (D.path e)) (D.ψ x) = 0 ↔ OnEdge T e x := by
  rw [tubeHeight_zero (isCompact_range (D.path_continuous e)) (range_nonempty _),
    ← range_iff P ex]
  constructor
  · rintro ⟨_, ⟨t, rfl⟩, eq⟩
    exact ⟨t, D.ψ.injective ((D.realize e t).trans eq.symm)⟩
  · rintro ⟨t, rfl⟩
    exact ⟨_, mem_range_self t, D.realize e t⟩

theorem k_separate (D : PlanarDrawing P) (ex : ExactArcs T) (e : Fin G.numEdges) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), D.KSeparate e r := by
  unfold KSeparate
  refine eventually_all.mpr fun f => eventually_all.mpr fun g => eventually_all.mpr fun ne => ?_
  let p := D.path f (P.kTime f g ne)
  have atPoint : ∀ᶠ r in 𝓝[>] (0 : ℝ), tubeHeight (range (D.path e)) p ≤ r →
      p ∈ range (D.path e) := by
    by_cases on : p ∈ range (D.path e)
    · exact Eventually.of_forall fun _ _ => on
    have pos : 0 < tubeHeight (range (D.path e)) p := by
      refine (tubeHeight_nonneg _ _).lt_of_ne fun eq => ?_
      obtain ⟨q, hq, same⟩ := (tubeHeight_zero (isCompact_range (D.path_continuous e))
        (range_nonempty _) _).mp eq.symm
      exact on ((OnePoint.coe_injective same).symm ▸ hq)
    filter_upwards [Ioo_mem_nhdsGT pos] with r hr low
    exact (hr.2.not_ge low).elim
  filter_upwards [atPoint] with r sep a b eq
  rw [((D.kTime_eq_iff ex ne _ _).mp eq).1]
  exact sep

/-- A vertex may be isolated, so evaluate its height on the sphere. -/
theorem k_vertices (D : PlanarDrawing P) (ex : ExactArcs T) (e : Fin G.numEdges) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ v, ¬ Incident G e v →
      r < tubeHeight (range (D.path e)) (D.ψ (T.vertexPos v)) := by
  refine eventually_all.mpr fun v => eventually_imp_distrib_left.mpr fun off => ?_
  have pos : 0 < tubeHeight (range (D.path e)) (D.ψ (T.vertexPos v)) := by
    refine (tubeHeight_nonneg _ _).lt_of_ne fun eq => off ?_
    exact (vertex_on_edge T e v).mp ((D.k_axis ex e _).mp eq.symm)
  filter_upwards [Ioo_mem_nhdsGT pos] with r hr
  exact hr.2

namespace KSeparate

theorem transverse (sep : D.KSeparate e r) (ex : ExactArcs T)
    (hfe : f ≠ e) (hge : g ≠ e) {x : S.Point}
    (hx : S.crossesTransverselyAt (T.edgeArc f) (T.edgeArc g) x) :
    r < tubeHeight (range (D.path e)) (D.ψ x) := by
  have fg : f ≠ g := by
    rintro rfl
    exact S.transverse_irrefl _ _ hx
  obtain ⟨fx, gx⟩ := S.transverse_in_interior _ _ _ hx
  obtain ⟨a, ha⟩ := (P.range_eq f x).mpr (S.arc_interior_subset _ _ fx)
  obtain ⟨b, hb⟩ := (P.range_eq g x).mpr (S.arc_interior_subset _ _ gx)
  have same := D.path_eq.mpr (ha.trans hb.symm)
  refine lt_of_not_ge fun low => ?_
  rw [← ha, D.realize] at low
  obtain ⟨t, ht⟩ := sep f g fg a b same low
  have on := (range_iff P ex e x).mp ⟨t, (D.path_eq.mp ht).trans ha⟩
  rcases on with rfl | rfl | inside
  · exact T.edge_no_extra_vertex _ _ fx
  · exact T.edge_no_extra_vertex _ _ fx
  · exact T.no_triple_crossing f g e _ fg hfe hge fx gx inside

theorem crossing (sep : D.KSeparate e r) (ex : ExactArcs T)
    (hfe : f ≠ e) (hge : g ≠ e) (hc : G.mustCross f g = true) :
    r < tubeHeight (range (D.path e)) (D.path f (P.crossingParameter f g hc)) := by
  rw [← D.realize]
  exact sep.transverse ex hfe hge (P.crossingParameter_spec f g hc)

/-- Ports on the positive level cannot be shared by distinct edges. -/
theorem boundary_ne (sep : D.KSeparate e r) (pos : 0 < r) (fg : f ≠ g)
    {a : I} (level : tubeHeight (range (D.path e)) (D.path f a) = r) (b : I) :
    D.path f a ≠ D.path g b := by
  intro eq
  have on := sep f g fg a b eq level.le
  have zero := (tubeHeight_zero (isCompact_range (D.path_continuous e))
    (range_nonempty _) _).mpr ⟨_, on, rfl⟩
  exact pos.ne (zero.symm.trans level)

end KSeparate
end Db666.D2Geometry.PlanarDrawing

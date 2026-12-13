import KPort
import D2SpineChords
import D2ChordPath
import D2PolygonTheta

/-!
# K1. Three exterior legs form a tripod

The affine parameter map from the incident endpoint to the port
works in either storage direction. Its germ has the outgoing
direction of the original edge at the vertex.
-/

open Set Filter Topology
open scoped unitInterval

namespace Db666.D2Geometry.KLegTime

open D2Incidence D2Plane ContinuousCrossingOrder

variable {S : S2JordanSchoenfliesModel} {G : SimpleGraphFin} [TopologicalSpace S.Point]
variable {T : TopologicalS2Thrackle S G} {P : ParameterizedEdges T} {D : PlanarDrawing P}
variable {e f g h : Fin G.numEdges} {r : ℝ} {v : Fin G.numVerts} {x y z : I}

noncomputable def path (_ : KLegTime D e r v f x) : I → Plane :=
  D.path f ∘ chordTime (terminalTime G v f) x

variable (a : KLegTime D e r v f x) (b : KLegTime D e r v g y) (c : KLegTime D e r v h z)

theorem path_start : a.path 0 = D.proj (T.vertexPos v) := by
  rw [path, Function.comp_apply, chordTime_zero, ← D.proj_edge, terminal_pos P a.inc]

theorem path_end : a.path 1 = D.path f x := by simp [path]

theorem path_continuous : Continuous a.path :=
  (D.continuous f).comp (chordTime_continuous _ _)

theorem path_injective : Function.Injective a.path := by
  intro i j eq
  exact chordTime_injective a.ne (P.injective f (D.path_eq.mp eq))

theorem path_range : range a.path = D.path f '' uIcc (terminalTime G v f) x := by
  rw [path, range_comp, chordTime_range]

theorem path_level : tubeHeight (range (D.path e)) (a.path 1) = r :=
  a.path_end.symm ▸ a.level

theorem path_strict {s : I} (hs : s ≠ 1) :
    r < tubeHeight (range (D.path e)) (a.path s) := by
  apply a.outside _ (chordTime_mem _ _ _)
  exact fun eq => hs (chordTime_injective a.ne (eq.trans (chordTime_one _ _).symm))

theorem path_exterior (s : I) : r ≤ tubeHeight (range (D.path e)) (a.path s) := by
  by_cases last : s = 1
  · exact last.symm ▸ a.path_level.ge
  · exact (a.path_strict last).le

theorem path_toward : StartsToward a.path 0 1 (D.chord v f) := by
  have tend : Tendsto (chordTime (terminalTime G v f) x) (𝓝 0) (𝓝 (terminalTime G v f)) := by
    simpa only [chordTime_zero] using (chordTime_continuous (terminalTime G v f) x).tendsto 0
  filter_upwards [tend.eventually (D.starts_terminal v f x)] with s hs _ ne
  rw [path, Function.comp_apply, Function.comp_apply, chordTime_zero]
  exact hs (chordTime_mem _ _ _) (fun eq =>
    ne (chordTime_injective a.ne (eq.trans (chordTime_zero _ _).symm)))

/-- The shared endpoint is the only intersection, even if the two
ports land on different kinds of boundary stretches. -/
theorem fork (ex : ExactArcs T) (fg : f ≠ g) : Fork a.path b.path := by
  refine ⟨a.path_start.trans b.path_start.symm, ?_⟩
  intro i j eq
  let u := chordTime (terminalTime G v f) x i
  let w := chordTime (terminalTime G v g) y j
  have hit : P.edgePath f u = P.edgePath g w := D.path_eq.mp eq
  have center : P.edgePath f u = T.vertexPos v :=
    (shared_intersection T fg a.inc b.inc _).mp
      ⟨(range_iff P ex f _).mp ⟨u, rfl⟩, (range_iff P ex g _).mp ⟨w, hit.symm⟩⟩
  have root : a.path i = a.path 0 := by
    rw [a.path_start, ← center, D.proj_edge]
    rfl
  exact ⟨a.path_injective root,
    b.path_injective (eq.symm.trans (root.trans (a.path_start.trans b.path_start.symm)))⟩

include a b in
theorem port_ne (ex : ExactArcs T) (fg : f ≠ g) : D.path f x ≠ D.path g y := by
  intro eq
  have hit := a.path_end.trans (eq.trans b.path_end.symm)
  exact one_ne_zero ((a.fork b ex fg).2 1 1 hit).1

theorem tripod (ex : ExactArcs T) (fg : f ≠ g) (gh : g ≠ h) (hf : h ≠ f) :
    Tripod a.path b.path c.path :=
  ⟨a.path_continuous, b.path_continuous, c.path_continuous,
    a.fork b ex fg, b.fork c ex gh, c.fork a ex hf⟩

end Db666.D2Geometry.KLegTime

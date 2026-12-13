import Mathlib.Topology.Path
import Db666Verify.FilkovicTKBridge

/-!
Crossing orders extracted from injective continuous parametrizations.

The input gives actual paths with the prescribed endpoints and exactly the
existing arc images. No crossing order, distinctness of crossing parameters,
or SAT satisfiability is an input. Existence/uniqueness of crossings and the
absence of triple crossings are the corresponding fields of the given T.

Crossing signs remain explicit antisymmetric data; no orientation/sign theorem
for a concrete sphere is claimed here. The ambient topology is also explicit.
-/

open scoped unitInterval

namespace Db666.ContinuousCrossingOrder

variable {S : S2JordanSchoenfliesModel} {G : SimpleGraphFin}
variable [TopologicalSpace S.Point]

/-- Faithful, oriented parametrizations of all original edge arcs. -/
structure ParameterizedEdges (T : TopologicalS2Thrackle S G) where
  edgePath : (e : Fin G.numEdges) →
    Path (T.vertexPos (G.endpoints e).1) (T.vertexPos (G.endpoints e).2)
  injective : ∀ e, Function.Injective (edgePath e)
  range_eq : ∀ e p, p ∈ Set.range (edgePath e) ↔ S.arcMem (T.edgeArc e) p

namespace ParameterizedEdges

variable {T : TopologicalS2Thrackle S G} (P : ParameterizedEdges T)

theorem exists_crossing_parameter (e x : Fin G.numEdges)
    (hcross : G.mustCross e x = true) :
    ∃ t : I, S.crossesTransverselyAt (T.edgeArc e) (T.edgeArc x) (P.edgePath e t) := by
  obtain ⟨point, hpoint⟩ := T.disjoint_exists_transverse e x hcross
  have hinterior := (S.transverse_in_interior _ _ _ hpoint).1
  obtain ⟨time, htime⟩ := (P.range_eq e point).mpr (S.arc_interior_subset _ _ hinterior)
  refine ⟨time, ?_⟩
  rw [htime]
  exact hpoint

noncomputable def crossingParameter (e x : Fin G.numEdges)
    (hcross : G.mustCross e x = true) : I :=
  Classical.choose (P.exists_crossing_parameter e x hcross)

theorem crossingParameter_spec (e x : Fin G.numEdges)
    (hcross : G.mustCross e x = true) :
    S.crossesTransverselyAt (T.edgeArc e) (T.edgeArc x)
      (P.edgePath e (P.crossingParameter e x hcross)) :=
  Classical.choose_spec (P.exists_crossing_parameter e x hcross)

theorem crossing_parameter_unique (e x : Fin G.numEdges)
    (hcross : G.mustCross e x = true) (first second : I)
    (hfirst : S.crossesTransverselyAt (T.edgeArc e) (T.edgeArc x) (P.edgePath e first))
    (hsecond : S.crossesTransverselyAt (T.edgeArc e) (T.edgeArc x) (P.edgePath e second)) :
    first = second := by
  apply P.injective e
  have hf := S.transverse_in_interior _ _ _ hfirst
  have hs := S.transverse_in_interior _ _ _ hsecond
  exact T.disjoint_unique_intersection e x _ _ hcross hf.1 hf.2 hs.1 hs.2

/-- The selected path parameter is tied to the original crossing lookup data. -/
theorem crossingParameter_at_crossPos (e x : Fin G.numEdges)
    (hcross : G.mustCross e x = true) (vertex : Fin T.numCrossVerts)
    (hlookup : T.crossingOf e x = some vertex) :
    P.edgePath e (P.crossingParameter e x hcross) = T.crossPos vertex := by
  have hf := S.transverse_in_interior _ _ _ (P.crossingParameter_spec e x hcross)
  have hs := S.transverse_in_interior _ _ _ ((T.crossingOf_some_iff e x vertex).mp hlookup)
  exact T.disjoint_unique_intersection e x _ _ hcross hf.1 hf.2 hs.1 hs.2

theorem crossingParameter_ne_zero (e x : Fin G.numEdges)
    (hcross : G.mustCross e x = true) : P.crossingParameter e x hcross ≠ 0 := by
  intro hzero
  have hinterior := (S.transverse_in_interior _ _ _ (P.crossingParameter_spec e x hcross)).1
  apply T.edge_no_extra_vertex e (G.endpoints e).1
  simpa [hzero] using hinterior

theorem crossingParameter_ne_one (e x : Fin G.numEdges)
    (hcross : G.mustCross e x = true) : P.crossingParameter e x hcross ≠ 1 := by
  intro hone
  have hinterior := (S.transverse_in_interior _ _ _ (P.crossingParameter_spec e x hcross)).1
  apply T.edge_no_extra_vertex e (G.endpoints e).2
  simpa [hone] using hinterior

theorem crossingParameter_interior (e x : Fin G.numEdges)
    (hcross : G.mustCross e x = true) :
    0 < (P.crossingParameter e x hcross : ℝ) ∧
      (P.crossingParameter e x hcross : ℝ) < 1 := by
  constructor
  · apply lt_of_le_of_ne (P.crossingParameter e x hcross).property.1
    intro heq
    apply P.crossingParameter_ne_zero e x hcross
    apply Subtype.ext
    exact heq.symm
  · apply lt_of_le_of_ne (P.crossingParameter e x hcross).property.2
    intro heq
    apply P.crossingParameter_ne_one e x hcross
    apply Subtype.ext
    exact heq

private theorem mustCross_ne (e x : Fin G.numEdges) (hcross : G.mustCross e x = true) : e ≠ x := by
  intro heq
  subst heq
  simp [SimpleGraphFin.mustCross] at hcross

/-- Distinct crossing edges have distinct times; this is derived from no triple crossings. -/
theorem crossingParameter_injective (e x y : Fin G.numEdges)
    (hx : G.mustCross e x = true) (hy : G.mustCross e y = true)
    (heq : P.crossingParameter e x hx = P.crossingParameter e y hy) : x = y := by
  by_contra hxy
  have hpx := S.transverse_in_interior _ _ _ (P.crossingParameter_spec e x hx)
  have hpy := S.transverse_in_interior _ _ _ (P.crossingParameter_spec e y hy)
  have hy_at_x : S.arcInterior (T.edgeArc y) (P.edgePath e (P.crossingParameter e x hx)) := by
    rw [heq]
    exact hpy.2
  exact T.no_triple_crossing e x y _ (mustCross_ne e x hx) (mustCross_ne e y hy)
    hxy hpx.1 hpx.2 hy_at_x

/-- Total function used by the existing Boolean pattern API; noncrossing pairs use zero. -/
noncomputable def crossingTime (e x : Fin G.numEdges) : ℝ :=
  if hcross : G.mustCross e x = true then (P.crossingParameter e x hcross : ℝ) else 0

theorem crossingTime_eq_parameter (e x : Fin G.numEdges) (hcross : G.mustCross e x = true) :
    P.crossingTime e x = (P.crossingParameter e x hcross : ℝ) := by
  simp [crossingTime, hcross]

theorem crossingTime_injective (e x y : Fin G.numEdges)
    (hx : G.mustCross e x = true) (hy : G.mustCross e y = true)
    (heq : P.crossingTime e x = P.crossingTime e y) : x = y := by
  rw [P.crossingTime_eq_parameter e x hx, P.crossingTime_eq_parameter e y hy] at heq
  exact P.crossingParameter_injective e x y hx hy (Subtype.ext heq)

/-- Extract the real order, retaining the already justified local rotation of T. -/
noncomputable def toCrossingPattern
    (crossSign : Fin G.numEdges → Fin G.numEdges → Bool)
    (hsign : ∀ e x, G.mustCross e x = true → crossSign e x = !(crossSign x e)) :
    CrossingPattern G where
  sgn := crossSign
  sgn_antisymm := hsign
  crossOrder := fun e x y => decide (P.crossingTime e x < P.crossingTime e y)
  crossOrder_irrefl := by intro e x; simp
  crossOrder_asym := by
    intro e x y _ _ hxy
    exact decide_eq_false (not_lt_of_ge (le_of_lt (of_decide_eq_true hxy)))
  crossOrder_trans := by
    intro e x y z _ _ _ hxy hyz
    exact decide_eq_true (lt_trans (of_decide_eq_true hxy) (of_decide_eq_true hyz))
  crossOrder_total := by
    intro e x y hx hy hne
    have htime : P.crossingTime e x ≠ P.crossingTime e y :=
      fun heq => hne (P.crossingTime_injective e x y hx hy heq)
    rcases lt_or_gt_of_ne htime with hlt | hgt
    · exact Or.inl (decide_eq_true hlt)
    · exact Or.inr (decide_eq_true hgt)
  rot := T.inducedRot
  rotInv := T.inducedRotInv
  rot_preserves_vert := T.inducedRot_preserves_vert
  rot_left_inv := T.inducedRot_left_inv
  rot_right_inv := T.inducedRot_right_inv
  rot_single_cycle := by
    intro vertex halfedge hvert hdegree
    have hdart : T.dartVert (T.endpointDart halfedge.1 halfedge.2) = Sum.inl vertex := by
      rw [T.endpointDart_vert]
      exact congrArg Sum.inl hvert
    have hcycle := T.origVert_single_cycle vertex _ hdart hdegree
    constructor
    · intro steps hpositive hless heq
      have heqDart := congrArg (fun pair => T.endpointDart pair.1 pair.2) heq
      rw [T.endpointDart_iter_inducedRot halfedge steps] at heqDart
      exact hcycle.1 steps hpositive hless heqDart
    · apply T.endpointDart_inj
      rw [T.endpointDart_iter_inducedRot halfedge (G.vertexDeg vertex)]
      exact hcycle.2

theorem crossOrder_eq_time
    (crossSign : Fin G.numEdges → Fin G.numEdges → Bool)
    (hsign : ∀ e x, G.mustCross e x = true → crossSign e x = !(crossSign x e))
    (e x y : Fin G.numEdges) :
    (P.toCrossingPattern crossSign hsign).crossOrder e x y = true ↔
      P.crossingTime e x < P.crossingTime e y := by
  simp [toCrossingPattern]

end ParameterizedEdges
end Db666.ContinuousCrossingOrder

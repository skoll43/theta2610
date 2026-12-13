import D2ConcreteTheta

/-!
# Transport of a parametrized drawing to the concrete sphere

A sphere homeomorphism carries all edge paths and all vertex positions,
including isolated vertices. Exactness identifies the open path interval
with the abstract arc interior. At each independent pair an explicit
axes chart is required only at its unique crossing. The resulting concrete
transverse predicate agrees with the original one on every pair of edges.
-/

open Set
open scoped unitInterval

namespace Db666.D2Geometry.SphereTransport

open D2Plane ContinuousCrossingOrder

noncomputable section

variable {S : S2JordanSchoenfliesModel} [TopologicalSpace S.Point]

section General

variable {G : SimpleGraphFin} {T : TopologicalS2Thrackle S G}
variable (P : ParameterizedEdges T) (ψ : S.Point ≃ₜ Sphere)

def arc (e : Fin G.numEdges) : Concrete.SimpleArc where
  path := ψ ∘ P.edgePath e
  continuous := ψ.continuous.comp (P.edgePath e).continuous
  injective := ψ.injective.comp (P.injective e)

/-- A simultaneous local chart for each independent pair. Either edge
may be the horizontal axis, independently at each crossing. -/
def Charts : Prop :=
  ∀ e d (hc : G.mustCross e d = true),
    Concrete.Axes (arc P ψ e) (arc P ψ d) (ψ (P.edgePath e (P.crossingParameter e d hc))) ∨
    Concrete.Axes (arc P ψ d) (arc P ψ e) (ψ (P.edgePath e (P.crossingParameter e d hc)))

theorem mem_iff (e : Fin G.numEdges) (p : S.Point) :
    ψ p ∈ range (arc P ψ e).path ↔ S.arcMem (T.edgeArc e) p := by
  rw [← P.range_eq]
  exact ⟨fun ⟨t, eq⟩ => ⟨t, ψ.injective eq⟩,
    fun ⟨t, eq⟩ => ⟨t, congrArg ψ eq⟩⟩

variable (h : ExactArcs T) (charts : Charts P ψ)

include h in
theorem interior_iff (e : Fin G.numEdges) (p : S.Point) :
    (arc P ψ e).Interior (ψ p) ↔ S.arcInterior (T.edgeArc e) p := by
  constructor
  · rintro ⟨t, ht, eq⟩
    have pt : P.edgePath e t = p := ψ.injective eq
    rcases (range_iff P h e p).mp ⟨t, pt⟩ with a | b | inside
    · exact (ht.1.ne' (P.injective e (pt.trans (a.trans (P.edgePath e).source.symm)))).elim
    · exact (ht.2.ne (P.injective e (pt.trans (b.trans (P.edgePath e).target.symm)))).elim
    · exact inside
  · intro inside
    obtain ⟨t, eq⟩ := (P.range_eq e p).mpr (S.arc_interior_subset _ _ inside)
    refine ⟨t, ?_, congrArg ψ eq⟩
    rw [mem_Ioo, unitInterval.pos_iff_ne_zero, unitInterval.lt_one_iff_ne_one]
    constructor
    · rintro rfl
      exact T.edge_no_extra_vertex _ _ ((eq.symm.trans (P.edgePath e).source) ▸ inside)
    · rintro rfl
      exact T.edge_no_extra_vertex _ _ ((eq.symm.trans (P.edgePath e).target) ▸ inside)

omit [TopologicalSpace S.Point] in
private theorem must_cross {e d : Fin G.numEdges} {p : S.Point} (ne : e ≠ d)
    (a : S.arcInterior (T.edgeArc e) p) (b : S.arcInterior (T.edgeArc d) p) :
    G.mustCross e d = true := by
  cases hc : G.mustCross e d with
  | false => exact (T.adj_no_interior_intersection e d p ne hc ⟨a,b⟩).elim
  | true => rfl

include h charts in
theorem crosses_iff (e d : Fin G.numEdges) (p : S.Point) :
    Concrete.Crosses (arc P ψ e) (arc P ψ d) (ψ p) ↔
      S.crossesTransverselyAt (T.edgeArc e) (T.edgeArc d) p := by
  constructor
  · intro cross
    have ne : e ≠ d := by
      rintro rfl
      exact Concrete.model.transverse_irrefl _ _ cross
    have a := (interior_iff P ψ h e p).mp cross.1
    have b := (interior_iff P ψ h d p).mp cross.2.1
    have hc := must_cross ne a b
    obtain ⟨q, tr⟩ := T.disjoint_exists_transverse e d hc
    obtain ⟨c, f⟩ := S.transverse_in_interior _ _ _ tr
    rw [T.disjoint_unique_intersection e d p q hc a b c f]
    exact tr
  · intro cross
    have ne : e ≠ d := by
      rintro rfl
      exact S.transverse_irrefl _ _ cross
    obtain ⟨a, b⟩ := S.transverse_in_interior _ _ _ cross
    refine ⟨(interior_iff P ψ h e p).mpr a, (interior_iff P ψ h d p).mpr b, ?_⟩
    have hc := must_cross ne a b
    obtain ⟨c, f⟩ := S.transverse_in_interior _ _ _ (P.crossingParameter_spec e d hc)
    rw [T.disjoint_unique_intersection e d p _ hc a b c f]
    exact charts e d hc

/-- Copy all combinatorial fields, including both orbit decompositions.
Only positions and arcs are changed by the sphere homeomorphism. -/
def drawing : TopologicalS2Thrackle Concrete.model G where
  vertexPos v := ψ (T.vertexPos v)
  vertexPos_inj _ _ eq := T.vertexPos_inj _ _ (ψ.injective eq)
  edgeArc := arc P ψ
  edge_endpoints e := Prod.ext (congrArg ψ (P.edgePath e).source)
    (congrArg ψ (P.edgePath e).target)
  edge_no_extra_vertex e v inside :=
    T.edge_no_extra_vertex e v ((interior_iff P ψ h e _).mp inside)
  adj_no_interior_intersection := by
    intro e d p ne hc both
    obtain ⟨q,rfl⟩ := ψ.surjective p
    exact T.adj_no_interior_intersection e d q ne hc
      ⟨(interior_iff P ψ h e q).mp both.1, (interior_iff P ψ h d q).mp both.2⟩
  disjoint_exists_transverse := by
    intro e d hc
    obtain ⟨p,tr⟩ := T.disjoint_exists_transverse e d hc
    exact ⟨ψ p, (crosses_iff P ψ h charts e d p).mpr tr⟩
  disjoint_unique_intersection := by
    intro e d p q hc ep dp eq dq
    obtain ⟨x,rfl⟩ := ψ.surjective p
    obtain ⟨y,rfl⟩ := ψ.surjective q
    exact congrArg ψ (T.disjoint_unique_intersection e d x y hc
      ((interior_iff P ψ h e x).mp ep) ((interior_iff P ψ h d x).mp dp)
      ((interior_iff P ψ h e y).mp eq) ((interior_iff P ψ h d y).mp dq))
  no_triple_crossing := by
    intro e d f p ed ef df ep dp fp
    obtain ⟨q,rfl⟩ := ψ.surjective p
    exact T.no_triple_crossing e d f q ed ef df
      ((interior_iff P ψ h e q).mp ep) ((interior_iff P ψ h d q).mp dp)
      ((interior_iff P ψ h f q).mp fp)
  numCrossVerts := T.numCrossVerts
  crossPos x := ψ (T.crossPos x)
  crossPos_inj _ _ eq := T.crossPos_inj _ _ (ψ.injective eq)
  crossPos_surj := by
    intro e d p tr
    obtain ⟨q,rfl⟩ := ψ.surjective p
    obtain ⟨x,hx⟩ := T.crossPos_surj e d q ((crosses_iff P ψ h charts e d q).mp tr)
    exact ⟨x,congrArg ψ hx⟩
  crossingOf := T.crossingOf
  crossingPair := T.crossingPair
  crossingOf_some_iff e d x :=
    (T.crossingOf_some_iff e d x).trans (crosses_iff P ψ h charts e d _).symm
  crossingPair_geom x := ⟨(T.crossingPair_geom x).1,
    (crosses_iff P ψ h charts _ _ _).mpr (T.crossingPair_geom x).2⟩
  numPlanarEdges := T.numPlanarEdges
  sigma := T.sigma
  sigmaInv := T.sigmaInv
  sigma_left_inv := T.sigma_left_inv
  sigma_right_inv := T.sigma_right_inv
  dartVert := T.dartVert
  dartVert_sigma := T.dartVert_sigma
  dartEdge := T.dartEdge
  dartDir := T.dartDir
  dartEdge_twin := T.dartEdge_twin
  endpointDart := T.endpointDart
  endpointDartInv := T.endpointDartInv
  endpointDart_vert := T.endpointDart_vert
  endpointDart_edge := T.endpointDart_edge
  endpointDart_left_inv := T.endpointDart_left_inv
  endpointDart_right_inv := T.endpointDart_right_inv
  origVert_single_cycle := T.origVert_single_cycle
  subdivided_edge_twin_is_crossing := T.subdivided_edge_twin_is_crossing
  crossDart := T.crossDart
  crossDart_vert := T.crossDart_vert
  crossDart_inj := T.crossDart_inj
  crossDart_surj := T.crossDart_surj
  crossDart_sigma := T.crossDart_sigma
  crossDart_edge := T.crossDart_edge
  crossDart_dir := T.crossDart_dir
  numFaces := T.numFaces
  vertexDecomp := T.vertexDecomp
  vertexDecomp_count := T.vertexDecomp_count
  faceDecomp := T.faceDecomp
  faceDecomp_count := T.faceDecomp_count
  schoenflies_euler_chi := T.schoenflies_euler_chi
  combMap_euler_chi := T.combMap_euler_chi

theorem vertexPos (v : Fin G.numVerts) :
    (drawing P ψ h charts).vertexPos v = ψ (T.vertexPos v) := rfl

theorem crossPos (x : Fin T.numCrossVerts) :
    (drawing P ψ h charts).crossPos x = ψ (T.crossPos x) := rfl

theorem edgePath (e : Fin G.numEdges) (t : I) :
    (Concrete.parameters (drawing P ψ h charts)).edgePath e t = ψ (P.edgePath e t) := rfl

theorem origSigmaFin :
    (drawing P ψ h charts).origSigmaFin = T.origSigmaFin := rfl

theorem crossingParameter (e d : Fin G.numEdges) (hc : G.mustCross e d = true) :
    (Concrete.parameters (drawing P ψ h charts)).crossingParameter e d hc =
      P.crossingParameter e d hc := by
  let Q := Concrete.parameters (drawing P ψ h charts)
  apply Q.crossing_parameter_unique e d hc _ _ (Q.crossingParameter_spec e d hc)
  exact (crosses_iff P ψ h charts e d _).mpr (P.crossingParameter_spec e d hc)

theorem crossingTime (e d : Fin G.numEdges) :
    (Concrete.parameters (drawing P ψ h charts)).crossingTime e d = P.crossingTime e d := by
  by_cases hc : G.mustCross e d = true
  · rw [ParameterizedEdges.crossingTime_eq_parameter _ e d hc,
      P.crossingTime_eq_parameter e d hc, crossingParameter]
  · simp [ParameterizedEdges.crossingTime, hc]

/-- The entire extracted pattern is unchanged for any common crossing signs. -/
theorem toCrossingPattern (s : Fin G.numEdges → Fin G.numEdges → Bool)
    (anti : ∀ e d, G.mustCross e d = true → s e d = !(s d e)) :
    (Concrete.parameters (drawing P ψ h charts)).toCrossingPattern s anti =
      P.toCrossingPattern s anti := by
  unfold ParameterizedEdges.toCrossingPattern
  rw [CrossingPattern.mk.injEq]
  refine ⟨rfl, ?_, rfl, rfl⟩
  funext e x y
  rw [crossingTime, crossingTime]

end General

variable {T : TopologicalS2Thrackle S theta2610SimpleGraph}
variable (P : ParameterizedEdges T) (ψ : S.Point ≃ₜ Sphere) (h : ExactArcs T) (charts : Charts P ψ)

theorem poleBits :
    extractTheta2610PoleBits (drawing P ψ h charts) = extractTheta2610PoleBits T := rfl

theorem rotation :
    theta2610RotOf (drawing P ψ h charts) = theta2610RotOf T := rfl

end

end Db666.D2Geometry.SphereTransport

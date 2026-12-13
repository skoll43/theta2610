import D2SimplePath
import D2Inversion

/-!
Transport of a parametrized thrackle to a planar redrawing. The new paths
have exactly the old equality relation on edge parameters. Their endpoints
and all meetings agree with the chosen sphere chart. The Jordan predicates
and transverse relation are transported from the given model. In particular
this construction does not assert a geometric transversality theorem about
the new curves.
-/

open Set
open scoped unitInterval

namespace Db666.D2Geometry

open D2Incidence D2Plane ContinuousCrossingOrder

variable {S : S2JordanSchoenfliesModel} {G : SimpleGraphFin}
variable [TopologicalSpace S.Point] {T : TopologicalS2Thrackle S G}

structure Redraw (P : ParameterizedEdges T) where
  F : Fin G.numEdges → I → Plane
  cf : ∀ e, Continuous (F e)
  same : ∀ e d t u, F e t = F d u ↔ P.edgePath e t = P.edgePath d u
  exactArcs : ExactArcs T
  ψ : S.Point ≃ₜ Sphere
  fix : ∀ e t, t = 0 ∨ t = 1 ∨ (∃ d, e ≠ d ∧ ∃ u, P.edgePath e t = P.edgePath d u) →
    ψ (P.edgePath e t) = (F e t : Sphere)

namespace Redraw

noncomputable section

variable {P : ParameterizedEdges T} (R : Redraw P)

def draw (e : Fin G.numEdges) (t : I) : Sphere := ↑(R.F e t)

theorem draw_eq_iff (e d : Fin G.numEdges) (t u : I) :
    R.draw e t = R.draw d u ↔ P.edgePath e t = P.edgePath d u :=
  OnePoint.coe_injective.eq_iff.trans (R.same e d t u)

theorem draw_injective (e : Fin G.numEdges) : Function.Injective (R.draw e) :=
  fun t u eq => P.injective e ((R.draw_eq_iff e e t u).mp eq)

private theorem source (e : Fin G.numEdges) :
    R.draw e 0 = R.ψ (T.vertexPos (G.endpoints e).1) :=
  (R.fix e 0 (.inl rfl)).symm.trans (congrArg R.ψ (P.edgePath e).source)

private theorem target (e : Fin G.numEdges) :
    R.draw e 1 = R.ψ (T.vertexPos (G.endpoints e).2) :=
  (R.fix e 1 (.inr (.inl rfl))).symm.trans (congrArg R.ψ (P.edgePath e).target)

include R in
private theorem old_interior (e : Fin G.numEdges) (t : I) :
    S.arcInterior (T.edgeArc e) (P.edgePath e t) ↔ t ∈ Ioo (0 : I) 1 := by
  rw [mem_Ioo, unitInterval.pos_iff_ne_zero, unitInterval.lt_one_iff_ne_one]
  constructor
  · intro h
    constructor
    · rintro rfl
      rw [(P.edgePath e).source] at h
      exact T.edge_no_extra_vertex _ _ h
    · rintro rfl
      rw [(P.edgePath e).target] at h
      exact T.edge_no_extra_vertex _ _ h
  · rintro ⟨h₀, h₁⟩
    rcases (range_iff P R.exactArcs e _).mp ⟨t, rfl⟩ with h | h | h
    · exact False.elim (h₀ (P.injective e (h.trans (P.edgePath e).source.symm)))
    · exact False.elim (h₁ (P.injective e (h.trans (P.edgePath e).target.symm)))
    · exact h

private theorem fix_cross {e d : Fin G.numEdges} {t : I}
    (h : S.crossesTransverselyAt (T.edgeArc e) (T.edgeArc d) (P.edgePath e t)) :
    R.ψ (P.edgePath e t) = R.draw e t := by
  have hd := (S.transverse_in_interior _ _ _ h).2
  obtain ⟨u, hu⟩ := (P.range_eq d _).mpr (S.arc_interior_subset _ _ hd)
  have ne : e ≠ d := by
    rintro rfl
    exact S.transverse_irrefl _ _ h
  exact R.fix e t (.inr (.inr ⟨d, ne, u, hu.symm⟩))

private theorem new_interior {e d : Fin G.numEdges} {p : Sphere}
    (h : S.crossesTransverselyAt (T.edgeArc e) (T.edgeArc d) (R.ψ.symm p)) :
    p ∈ R.draw e '' Ioo (0 : I) 1 := by
  have he := (S.transverse_in_interior _ _ _ h).1
  obtain ⟨t, ht⟩ := (P.range_eq e _).mpr (S.arc_interior_subset _ _ he)
  rw [← ht] at h he
  refine ⟨t, (R.old_interior e t).mp he, ?_⟩
  rw [← R.fix_cross h, ht, R.ψ.apply_symm_apply]

/-- At a meeting of distinct redrawn edges, both interior witnesses
pull back to the original point under the chart. -/
private theorem at_meeting {e d : Fin G.numEdges} {p : Sphere} (ne : e ≠ d)
    (he : p ∈ R.draw e '' Ioo (0 : I) 1) (hd : p ∈ R.draw d '' Ioo (0 : I) 1) :
    S.arcInterior (T.edgeArc e) (R.ψ.symm p) ∧
      S.arcInterior (T.edgeArc d) (R.ψ.symm p) := by
  obtain ⟨t, ht, rfl⟩ := he
  obtain ⟨u, hu, eq⟩ := hd
  have old := (R.draw_eq_iff e d t u).mp eq.symm
  have fixed : R.ψ (P.edgePath e t) = R.draw e t :=
    R.fix e t (.inr (.inr ⟨d, ne, u, old⟩))
  rw [← fixed, R.ψ.symm_apply_apply]
  exact ⟨(R.old_interior e t).mpr ht, old.symm ▸ (R.old_interior d u).mpr hu⟩

/-- Each new arc is given by its full range and the image of the open
parameter interval. The original Jordan data use the inverse chart. -/
abbrev model : S2JordanSchoenfliesModel where
  Point := Sphere
  SimpleArc := Fin G.numEdges
  JordanCurve := S.JordanCurve
  arcMem e p := p ∈ range (R.draw e)
  arcInterior e p := p ∈ R.draw e '' Ioo (0 : I) 1
  arcEndpoints e := (R.draw e 0, R.draw e 1)
  arc_endpoints_ne e := (R.draw_injective e).ne zero_ne_one
  arc_endpoints_mem _ := ⟨⟨0, rfl⟩, ⟨1, rfl⟩⟩
  arc_interior_subset _ _ h := image_subset_range _ _ h
  arc_interior_ne_endpoints := by
    rintro e _ ⟨t, ht, rfl⟩
    exact ⟨(R.draw_injective e).ne ht.1.ne', (R.draw_injective e).ne ht.2.ne⟩
  curveMem J p := S.curveMem J (R.ψ.symm p)
  sideOf J p := S.sideOf J (R.ψ.symm p)
  crossOdd p q := S.crossOdd (R.ψ.symm p) (R.ψ.symm q)
  jordan_separation_parity J _ _ := S.jordan_separation_parity J _ _
  schoenflies_two_disks_nonempty := by
    intro J
    obtain ⟨⟨p, hp⟩, ⟨q, hq⟩⟩ := S.schoenflies_two_disks_nonempty J
    exact ⟨⟨R.ψ p, by simpa only [Homeomorph.symm_apply_apply] using hp⟩,
      ⟨R.ψ q, by simpa only [Homeomorph.symm_apply_apply] using hq⟩⟩
  crossesTransverselyAt e d p :=
    S.crossesTransverselyAt (T.edgeArc e) (T.edgeArc d) (R.ψ.symm p)
  transverse_symm _ _ _ := S.transverse_symm _ _ _
  transverse_in_interior _ _ _ h :=
    ⟨R.new_interior h, R.new_interior ((S.transverse_symm _ _ _).mp h)⟩
  transverse_irrefl _ _ := S.transverse_irrefl _ _

/-- A vertex not incident to any edge is not constrained by `fix`.
Reserve a line strictly to the right of the compact union of all paths. -/
private theorem right_bound : ∃ m : ℝ, ∀ e t, (R.F e t).1 < m := by
  have hk : IsCompact (⋃ e, range (fun t => (R.F e t).1)) :=
    isCompact_iUnion fun e => isCompact_range (R.cf e).fst
  obtain ⟨m, hm⟩ := hk.bddAbove
  exact ⟨m + 1, fun e t => lt_of_le_of_lt (hm (mem_iUnion.mpr ⟨e, t, rfl⟩))
    (lt_add_one _)⟩

private def spare (v : Fin G.numVerts) : Sphere :=
  ↑((R.right_bound.choose, (v.val : ℝ)) : Plane)

private theorem spare_inj : Function.Injective R.spare := by
  intro v w eq
  have h : (v.val : ℝ) = w.val := congrArg Prod.snd (OnePoint.coe_injective eq)
  exact Fin.ext (Nat.cast_injective h)

private theorem spare_ne (v : Fin G.numVerts) (e : Fin G.numEdges) (t : I) :
    R.draw e t ≠ R.spare v := by
  intro h
  exact (R.right_bound.choose_spec e t).ne (congrArg Prod.fst (OnePoint.coe_injective h))

private def pos (v : Fin G.numVerts) : Sphere := by
  classical
  exact if ∃ e, Incident G e v then R.ψ (T.vertexPos v) else R.spare v

private theorem pos_incident {e : Fin G.numEdges} {v : Fin G.numVerts}
    (h : Incident G e v) : R.pos v = R.ψ (T.vertexPos v) :=
  ite_eq_left ⟨e, h⟩

private theorem pos_on {v : Fin G.numVerts} (h : ∃ e, Incident G e v) :
    ∃ e t, R.draw e t = R.pos v ∧ P.edgePath e t = T.vertexPos v := by
  obtain ⟨e, he⟩ := h
  rw [R.pos_incident he]
  rcases he with rfl | rfl
  · exact ⟨e, 0, R.source e, (P.edgePath e).source⟩
  · exact ⟨e, 1, R.target e, (P.edgePath e).target⟩

private theorem pos_inj : Function.Injective R.pos := by
  intro v w eq
  by_cases hv : ∃ e, Incident G e v
  · by_cases hw : ∃ e, Incident G e w
    · rw [R.pos_incident hv.choose_spec, R.pos_incident hw.choose_spec] at eq
      exact T.vertexPos_inj _ _ (R.ψ.injective eq)
    · obtain ⟨e, t, he, _⟩ := R.pos_on hv
      exact False.elim (R.spare_ne w e t (he.trans (eq.trans (ite_eq_right hw))))
  · by_cases hw : ∃ e, Incident G e w
    · obtain ⟨e, t, he, _⟩ := R.pos_on hw
      exact False.elim (R.spare_ne v e t (he.trans (eq.symm.trans (ite_eq_right hv))))
    · exact R.spare_inj ((ite_eq_right hv).symm.trans (eq.trans (ite_eq_right hw)))

private theorem avoid (e : Fin G.numEdges) (v : Fin G.numVerts) :
    R.pos v ∉ R.draw e '' Ioo (0 : I) 1 := by
  rintro ⟨t, ht, eq⟩
  by_cases hv : ∃ d, Incident G d v
  · obtain ⟨d, u, hu, endpt⟩ := R.pos_on hv
    have old := ((R.draw_eq_iff e d t u).mp (eq.trans hu.symm)).trans endpt
    exact T.edge_no_extra_vertex e v (old ▸ (R.old_interior e t).mpr ht)
  · exact R.spare_ne v e t (eq.trans (ite_eq_right hv))

private theorem draw_source (e : Fin G.numEdges) :
    R.draw e 0 = R.pos (G.endpoints e).1 :=
  (R.source e).trans (R.pos_incident (e := e) (.inl rfl)).symm

private theorem draw_target (e : Fin G.numEdges) :
    R.draw e 1 = R.pos (G.endpoints e).2 :=
  (R.target e).trans (R.pos_incident (e := e) (.inr rfl)).symm

/-- Retain all darts, permutations, crossing indices and orbit decompositions
of the original thrackle. The only new positions are on the redrawn paths
or, for isolated vertices, on the reserved line. -/
def thrackle : TopologicalS2Thrackle R.model G where
  vertexPos := R.pos
  vertexPos_inj _ _ h := R.pos_inj h
  edgeArc := id
  edge_endpoints e := Prod.ext (R.draw_source e) (R.draw_target e)
  edge_no_extra_vertex := R.avoid
  adj_no_interior_intersection e d p ne hc h :=
    T.adj_no_interior_intersection e d (R.ψ.symm p) ne hc (R.at_meeting ne h.1 h.2)
  disjoint_exists_transverse := by
    intro e d hc
    obtain ⟨p, h⟩ := T.disjoint_exists_transverse e d hc
    refine ⟨R.ψ p, ?_⟩
    change S.crossesTransverselyAt _ _ (R.ψ.symm (R.ψ p))
    rwa [R.ψ.symm_apply_apply]
  disjoint_unique_intersection := by
    intro e d p q hc ep dp eq dq
    have ne : e ≠ d := by
      rintro rfl
      rw [G.mustCross_irrefl] at hc
      contradiction
    obtain ⟨hep, hdp⟩ := R.at_meeting ne ep dp
    obtain ⟨heq, hdq⟩ := R.at_meeting ne eq dq
    exact R.ψ.symm.injective (T.disjoint_unique_intersection e d _ _ hc hep hdp heq hdq)
  no_triple_crossing := by
    intro e d f p ed ef df he hd hf
    obtain ⟨ep, dp⟩ := R.at_meeting ed he hd
    exact T.no_triple_crossing e d f _ ed ef df ep dp (R.at_meeting ef he hf).2
  numCrossVerts := T.numCrossVerts
  crossPos x := R.ψ (T.crossPos x)
  crossPos_inj _ _ h := T.crossPos_inj _ _ (R.ψ.injective h)
  crossPos_surj := by
    intro e d p h
    obtain ⟨x, hx⟩ := T.crossPos_surj e d (R.ψ.symm p) h
    exact ⟨x, (congrArg R.ψ hx).trans (R.ψ.apply_symm_apply p)⟩
  crossingOf := T.crossingOf
  crossingPair := T.crossingPair
  crossingOf_some_iff := by
    intro e d x
    change T.crossingOf e d = some x ↔
      S.crossesTransverselyAt _ _ (R.ψ.symm (R.ψ (T.crossPos x)))
    rw [R.ψ.symm_apply_apply]
    exact T.crossingOf_some_iff e d x
  crossingPair_geom := by
    intro x
    refine ⟨(T.crossingPair_geom x).1, ?_⟩
    change S.crossesTransverselyAt _ _ (R.ψ.symm (R.ψ (T.crossPos x)))
    rw [R.ψ.symm_apply_apply]
    exact (T.crossingPair_geom x).2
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

theorem vertexPos {e : Fin G.numEdges} {v : Fin G.numVerts} (h : Incident G e v) :
    R.thrackle.vertexPos v = R.ψ (T.vertexPos v) :=
  R.pos_incident h

def edges : ParameterizedEdges R.thrackle where
  edgePath e := ⟨⟨R.draw e, OnePoint.continuous_coe.comp (R.cf e)⟩,
    R.draw_source e, R.draw_target e⟩
  injective := R.draw_injective
  range_eq _ _ := Iff.rfl

theorem edgePath (e : Fin G.numEdges) (t : I) :
    R.edges.edgePath e t = (R.F e t : Sphere) := rfl

theorem exact : ExactArcs R.thrackle := by
  rintro e p ⟨t, rfl⟩
  by_cases h₀ : t = 0
  · subst t
    exact .inl (R.draw_source e)
  by_cases h₁ : t = 1
  · subst t
    exact .inr (.inl (R.draw_target e))
  exact .inr (.inr ⟨t, ⟨unitInterval.pos_iff_ne_zero.mpr h₀,
    unitInterval.lt_one_iff_ne_one.mpr h₁⟩, rfl⟩)

theorem crossingParameter (e d : Fin G.numEdges) (hc : G.mustCross e d = true) :
    R.edges.crossingParameter e d hc = P.crossingParameter e d hc := by
  apply R.edges.crossing_parameter_unique e d hc _ _ (R.edges.crossingParameter_spec e d hc)
  have h := P.crossingParameter_spec e d hc
  change S.crossesTransverselyAt _ _ (R.ψ.symm (R.draw e (P.crossingParameter e d hc)))
  rwa [← R.fix_cross h, R.ψ.symm_apply_apply]

theorem crossingTime (e d : Fin G.numEdges) :
    R.edges.crossingTime e d = P.crossingTime e d := by
  by_cases hc : G.mustCross e d = true
  · rw [R.edges.crossingTime_eq_parameter e d hc, P.crossingTime_eq_parameter e d hc,
      R.crossingParameter]
  · simp [ParameterizedEdges.crossingTime, hc]

/-- For any common sign assignment the entire extracted crossing pattern
agrees, including the orders and the two vertex permutations. -/
theorem toCrossingPattern (s : Fin G.numEdges → Fin G.numEdges → Bool)
    (h : ∀ e d, G.mustCross e d = true → s e d = !(s d e)) :
    R.edges.toCrossingPattern s h = P.toCrossingPattern s h := by
  unfold ParameterizedEdges.toCrossingPattern
  rw [CrossingPattern.mk.injEq]
  refine ⟨rfl, ?_, rfl, rfl⟩
  funext e x y
  rw [R.crossingTime, R.crossingTime]

end

end Redraw

end Db666.D2Geometry

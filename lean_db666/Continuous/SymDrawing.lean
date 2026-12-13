import SymArc

/-!
# Pole exchange on sphere drawings

Keep the combinatorial data indexed by the same graph labels. Reassign
vertex positions and arcs by the pole involution. Each crossing index
now receives the position of the reversed unordered pair.
-/

open scoped unitInterval

namespace Db666.ThetaSym

open D2Plane D2Geometry SphereReduction Theta2610Encoder

variable (U : Drawing)

/-- Index of the crossing obtained by reversing both edge labels. -/
noncomputable def revX (x : Fin U.numCrossVerts) : Fin U.numCrossVerts :=
  (U.derived_disjoint_one_crossing _ _ (rev_cross (U.derived_crossingPair_valid x).2)).choose

theorem revX_spec (x : Fin U.numCrossVerts) :
    U.crossingOf (revE (U.crossingPair x).1) (revE (U.crossingPair x).2) = some (revX U x) :=
  (U.derived_disjoint_one_crossing _ _ (rev_cross (U.derived_crossingPair_valid x).2)).choose_spec

theorem revX_of_lookup {e f : Edge} {x : Fin U.numCrossVerts}
    (h : U.crossingOf e f = some x) :
    U.crossingOf (revE e) (revE f) = some (revX U x) := by
  have ne : e ≠ f := by
    rintro rfl
    exact Concrete.model.transverse_irrefl _ _ ((U.crossingOf_some_iff _ _ x).mp h)
  have pos := revX_spec U x
  rcases lt_or_gt_of_ne ne with lt | gt
  · rw [U.derived_crossingPair_crossingOf e f x lt h] at pos
    exact pos
  · have rev := (U.derived_crossing_symm f e).trans h
    rw [U.derived_crossingPair_crossingOf f e x gt rev] at pos
    exact (U.derived_crossing_symm _ _).trans pos

@[simp] theorem revX_revX (x : Fin U.numCrossVerts) : revX U (revX U x) = x := by
  have h := revX_of_lookup U (revX_spec U x)
  erw [revE_revE,revE_revE,U.derived_crossingOf_crossingPair] at h
  exact Option.some.inj h.symm

theorem revX_lookup (e f : Edge) (x : Fin U.numCrossVerts) :
    U.crossingOf e f = some x ↔ U.crossingOf (revE e) (revE f) = some (revX U x) :=
  ⟨revX_of_lookup U, fun h => by simpa using revX_of_lookup U h⟩

private theorem swap_lookup (e f : Edge) (x : Fin U.numCrossVerts) :
    U.crossingOf e f = some x ↔ Concrete.Crosses
      (revArc (U.edgeArc (revE e))) (revArc (U.edgeArc (revE f))) (U.crossPos (revX U x)) := by
  rw [revArc_crosses, revX_lookup U e f x]
  exact U.crossingOf_some_iff _ _ _

private theorem swap_ends (e : Edge) :
    Concrete.model.arcEndpoints (revArc (U.edgeArc (revE e))) =
      (U.vertexPos (revV (theta2610SimpleGraph.endpoints e).1),
        U.vertexPos (revV (theta2610SimpleGraph.endpoints e).2)) := by
  have h := U.edge_endpoints (revE e)
  rw [rev_endpoints] at h
  change ((revArc _).path 0,(revArc _).path 1) = _
  rw [revArc_path,revArc_path,unitInterval.symm_zero,unitInterval.symm_one]
  exact congrArg Prod.swap h

/-- Exchange poles and traverse each path from the other end. -/
noncomputable def swapDrawing : Drawing :=
  { U with
    vertexPos := fun v => U.vertexPos (revV v)
    vertexPos_inj := fun _ _ eq => revV_injective (U.vertexPos_inj _ _ eq)
    edgeArc := fun e => revArc (U.edgeArc (revE e))
    edge_endpoints := swap_ends U
    edge_no_extra_vertex := fun _ _ hit =>
      U.edge_no_extra_vertex _ _ ((revArc_interior _ _).mp hit)
    adj_no_interior_intersection := fun e f _ ne adj hit =>
      U.adj_no_interior_intersection _ _ _ (revE_injective.ne ne) ((rev_mustCross e f).trans adj)
        ⟨(revArc_interior _ _).mp hit.1, (revArc_interior _ _).mp hit.2⟩
    disjoint_exists_transverse := by
      intro e f h
      obtain ⟨p,hp⟩ := U.disjoint_exists_transverse _ _ (rev_cross h)
      exact ⟨p,(revArc_crosses _ _ _).mpr hp⟩
    disjoint_unique_intersection := fun _ _ _ _ h ep fp eq fq =>
      U.disjoint_unique_intersection _ _ _ _ (rev_cross h)
        ((revArc_interior _ _).mp ep) ((revArc_interior _ _).mp fp)
        ((revArc_interior _ _).mp eq) ((revArc_interior _ _).mp fq)
    no_triple_crossing := fun _ _ _ _ ef eg fg ep fp gp =>
      U.no_triple_crossing _ _ _ _ (revE_injective.ne ef) (revE_injective.ne eg)
        (revE_injective.ne fg) ((revArc_interior _ _).mp ep)
        ((revArc_interior _ _).mp fp) ((revArc_interior _ _).mp gp)
    crossPos := fun x => U.crossPos (revX U x)
    crossPos_inj := fun _ _ eq =>
      Function.Involutive.injective (revX_revX U) (U.crossPos_inj _ _ eq)
    crossPos_surj := by
      intro e f p h
      obtain ⟨x,hx⟩ := U.crossPos_surj _ _ p ((revArc_crosses _ _ _).mp h)
      exact ⟨revX U x,by rw [revX_revX,hx]⟩
    crossingOf_some_iff := swap_lookup U
    crossingPair_geom := fun x =>
      ⟨(U.crossingPair_geom x).1, (swap_lookup U _ _ x).mp (U.derived_crossingOf_crossingPair x)⟩ }

variable {U}

noncomputable def swapChart (A : R3.Chart U) : R3.Chart (swapDrawing U) where
  ψ := A.ψ
  path e s := A.path (revE e) (unitInterval.symm s)
  realize e s := A.realize (revE e) (unitInterval.symm s)

theorem swap_path (A : R3.Chart U) (e : Edge) (s : I) :
    (swapChart A).path e s = A.path (revE e) (unitInterval.symm s) := rfl

end Db666.ThetaSym

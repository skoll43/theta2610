import R3SiteContacts
import R3SiteAxes
import R3ExteriorAxes

/-!
# Constructing the drawing after a triangle replacement

The new concrete arcs have their own transverse crossings. A crossing
index still denotes the same unordered pair, with position chosen at
the new intersection. The original dart and orbit data can be retained
because their incidence axioms refer only to the graph and the pair
labels. The resulting chart reads the new paths directly.
-/

open Set
open scoped unitInterval

namespace Db666.R3.Site

open D2Geometry D2Plane SphereReduction Theta2610Encoder

variable {U : Drawing} {A : Chart U} {t : Triple} (W : Site t A)
variable {e f : Edge} {p : Sphere}

theorem transverse (h : Cross e f) :
    ∃ p, Concrete.Crosses (W.arc e) (W.arc f) p := by
  obtain ⟨s, hs, u, hu, eq⟩ := W.exists_meeting h
  refine ⟨(W.path e s : Sphere), ⟨s, hs, rfl⟩,
    ⟨u, hu, congrArg OnePoint.some eq.symm⟩, .inl ?_⟩
  rcases label_cases t e with out | ⟨i, rfl⟩
  · exact W.outside_axes (.inl out) h eq
  rcases label_cases t f with out | ⟨j, rfl⟩
  · exact W.outside_axes (.inr out) h eq
  exact W.inside_axes (fun a => Patch.cross_ne h (congrArg (label t) a)) eq

noncomputable def crossingPosition (x : Fin U.numCrossVerts) : Sphere :=
  (W.transverse (U.derived_crossingPair_valid x).2).choose

theorem crossingPosition_spec (x : Fin U.numCrossVerts) :
    Concrete.Crosses (W.arc (U.crossingPair x).1) (W.arc (U.crossingPair x).2)
      (W.crossingPosition x) :=
  (W.transverse (U.derived_crossingPair_valid x).2).choose_spec

private theorem position_of_lookup {x : Fin U.numCrossVerts}
    (h : U.crossingOf e f = some x) :
    Concrete.Crosses (W.arc e) (W.arc f) (W.crossingPosition x) := by
  have ne : e ≠ f := by
    rintro rfl
    exact Concrete.model.transverse_irrefl _ _ ((U.crossingOf_some_iff _ _ x).mp h)
  have pos := W.crossingPosition_spec x
  rcases lt_or_gt_of_ne ne with lt | gt
  · rw [U.derived_crossingPair_crossingOf e f x lt h] at pos
    exact pos
  · have rev := (U.derived_crossing_symm f e).trans h
    rw [U.derived_crossingPair_crossingOf f e x gt rev] at pos
    exact ⟨pos.2.1, pos.1, pos.2.2.symm⟩

/-- No third arc can pass through a marked crossing. This recovers the
crossing label from the new positions without a choice of orientation. -/
theorem crossing_lookup (e f : Edge) (x : Fin U.numCrossVerts) :
    U.crossingOf e f = some x ↔
      Concrete.Crosses (W.arc e) (W.arc f) (W.crossingPosition x) := by
  refine ⟨fun h => W.position_of_lookup h, fun hit => ?_⟩
  have ne : e ≠ f := by
    rintro rfl
    exact Concrete.model.transverse_irrefl _ _ hit
  let a := (U.crossingPair x).1
  let b := (U.crossingPair x).2
  have ab : a ≠ b := Patch.cross_ne (U.derived_crossingPair_valid x).2
  have pos := W.crossingPosition_spec x
  have only {g : Edge} (hg : (W.arc g).Interior (W.crossingPosition x)) : g = a ∨ g = b := by
    by_cases ga : g = a
    · exact .inl ga
    by_cases gb : g = b
    · exact .inr gb
    exact (W.no_triple ab (Ne.symm ga) (Ne.symm gb) pos.1 pos.2.1 hg).elim
  have lookup : U.crossingOf a b = some x := U.derived_crossingOf_crossingPair x
  rcases only hit.1 with rfl | rfl <;> rcases only hit.2.1 with rfl | rfl
  · exact (ne rfl).elim
  · exact lookup
  · exact (U.derived_crossing_symm b a).trans lookup
  · exact (ne rfl).elim

theorem crossingPosition_injective : Function.Injective W.crossingPosition := by
  intro x y eq
  have pos := W.crossingPosition_spec x
  rw [eq] at pos
  exact Option.some.inj ((U.derived_crossingOf_crossingPair x).symm.trans
    ((W.crossing_lookup _ _ y).mpr pos))

theorem crossingPosition_surjective (ht : t.Valid)
    (hit : Concrete.Crosses (W.arc e) (W.arc f) p) :
    ∃ x, W.crossingPosition x = p := by
  have ne : e ≠ f := by
    rintro rfl
    exact Concrete.model.transverse_irrefl _ _ hit
  have h : Cross e f := by
    by_contra bad
    exact W.adjacent ht ne (Bool.eq_false_iff.mpr bad) ⟨hit.1, hit.2.1⟩
  obtain ⟨x, lookup⟩ := U.derived_disjoint_one_crossing e f h
  have pos := W.position_of_lookup lookup
  exact ⟨x, W.unique_point h pos.1 pos.2.1 hit.1 hit.2.1⟩

/-- Transport vertex positions into the old chart. Update the actual
arcs, their meetings, and the embedding of every crossing index. -/
noncomputable def replaced (ht : t.Valid) : Drawing :=
  { U with
    vertexPos := fun v => A.ψ (U.vertexPos v)
    vertexPos_inj := fun v w eq => U.vertexPos_inj v w (A.ψ.injective eq)
    edgeArc := W.arc
    edge_endpoints := W.arc_ends
    edge_no_extra_vertex := W.no_vertex ht
    adj_no_interior_intersection := fun _ _ _ => W.adjacent ht
    disjoint_exists_transverse := fun _ _ => W.transverse
    disjoint_unique_intersection := fun _ _ _ _ => W.unique_point
    no_triple_crossing := fun _ _ _ _ => W.no_triple
    crossPos := W.crossingPosition
    crossPos_inj := fun _ _ eq => W.crossingPosition_injective eq
    crossPos_surj := fun _ _ _ => W.crossingPosition_surjective ht
    crossingOf_some_iff := W.crossing_lookup
    crossingPair_geom := fun x => ⟨(U.crossingPair_geom x).1, W.crossingPosition_spec x⟩ }

noncomputable def chart (ht : t.Valid) : Chart (W.replaced ht) where
  ψ := Homeomorph.refl Sphere
  path := W.path
  realize _ _ := rfl

def replacement (ht : t.Valid) : Patch t A (W.chart ht) where
  J := W.J
  E := W.E
  b := W.b
  tick := W.tick
  direction := W.direction
  before := W.before
  after := W.after
  avoids := W.avoids
  fixed := W.fixed

include W in
theorem patch (ht : t.Valid) : ∃ V : Drawing, ∃ B : Chart V, Nonempty (Patch t A B) :=
  ⟨W.replaced ht, W.chart ht, ⟨W.replacement ht⟩⟩

end Db666.R3.Site

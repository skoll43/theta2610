import D2Adapted

/-!
Normalize the horizontal coordinate using the two oriented parametrizations.
This version of the chart input does not postulate the zero set. It is
determined by the two images and injectivity of the homeomorphism.
-/

open Set Filter Topology
open scoped unitInterval

namespace Db666.D2Geometry

open D2Incidence D2Plane ContinuousCrossingOrder

variable {S : S2JordanSchoenfliesModel} {G : SimpleGraphFin}
variable [TopologicalSpace S.Point] {T : TopologicalS2Thrackle S G}

/-- A sufficient geometric hypothesis, stronger than the abstract
drawing API. Each branch is radial only in a germ at its contact. -/
structure Straight (P : ParameterizedEdges T) (c : Cut G) where
  φ : S.Point ≃ₜ Sphere
  first : ∀ t : I, φ (orientedPath P c.e1 c.v1 c.u c.ends1.symm t) =
    (((t : ℝ) - 1, (0 : ℝ)) : Plane)
  second : ∀ t : I, φ (orientedPath P c.e2 c.u c.v2 c.ends2 t) =
    (((t : ℝ), (0 : ℝ)) : Plane)
  radial : ∀ e, c.Residual e → ∀ t, c.OnPath T (P.edgePath e t) →
    Radial (φ ∘ P.edgePath e) t

variable {P : ParameterizedEdges T} {c : Cut G}

namespace Straight

variable (A : Straight P c)

theorem vertices :
    A.φ (T.vertexPos c.v1) = ((-1, (0 : ℝ)) : Plane) ∧
    A.φ (T.vertexPos c.u) = ((0, (0 : ℝ)) : Plane) ∧
    A.φ (T.vertexPos c.v2) = ((1, (0 : ℝ)) : Plane) := by
  exact ⟨by simpa using A.first 0, by simpa using A.second 0, by simpa using A.second 1⟩

theorem along_first (exactArcs : ExactArcs T) (p : S.Point) :
    OnEdge T c.e1 p ↔ ∃ x ∈ Icc (-1 : ℝ) 0, A.φ p = ((x, (0 : ℝ)) : Plane) := by
  rw [← range_iff P exactArcs, ← (orientedPath_spec P c.e1 c.v1 c.u c.ends1.symm).2]
  constructor
  · rintro ⟨t, rfl⟩
    exact ⟨_, ⟨by linarith [t.2.1], by linarith [t.2.2]⟩, A.first t⟩
  · rintro ⟨x, ⟨hx, hx'⟩, h⟩
    let t : I := ⟨x + 1, by constructor <;> linarith⟩
    refine ⟨t, A.φ.injective ?_⟩
    rw [A.first, h, show (t : ℝ) - 1 = x from add_sub_cancel_right x 1]

theorem along_second (exactArcs : ExactArcs T) (p : S.Point) :
    OnEdge T c.e2 p ↔ ∃ x ∈ Icc (0 : ℝ) 1, A.φ p = ((x, (0 : ℝ)) : Plane) := by
  rw [← range_iff P exactArcs, ← (orientedPath_spec P c.e2 c.u c.v2 c.ends2).2]
  constructor
  · rintro ⟨t, rfl⟩
    exact ⟨t, t.2, A.second t⟩
  · rintro ⟨x, hx, h⟩
    exact ⟨⟨x, hx⟩, A.φ.injective ((A.second ⟨x, hx⟩).trans h.symm)⟩

def chart (exactArcs : ExactArcs T) : Chart P c := by
  refine radialChart A.φ ?_ A.radial
  intro p
  rw [Cut.OnPath, A.along_first exactArcs, A.along_second exactArcs]
  constructor
  · rintro ⟨x, ⟨hl, hr⟩, e⟩
    exact (le_total x 0).imp (fun h => ⟨x, ⟨hl, h⟩, e⟩) (fun h => ⟨x, ⟨h, hr⟩, e⟩)
  · rintro (⟨x, ⟨hl, hr⟩, e⟩ | ⟨x, ⟨hl, hr⟩, e⟩)
    · exact ⟨x, ⟨hl, hr.trans zero_le_one⟩, e⟩
    · exact ⟨x, ⟨le_trans (by norm_num : (-1 : ℝ) ≤ 0) hl, hr⟩, e⟩

theorem first_interior (exactArcs : ExactArcs T) {e : Fin G.numEdges} {p : S.Point}
    (cross : S.crossesTransverselyAt (T.edgeArc e) (T.edgeArc c.e1) p) :
    ∃ x ∈ Ioo (-1 : ℝ) 0, A.φ p = ((x, (0 : ℝ)) : Plane) := by
  have hi := (S.transverse_in_interior _ _ _ cross).2
  obtain ⟨x, ⟨hl, hr⟩, hx⟩ := (A.along_first exactArcs p).mp (.inr (.inr hi))
  refine ⟨x, ⟨hl.lt_of_ne ?_, hr.lt_of_ne ?_⟩, hx⟩
  · intro eq
    subst x
    exact T.edge_no_extra_vertex _ c.v1 (A.φ.injective (hx.trans A.vertices.1.symm) ▸ hi)
  · intro eq
    subst x
    exact T.edge_no_extra_vertex _ c.u (A.φ.injective (hx.trans A.vertices.2.1.symm) ▸ hi)

theorem second_interior (exactArcs : ExactArcs T) {e : Fin G.numEdges} {p : S.Point}
    (cross : S.crossesTransverselyAt (T.edgeArc e) (T.edgeArc c.e2) p) :
    ∃ x ∈ Ioo (0 : ℝ) 1, A.φ p = ((x, (0 : ℝ)) : Plane) := by
  have hi := (S.transverse_in_interior _ _ _ cross).2
  obtain ⟨x, ⟨hl, hr⟩, hx⟩ := (A.along_second exactArcs p).mp (.inr (.inr hi))
  refine ⟨x, ⟨hl.lt_of_ne ?_, hr.lt_of_ne ?_⟩, hx⟩
  · intro eq
    subst x
    exact T.edge_no_extra_vertex _ c.u (A.φ.injective (hx.trans A.vertices.2.1.symm) ▸ hi)
  · intro eq
    subst x
    exact T.edge_no_extra_vertex _ c.v2 (A.φ.injective (hx.trans A.vertices.2.2.symm) ▸ hi)

end Straight
end Db666.D2Geometry

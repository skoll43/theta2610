import D2PlaneSystem
import D2Flatten
import D2GermBlocks
import D2Redraw

/-!
# From continuous sphere drawings to polygonal drawings

The new sphere has the actual topology of the one-point compactification
of the plane. This is a redrawing theorem, with all equalities of edge
parameters retained. It does not require an ambient extension of the
point correspondence between the two graphs.
-/
open Set Filter Topology
open scoped unitInterval

namespace Db666.D2Geometry

open D2Plane

open D2Incidence ContinuousCrossingOrder

variable {S : S2JordanSchoenfliesModel} {G : SimpleGraphFin}
variable [TopologicalSpace S.Point] {T : TopologicalS2Thrackle S G}
variable {P : ParameterizedEdges T}

namespace Redraw

variable (R : Redraw P)

noncomputable def drawing (poly : ∀ e, Nonempty (Polyline (R.F e))) :
    PlanarDrawing R.edges where
  ψ := Homeomorph.refl Sphere
  path := R.F
  realize := R.edgePath
  poly e := (poly e).some

end Redraw

namespace PlaneFamily

variable (A : PlaneFamily P) (h : ExactArcs T)

noncomputable def redraw {F : Fin G.numEdges → I → Plane} {ε : ℝ}
    (app : (A.system h).Approx F ε) : Redraw P where
  F := F
  cf := app.cont
  same e d t u := (app.same e d t u).trans A.path_eq
  exactArcs := h
  ψ := A.ψ
  fix := by
    intro e t atNode
    have mem : t ∈ A.mesh e := by
      rcases atNode with first | last | ⟨d,ne,u,eq⟩
      · exact A.mem_mesh.mpr (.inl first)
      · exact A.mem_mesh.mpr (.inr (.inl last))
      exact A.meet_mem h ne (A.path_eq.mpr eq)
    rw [app.fix e t mem]
    exact A.realize e t

/-- All marked parameters, incidences, access orders and turns are
retained in the same coordinates. -/
structure Represents (A : PlaneFamily P) (h : ExactArcs T) (R : Redraw P) (ε : ℝ) : Prop where
  chart : R.ψ = A.ψ
  approx : (A.system h).Approx R.F ε
  turns : (A.system h).SameTurns R.F

/-- No geometric meaning for the abstract transverse predicate is
required to preserve the embedded subdivided graph. -/
theorem polygonal {ε : ℝ} (pos : 0 < ε) :
    ∃ R : Redraw P, A.Represents h R ε ∧
      ∃ D : PlanarDrawing R.edges, D.path = R.F ∧ D.ψ = Homeomorph.refl Sphere := by
  obtain ⟨F,app,poly,turns⟩ := (A.system h).polygonal_turns pos
  let R := A.redraw h app
  exact ⟨R,⟨rfl,app,turns⟩,R.drawing poly,rfl,rfl⟩

/-- Alternation is tested on the original curves. The output includes
a genuine transverse affine block through every crossing. -/
theorem regularize (alt : A.Alternating h) {ε : ℝ} (pos : 0 < ε) :
    ∃ R : Redraw P, A.Represents h R ε ∧
      ∃ D : PlanarDrawing R.edges, D.path = R.F ∧ D.ψ = Homeomorph.refl Sphere ∧
        Nonempty (CrossBlocks D) := by
  obtain ⟨F,app,poly,turns,straight⟩ := (A.system h).regularize
    (X := A.crossings) (fun _ => A.crossing_node h) alt pos
  let R := A.redraw h app
  let D := R.drawing poly
  have flat : FlatCrossings R.edges D.path := by
    intro e d hc
    rw [R.crossingParameter]
    exact straight e _ ⟨e,d,hc,rfl⟩
  obtain ⟨D',paths,chart,blocks⟩ := cross_blocks_of_flat D flat R.exact
  exact ⟨R,⟨rfl,app,turns⟩,D',paths,chart,blocks⟩

end PlaneFamily

/-- The chart avoiding every arc is obtained from the sphere hypothesis.
One chart works simultaneously for every tolerance. -/
theorem sphere_polygonal (P : ParameterizedEdges T) (ψ : S.Point ≃ₜ Sphere)
    (h : ExactArcs T) :
    ∃ A : PlaneFamily P, ∀ ε : ℝ, 0 < ε → ∃ R : Redraw P, A.Represents h R ε ∧
      ∃ D : PlanarDrawing R.edges, D.path = R.F ∧ D.ψ = Homeomorph.refl Sphere := by
  obtain ⟨A⟩ := plane_family P ψ
  exact ⟨A,fun _ pos => A.polygonal h pos⟩

end Db666.D2Geometry

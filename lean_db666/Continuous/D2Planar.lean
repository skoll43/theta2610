import D2FiniteImage
import D2PolyGerm

/-!
# One polygonal realization for all cuts

A straightening certificate consists of a finite word of plane moves,
half-plane tests on segment endpoints, and the desired image at the
nodes of the two cut arms. The coordinates of the residual edges along
their segments are derived, as are their germs at all contacts.
-/

open Set Filter Topology
open scoped unitInterval

namespace Db666.D2Geometry

open D2Incidence D2Plane ContinuousCrossingOrder

variable {S : S2JordanSchoenfliesModel} {G : SimpleGraphFin}
variable [TopologicalSpace S.Point] {T : TopologicalS2Thrackle S G}
variable {P : ParameterizedEdges T} {c : Cut G}

/-- A single choice of plane coordinates. Infinity misses every edge. -/
structure PlanarDrawing (P : ParameterizedEdges T) where
  ψ : S.Point ≃ₜ Sphere
  path : Fin G.numEdges → I → Plane
  realize : ∀ e t, ψ (P.edgePath e t) = (path e t : Sphere)
  poly : ∀ e, Polyline (path e)

noncomputable def axis (forward : Bool) (offset : ℝ) (t : I) : Plane :=
  ((if forward then (t : ℝ) else 1 - (t : ℝ)) + offset, 0)

theorem axis_linear (b : Bool) (s : ℝ) : LinearOn (axis b s) 0 1 := by
  cases b
  · refine ⟨(1+s,0),(-1,0),fun t _ => ?_⟩
    simp [axis]
    ring
  · refine ⟨(s,0),(1,0),fun t _ => ?_⟩
    simp [axis, add_comm]

def PlanarDrawing.AtNodes (D : PlanarDrawing P) (W : Word) (e : Fin G.numEdges)
    (b : Bool) (s : ℝ) : Prop :=
  ∀ u ∈ (D.poly e).blocks, W.eval (D.path e u.1) = axis b s u.1 ∧
    W.eval (D.path e u.2) = axis b s u.2

structure Straightening (D : PlanarDrawing P) (c : Cut G) where
  word : Word
  safe : ∀ e, (D.poly e).Safe word
  left : D.AtNodes word c.e1 (D2Orientation.forward (G.endpoints c.e1) (c.v1,c.u)) (-1)
  right : D.AtNodes word c.e2 (D2Orientation.forward (G.endpoints c.e2) (c.u,c.v2)) 0

variable {D : PlanarDrawing P}

namespace Straightening

variable (B : Straightening D c)

noncomputable def point (e : Fin G.numEdges) (t : I) : Plane := B.word.eval (D.path e t)

noncomputable def plane : S.Point ≃ₜ Sphere := D.ψ.trans B.word.homeo

theorem plane_apply (e : Fin G.numEdges) (t : I) :
    B.plane (P.edgePath e t) = (B.point e t : Sphere) := by
  rw [plane, Homeomorph.trans_apply, D.realize, Word.homeo_coe, point]

theorem at_nodes {e b s} (test : D.AtNodes B.word e b s) (t : I) :
    B.point e t = axis b s t :=
  congrFun ((D.poly e).image_nodes B.word (B.safe e) (axis_linear b s) test) t

theorem oriented {e v w s} (ends : Ends G e v w)
    (test : D.AtNodes B.word e (D2Orientation.forward (G.endpoints e) (v,w)) s) (t : I) :
    B.plane (orientedPath P e v w ends t) = (((t : ℝ) + s, (0 : ℝ)) : Plane) := by
  unfold orientedPath
  split
  · rename_i h
    change B.plane (P.edgePath e t) = _
    rw [B.plane_apply, B.at_nodes test]
    simp [axis, D2Orientation.forward, h]
  · rename_i h
    change B.plane (P.edgePath e (unitInterval.symm t)) = _
    rw [B.plane_apply, B.at_nodes test]
    simp [axis, D2Orientation.forward, h]

/-- The graph has zero ordinate after the finite word. -/
noncomputable def graph : GraphPath P c where
  ψ := B.plane
  h := fun _ => 0
  continuous := continuous_const
  first t := by simpa only [sub_eq_add_neg] using B.oriented c.ends1.symm B.left t
  second t := by simpa only [add_zero] using B.oriented c.ends2 B.right t
  germs e _ t x _ eq := by
    have hx : B.point e t = (x,0) := OnePoint.coe_injective ((B.plane_apply e t).symm.trans eq)
    refine ⟨⟨0,0, by simp⟩, ?_⟩
    exact ((D.poly e).image B.word (B.safe e)).branches (B.plane_apply e) hx

noncomputable def chart (exactArcs : ExactArcs T) : Straight P c :=
  B.graph.straight exactArcs

theorem chart_apply (exactArcs : ExactArcs T) (e : Fin G.numEdges) (t : I) :
    (B.chart exactArcs).φ (P.edgePath e t) = (B.point e t : Sphere) := by
  change shear (fun _ => 0) continuous_const (B.plane (P.edgePath e t)) = _
  rw [B.plane_apply]
  obtain ⟨x,y⟩ := B.point e t
  rw [shear_apply, sub_zero]

end Straightening
end Db666.D2Geometry

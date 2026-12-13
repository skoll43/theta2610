import ContinuousCrossingOrder
import Db666Verify.D2Incidence
import Mathlib.Tactic.Linarith

/-!
D2-01, §1. Traverse the two path edges in the order v₁ → u → v₂,
reversing their stored parametrizations where necessary. Their only common
point is the hub. This makes their concatenation an embedded arc in a
Hausdorff ambient space.
-/

open scoped unitInterval

namespace Db666.D2Geometry

open D2Incidence ContinuousCrossingOrder

/-- The abstract predicate `arcMem` has no points beyond the two endpoints
and the given interior. The converse is already proved by `onEdge_mem`. -/
def ExactArcs {S : S2JordanSchoenfliesModel} {G : SimpleGraphFin}
    (T : TopologicalS2Thrackle S G) : Prop :=
  ∀ e p, S.arcMem (T.edgeArc e) p → OnEdge T e p

variable {S : S2JordanSchoenfliesModel} {G : SimpleGraphFin}
variable [TopologicalSpace S.Point] {T : TopologicalS2Thrackle S G}

theorem range_iff (P : ParameterizedEdges T) (h : ExactArcs T)
    (e : Fin G.numEdges) (p : S.Point) :
    p ∈ Set.range (P.edgePath e) ↔ OnEdge T e p :=
  (P.range_eq e p).trans ⟨h e p, onEdge_mem⟩

/-- Use the original parametrization or its reversal, according to the
orientation of the edge in the path. -/
noncomputable def orientedPath (P : ParameterizedEdges T) (e : Fin G.numEdges)
    (x y : Fin G.numVerts) (ends : Ends G e x y) : Path (T.vertexPos x) (T.vertexPos y) :=
  if forward : G.endpoints e = (x, y) then
    (P.edgePath e).cast (by rw [forward]) (by rw [forward])
  else
    let reverse := ends.resolve_left forward
    (P.edgePath e).symm.cast (by rw [reverse]) (by rw [reverse])

theorem orientedPath_spec (P : ParameterizedEdges T) (e : Fin G.numEdges)
    (x y : Fin G.numVerts) (ends : Ends G e x y) :
    Function.Injective (orientedPath P e x y ends) ∧
      Set.range (orientedPath P e x y ends) = Set.range (P.edgePath e) := by
  unfold orientedPath
  split
  · exact ⟨P.injective e, rfl⟩
  · exact ⟨(P.injective e).comp unitInterval.symm_involutive.injective,
      (P.edgePath e).symm_range⟩

noncomputable def cutPath (P : ParameterizedEdges T) (c : Cut G) :
    Path (T.vertexPos c.v1) (T.vertexPos c.v2) :=
  (orientedPath P c.e1 c.v1 c.u c.ends1.symm).trans
    (orientedPath P c.e2 c.u c.v2 c.ends2)

theorem cutPath_range (P : ParameterizedEdges T) (h : ExactArcs T) (c : Cut G) :
    Set.range (cutPath P c) = {p | c.OnPath T p} := by
  rw [cutPath, Path.trans_range, (orientedPath_spec P c.e1 c.v1 c.u c.ends1.symm).2,
    (orientedPath_spec P c.e2 c.u c.v2 c.ends2).2]
  ext p
  rw [Set.mem_union, range_iff P h, range_iff P h]
  rfl

/-- The midpoint belongs to the first branch of `Path.trans`. A point on
the second branch that also occurs on the first would have second-path
parameter zero, excluded by the strict half-interval bound. -/
private theorem trans_injective {X : Type} [TopologicalSpace X] {x y z : X}
    (f : Path x y) (g : Path y z) (hf : Function.Injective f) (hg : Function.Injective g)
    (meet : ∀ p, p ∈ Set.range f → p ∈ Set.range g → p = y) :
    Function.Injective (f.trans g) := by
  have at_source {u v : I} (he : f u = g v) : (v : ℝ) = 0 := by
    have heq := meet (g v) ⟨u, he⟩ ⟨v, rfl⟩
    have hv := hg (heq.trans g.source.symm)
    simp [hv]
  intro s t he
  rw [Path.trans_apply, Path.trans_apply] at he
  apply Subtype.ext
  split_ifs at he
  · have eq := congrArg Subtype.val (hf he)
    dsimp at eq
    linarith
  · have eq := at_source he
    dsimp at eq
    linarith
  · have eq := at_source he.symm
    dsimp at eq
    linarith
  · have eq := congrArg Subtype.val (hg he)
    dsimp at eq
    linarith

theorem cutPath_injective (P : ParameterizedEdges T) (h : ExactArcs T) (c : Cut G) :
    Function.Injective (cutPath P c) := by
  obtain ⟨first, range₁⟩ := orientedPath_spec P c.e1 c.v1 c.u c.ends1.symm
  obtain ⟨second, range₂⟩ := orientedPath_spec P c.e2 c.u c.v2 c.ends2
  apply trans_injective _ _ first second
  intro p h₁ h₂
  rw [range₁, range_iff P h] at h₁
  rw [range₂, range_iff P h] at h₂
  exact (c.path_intersection T p).mp ⟨h₁, h₂⟩

theorem cutPath_embedding [T2Space S.Point] (P : ParameterizedEdges T)
    (h : ExactArcs T) (c : Cut G) : Topology.IsEmbedding (cutPath P c) :=
  ((cutPath P c).continuous.isClosedEmbedding (cutPath_injective P h c)).isEmbedding

end Db666.D2Geometry

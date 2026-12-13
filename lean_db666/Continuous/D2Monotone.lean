import D2Retiming
import D2TerminalChord

/-!
# From monotone projections to axis words

The source abscissa need only increase along the path. The target
coordinate records the required time, allowing different speeds on
consecutive segments. This construction only inspects the two arms.
Subdivision of the remaining edges is a separate step.
-/

open Set Filter Topology
open scoped unitInterval

namespace Db666.D2Geometry

open D2Incidence D2Plane ContinuousCrossingOrder

variable {S : S2JordanSchoenfliesModel} {G : SimpleGraphFin}
variable [TopologicalSpace S.Point] {T : TopologicalS2Thrackle S G}
variable {P : ParameterizedEdges T} {c : Cut G}

variable {D : PlanarDrawing P}

/-- The two arm equations, with no requirement yet on the other edges. -/
structure AxisWord (D : PlanarDrawing P) (c : Cut G) where
  word : Word
  first : word.eval ∘ D.path c.e1 =
    axis (D2Orientation.forward (G.endpoints c.e1) (c.v1,c.u)) (-1)
  second : word.eval ∘ D.path c.e2 =
    axis (D2Orientation.forward (G.endpoints c.e2) (c.u,c.v2)) 0

namespace MonotonePath

/-- The optional initial word can be empty or a single positive linear
projection. More general words allow cuts with a change of direction. -/
def Covers (D : PlanarDrawing P) (pre : Word) (nodes : List (Plane × ℝ))
    (e : Fin G.numEdges) (b : Bool) (s : ℝ) : Prop :=
  (D.poly e).Safe pre ∧ ∀ u ∈ (D.poly e).blocks,
    let p := (pre.eval (D.path e u.1), (axis b s u.1).1)
    let q := (pre.eval (D.path e u.2), (axis b s u.2).1)
    [p,q] <:+: nodes ∨ [q,p] <:+: nodes

variable {pre : Word} {nodes : List (Plane × ℝ)}
variable {e : Fin G.numEdges} {b : Bool} {s : ℝ}

theorem Covers.image (a : Covers D pre nodes e b s)
    (hx : nodes.Pairwise (fun p q => p.1.1 < q.1.1))
    (ht : nodes.Pairwise (fun p q => p.2 < q.2)) :
    Word.eval (pre ++ Retiming.word nodes) ∘ D.path e = axis b s := by
  apply (D.poly e).image_nodes _ _ (axis_linear b s)
  · intro u hu
    rw [Word.eval_append, Word.eval_append]
    have h := a.2 u hu
    constructor
    · apply Retiming.word_node hx ht
      rcases h with l | r
      · exact l.subset (by simp [axis])
      · exact r.subset (by simp [axis])
    · apply Retiming.word_node hx ht
      rcases h with l | r
      · exact l.subset (by simp [axis])
      · exact r.subset (by simp [axis])
  · intro u hu
    rw [Word.safe_append_iff]
    refine ⟨a.1 u hu, ?_⟩
    rcases a.2 u hu with l | r
    · have safe := List.isChain_pair.mp ((Retiming.safe_chain hx ht).infix l)
      exact safe
    · exact (List.isChain_pair.mp ((Retiming.safe_chain hx ht).infix r)).symm

end MonotonePath

structure MonotonePath (D : PlanarDrawing P) (c : Cut G) where
  pre : Word
  nodes : List (Plane × ℝ)
  source : nodes.Pairwise (fun p q => p.1.1 < q.1.1)
  target : nodes.Pairwise (fun p q => p.2 < q.2)
  left : MonotonePath.Covers D pre nodes c.e1
    (D2Orientation.forward (G.endpoints c.e1) (c.v1,c.u)) (-1)
  right : MonotonePath.Covers D pre nodes c.e2
    (D2Orientation.forward (G.endpoints c.e2) (c.u,c.v2)) 0

noncomputable def MonotonePath.axisWord (A : MonotonePath D c) : AxisWord D c where
  word := A.pre ++ Retiming.word A.nodes
  first := A.left.image A.source A.target
  second := A.right.image A.source A.target

end Db666.D2Geometry

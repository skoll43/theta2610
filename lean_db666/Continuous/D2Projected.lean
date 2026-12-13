import D2Planar
import D2HingeGraph

/-!
# From a projected polygonal path to a straightening certificate

A prefix of plane moves may first put the two arms in graph position.
An increasing list of graph vertices determines all remaining moves by
secant slopes. The tests concern abscissas, membership in that graph
and the absence of a hinge strictly inside any projected block.
-/

open Set
open scoped unitInterval

namespace Db666.D2Geometry

open D2Incidence D2Plane ContinuousCrossingOrder

namespace Word

theorem eval_append (A B : Word) (p : Plane) :
    Word.eval (A ++ B) p = B.eval (A.eval p) := by
  induction A generalizing p with
  | nil => rfl
  | cons M A ih => exact ih (M.eval p)

theorem safe_append_iff (A B : Word) (p q : Plane) :
    Word.Safe (A ++ B) p q ↔ A.Safe p q ∧ B.Safe (A.eval p) (A.eval q) := by
  induction A generalizing p q with
  | nil => simp [Safe, eval]
  | cons M A ih =>
    rw [List.cons_append, Safe, ih, Safe, eval, eval, and_assoc]

theorem regular_append_iff (A B : Word) (p : Plane) :
    Word.Regular (A ++ B) p ↔ A.Regular p ∧ B.Regular (A.eval p) := by
  induction A generalizing p with
  | nil => simp [Regular, eval]
  | cons M A ih =>
    rw [List.cons_append, Regular, ih, Regular, eval, and_assoc]

end Word

variable {S : S2JordanSchoenfliesModel} {G : SimpleGraphFin}
variable [TopologicalSpace S.Point] {T : TopologicalS2Thrackle S G}
variable {P : ParameterizedEdges T} {c : Cut G} {D : PlanarDrawing P}

namespace Projected

/-- The first alternative directly certifies a vertex. The second permits
extra subdivision points on the interpolated graph. -/
def AtTarget (nodes : List Plane) (p : Plane) (x : ℝ) : Prop :=
  p.1 = x ∧ (p ∈ nodes ∨ (HingeGraph.interpolate nodes).height p.1 = p.2)

variable {nodes : List Plane} {p q : Plane} {x : ℝ}

theorem AtTarget.of_node (hx : p.1 = x) (hp : p ∈ nodes) : AtTarget nodes p x :=
  ⟨hx, .inl hp⟩

theorem AtTarget.of_graph (hx : p.1 = x)
    (hp : (HingeGraph.interpolate nodes).height p.1 = p.2) : AtTarget nodes p x :=
  ⟨hx, .inr hp⟩

/-- Subdividing a segment does not require adding another hinge. -/
theorem AtTarget.of_segment (inc : nodes.Pairwise (fun a b => a.1 < b.1))
    {before after : List Plane} (adj : nodes = before ++ p :: q :: after)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (hx : (blend p q t).1 = x) :
    AtTarget nodes (blend p q t) x := by
  have flat := List.isChain_iff_forall_rel_of_append_cons_cons.mp
    (HingeGraph.interpolate_segments inc) adj t ht
  rw [HingeGraph.eval_word] at flat
  exact of_graph hx (sub_eq_zero.mp (congrArg Prod.snd flat)).symm

theorem AtTarget.flatten (h : AtTarget nodes p x)
    (inc : nodes.Pairwise (fun a b => a.1 < b.1)) :
    (HingeGraph.interpolate nodes).word.eval p = (x, 0) := by
  have height := h.2.elim (fun hp => HingeGraph.interpolate_nodes inc hp) id
  rw [HingeGraph.eval_word, height, sub_self, h.1]

/-- Test the two endpoints of every original block of the arm, after
applying just the prefix of the final word. -/
def Arm (D : PlanarDrawing P) (pre : Word) (nodes : List Plane)
    (e : Fin G.numEdges) (b : Bool) (s : ℝ) : Prop :=
  ∀ u ∈ (D.poly e).blocks,
    AtTarget nodes (pre.eval (D.path e u.1)) (axis b s u.1).1 ∧
    AtTarget nodes (pre.eval (D.path e u.2)) (axis b s u.2).1

variable {pre : Word} {e : Fin G.numEdges} {b : Bool} {s : ℝ}

theorem Arm.of_nodes (test : ∀ u ∈ (D.poly e).blocks,
    ((pre.eval (D.path e u.1)).1 = (axis b s u.1).1 ∧ pre.eval (D.path e u.1) ∈ nodes) ∧
    ((pre.eval (D.path e u.2)).1 = (axis b s u.2).1 ∧ pre.eval (D.path e u.2) ∈ nodes)) :
    Arm D pre nodes e b s := by
  intro u hu
  obtain ⟨⟨hx, hp⟩, ⟨hy, hq⟩⟩ := test u hu
  exact ⟨AtTarget.of_node hx hp, AtTarget.of_node hy hq⟩

theorem Arm.at_nodes (test : Arm D pre nodes e b s)
    (inc : nodes.Pairwise (fun a b => a.1 < b.1)) :
    D.AtNodes (pre ++ (HingeGraph.interpolate nodes).word) e b s := by
  intro u hu
  obtain ⟨left, right⟩ := test u hu
  rw [Word.eval_append, Word.eval_append]
  exact ⟨left.flatten inc, right.flatten inc⟩

def NoKnot (nodes : List Plane) (p q : Plane) : Prop :=
  ∀ j ∈ (HingeGraph.interpolate nodes).jumps, j.1 ∉ Ioo (min p.1 q.1) (max p.1 q.1)

/-- A sufficient test which does not involve secant slopes. -/
theorem NoKnot.of_nodes (h : ∀ a ∈ nodes, a.1 ∉ Ioo (min p.1 q.1) (max p.1 q.1)) :
    NoKnot nodes p q := by
  intro j hj
  obtain ⟨a, ha, eq⟩ := HingeGraph.interpolate_knots hj
  rw [← eq]
  exact h a ha

end Projected

/-- The initial word can be empty if the two arms already form a graph
with the prescribed horizontal parametrizations. -/
structure Projected (D : PlanarDrawing P) (c : Cut G) where
  pre : Word
  nodes : List Plane
  increasing : nodes.Pairwise (fun p q => p.1 < q.1)
  safe : ∀ e, (D.poly e).Safe pre
  noKnot : ∀ e, ∀ u ∈ (D.poly e).blocks,
    Projected.NoKnot nodes (pre.eval (D.path e u.1)) (pre.eval (D.path e u.2))
  left : Projected.Arm D pre nodes c.e1 (D2Orientation.forward (G.endpoints c.e1) (c.v1,c.u)) (-1)
  right : Projected.Arm D pre nodes c.e2 (D2Orientation.forward (G.endpoints c.e2) (c.u,c.v2)) 0

namespace Projected

variable (A : Projected D c)

noncomputable def word : Word := A.pre ++ (HingeGraph.interpolate A.nodes).word

theorem word_safe (e : Fin G.numEdges) : (D.poly e).Safe A.word := by
  intro u hu
  rw [word, Word.safe_append_iff, HingeGraph.safe_iff]
  exact ⟨A.safe e u hu, A.noKnot e u hu⟩

theorem regular_iff (p : Plane) : A.word.Regular p ↔
    A.pre.Regular p ∧ ∀ j ∈ (HingeGraph.interpolate A.nodes).jumps, (A.pre.eval p).1 ≠ j.1 := by
  rw [word, Word.regular_append_iff, HingeGraph.regular_iff]

noncomputable def straightening : Straightening D c where
  word := A.word
  safe := A.word_safe
  left := A.left.at_nodes A.increasing
  right := A.right.at_nodes A.increasing

theorem straightening_word :
    A.straightening.word = A.pre ++ (HingeGraph.interpolate A.nodes).word := rfl

end Projected
end Db666.D2Geometry

import D2Projected

/-!
# Straightening with prescribed horizontal coordinates

Each input node pairs a point (x,y) with its desired coordinate t.
The first interpolated shear subtracts y − t at x. A clockwise
quarter-turn then sends the node to (t,−x). The second shear removes
the ordinate there. Increasing source and target coordinates ensure
that the whole word acts affinely on every consecutive segment.
-/

open Set

namespace Db666.D2Geometry.Retiming

open D2Plane

noncomputable section

def liftNodes (nodes : List (Plane × ℝ)) : List Plane :=
  nodes.map fun a => (a.1.1, a.1.2 - a.2)

def dropNodes (nodes : List (Plane × ℝ)) : List Plane :=
  nodes.map fun a => (a.2, -a.1.1)

def quarter : Move :=
  .affine ⟨(0, 1), (-1, 0), by simp [det]⟩ (0, 0)

theorem quarter_eval (p : Plane) : quarter.eval p = (p.2, -p.1) := by
  simp [quarter, Move.eval, PositiveFrame.map]

def pre (nodes : List (Plane × ℝ)) : Word :=
  (HingeGraph.interpolate (liftNodes nodes)).word ++ [quarter]

def word (nodes : List (Plane × ℝ)) : Word :=
  pre nodes ++ (HingeGraph.interpolate (dropNodes nodes)).word

variable {nodes : List (Plane × ℝ)}

theorem lift_increasing (hx : nodes.Pairwise (fun p q => p.1.1 < q.1.1)) :
    (liftNodes nodes).Pairwise (fun p q => p.1 < q.1) :=
  List.pairwise_map.mpr hx

theorem drop_increasing (ht : nodes.Pairwise (fun p q => p.2 < q.2)) :
    (dropNodes nodes).Pairwise (fun p q => p.1 < q.1) :=
  List.pairwise_map.mpr ht

theorem pre_node (hx : nodes.Pairwise (fun p q => p.1.1 < q.1.1))
    {p : Plane} {t : ℝ} (h : (p,t) ∈ nodes) : (pre nodes).eval p = (t, -p.1) := by
  have mem : (p.1, p.2 - t) ∈ liftNodes nodes := List.mem_map.mpr ⟨(p,t), h, rfl⟩
  have height : (HingeGraph.interpolate (liftNodes nodes)).height p.1 = p.2 - t :=
    HingeGraph.interpolate_nodes (lift_increasing hx) mem
  rw [pre, Word.eval_append, HingeGraph.eval_word, height, sub_sub_cancel,
    Word.eval, Word.eval, quarter_eval]

theorem pre_mem (hx : nodes.Pairwise (fun p q => p.1.1 < q.1.1))
    {p : Plane} {t : ℝ} (h : (p,t) ∈ nodes) : (pre nodes).eval p ∈ dropNodes nodes := by
  rw [pre_node hx h]
  exact List.mem_map.mpr ⟨(p,t), h, rfl⟩

theorem pre_atTarget (hx : nodes.Pairwise (fun p q => p.1.1 < q.1.1))
    {p : Plane} {t : ℝ} (h : (p,t) ∈ nodes) :
    Projected.AtTarget (dropNodes nodes) ((pre nodes).eval p) t :=
  Projected.AtTarget.of_node (congrArg Prod.fst (pre_node hx h)) (pre_mem hx h)

theorem word_node (hx : nodes.Pairwise (fun p q => p.1.1 < q.1.1))
    (ht : nodes.Pairwise (fun p q => p.2 < q.2)) {p : Plane} {t : ℝ} (h : (p,t) ∈ nodes) :
    (word nodes).eval p = (t, 0) := by
  rw [word, Word.eval_append]
  exact (pre_atTarget hx h).flatten (drop_increasing ht)

theorem pre_safe_iff (nodes : List (Plane × ℝ)) (p q : Plane) :
    (pre nodes).Safe p q ↔ Projected.NoKnot (liftNodes nodes) p q := by
  rw [pre, Word.safe_append_iff, HingeGraph.safe_iff]
  exact and_iff_left ⟨trivial, trivial⟩

/-- The two strict-interior knot tests also apply to arbitrary
segments of the drawing, including the edges outside the path. -/
theorem safe_iff (nodes : List (Plane × ℝ)) (p q : Plane) :
    (word nodes).Safe p q ↔ Projected.NoKnot (liftNodes nodes) p q ∧
      Projected.NoKnot (dropNodes nodes) ((pre nodes).eval p) ((pre nodes).eval q) := by
  rw [word, Word.safe_append_iff, pre_safe_iff, HingeGraph.safe_iff]
  exact Iff.rfl

theorem pre_safe_chain (hx : nodes.Pairwise (fun p q => p.1.1 < q.1.1)) :
    nodes.IsChain (fun p q => (pre nodes).Safe p.1 q.1) := by
  have chain := HingeGraph.interpolate_safe (lift_increasing hx)
  rw [liftNodes, List.isChain_map] at chain
  refine chain.imp ?_
  intro p q safe
  rw [pre_safe_iff]
  rw [HingeGraph.safe_iff] at safe
  exact safe

theorem safe_chain (hx : nodes.Pairwise (fun p q => p.1.1 < q.1.1))
    (ht : nodes.Pairwise (fun p q => p.2 < q.2)) :
    nodes.IsChain (fun p q => (word nodes).Safe p.1 q.1) := by
  have second := HingeGraph.interpolate_safe (drop_increasing ht)
  rw [dropNodes, List.isChain_map, List.isChain_iff_getElem] at second
  rw [List.isChain_iff_getElem]
  intro i hi
  have hi' : i < nodes.length := Nat.lt_of_succ_lt hi
  have a : (nodes[i].1, nodes[i].2) ∈ nodes := List.getElem_mem hi'
  have b : (nodes[i+1].1, nodes[i+1].2) ∈ nodes := List.getElem_mem hi
  rw [word, Word.safe_append_iff, pre_node hx a, pre_node hx b]
  exact ⟨List.isChain_iff_getElem.mp (pre_safe_chain hx) i hi, second i hi⟩

/-- Consecutive nodes can occur in either order on a stored edge. -/
theorem safe_adjacent (hx : nodes.Pairwise (fun p q => p.1.1 < q.1.1))
    (ht : nodes.Pairwise (fun p q => p.2 < q.2)) {p q : Plane} {s t : ℝ}
    {before after : List (Plane × ℝ)}
    (adj : nodes = before ++ (p,s) :: (q,t) :: after ∨
           nodes = before ++ (q,t) :: (p,s) :: after) :
    (word nodes).Safe p q := by
  have chain := List.isChain_iff_forall_rel_of_append_cons_cons.mp (safe_chain hx ht)
  rcases adj with h | h
  · exact chain h
  · have rev : (word nodes).Safe q p := chain h
    rw [safe_iff, Projected.NoKnot, Projected.NoKnot, min_comm q.1, max_comm q.1,
      min_comm ((pre nodes).eval q).1, max_comm ((pre nodes).eval q).1] at rev
    exact (safe_iff ..).mpr rev

theorem segments (hx : nodes.Pairwise (fun p q => p.1.1 < q.1.1))
    (ht : nodes.Pairwise (fun p q => p.2 < q.2)) :
    nodes.IsChain (fun p q => ∀ u ∈ Icc (0 : ℝ) 1,
      (word nodes).eval (blend p.1 q.1 u) = ((1 - u) * p.2 + u * q.2, 0)) := by
  rw [List.isChain_iff_getElem]
  intro i hi u hu
  have hi' : i < nodes.length := Nat.lt_of_succ_lt hi
  have a : (nodes[i].1, nodes[i].2) ∈ nodes := List.getElem_mem hi'
  have b : (nodes[i+1].1, nodes[i+1].2) ∈ nodes := List.getElem_mem hi
  have safe := List.isChain_iff_getElem.mp (safe_chain hx ht) i hi
  rw [Word.blend_eval _ safe hu, word_node hx ht a, word_node hx ht b]
  simp [blend]

end
end Db666.D2Geometry.Retiming

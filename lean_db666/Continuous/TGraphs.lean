import TShape

/-!
# Enumerating the triangle parity graphs of Θ(2,6,10)

Shapes, nodes and equations use the order of the archived triangle data.
A shared crossing gets a single node even though both incident edges
contribute a row. A tail at the apex uses a separate free reference.
-/

namespace Db666.ThetaT

open Theta2610Encoder R3 D2Incidence

private def through (u : Fin 17) : List Edge :=
  (List.finRange 18).filter fun e =>
    decide (u = (theta2610Endpoints e).1 ∨ u = (theta2610Endpoints e).2)

/-- First choose the apex, then the two incident spokes in increasing
order, then a base independent of both spokes. -/
def shapes : List Shape :=
  (List.finRange 17).flatMap fun u =>
    let atU := through u
    atU.flatMap fun a =>
      (atU.filter (a < ·)).flatMap fun b =>
        ((List.finRange 18).filter fun r =>
          theta2610SimpleGraph.mustCross a r && theta2610SimpleGraph.mustCross b r).map
            fun r => ⟨u,a,b,r⟩

inductive Node where
  | vertex (v : Fin 17)
  | crossing (e f : Edge)
  | free (e : Edge)
  deriving DecidableEq, Repr

private def Shape.residual (t : Shape) : List Edge :=
  (List.finRange 18).filter fun e => decide (e ≠ t.a ∧ e ≠ t.b ∧ e ≠ t.r)

/-- The three consecutive ranges are the surviving vertices, unordered
crossing pairs, and the free tails in edge order. -/
def Shape.nodes (t : Shape) : List Node :=
  let es := t.residual
  let vertices := ((List.finRange 17).filter (· != t.u)).map Node.vertex
  let crossings := es.flatMap fun e =>
    (es.filter fun f => decide (e < f) && theta2610SimpleGraph.mustCross e f).map
      (Node.crossing e)
  let tails := (es.filter fun e => (theta2610Endpoints e).1 == t.u).map Node.free
  vertices ++ crossings ++ tails

def Shape.src (t : Shape) (e : Edge) : Node :=
  let v := (theta2610Endpoints e).1
  if v = t.u then .free e else .vertex v

def dst (e : Edge) : Option Edge → Node
  | none => .vertex (theta2610Endpoints e).2
  | some f => .crossing (min e f) (max e f)

private def Shape.targets (t : Shape) (e : Edge) : List (Option Edge) :=
  (if (theta2610Endpoints e).2 = t.u then [] else [(none : Option Edge)]) ++
    (t.residual.filter fun f : Edge => theta2610SimpleGraph.mustCross e f).map some

/-- Each edge first goes to its head when present, then to each crossing
in the order of the other residual edge. -/
def Shape.graph (t : Shape) : TriGraph :=
  let ns := t.nodes
  t.residual.flatMap fun e =>
    let ref := ns.idxOf (t.src e)
    let sides := t.used e
    (t.targets e).map fun stop =>
      ⟨ref, ns.idxOf (dst e stop), sides.map (term e stop)⟩

def graphs : List TriGraph := shapes.map Shape.graph

private theorem mem_through {u : Fin 17} {e : Edge} :
    e ∈ through u ↔ Incident theta2610SimpleGraph e u := by
  change _ ↔ u = (theta2610Endpoints e).1 ∨ u = (theta2610Endpoints e).2
  simp [through]

/-- The enumeration contains exactly the geometrically admissible choices
of an apex, a pair of spokes and an independent base edge. -/
theorem mem_shapes {t : Shape} : t ∈ shapes ↔ t.Good := by
  unfold shapes
  constructor
  · intro h
    obtain ⟨u, _, h⟩ := List.mem_flatMap.mp h
    obtain ⟨a, ha, h⟩ := List.mem_flatMap.mp h
    obtain ⟨b, hb, h⟩ := List.mem_flatMap.mp h
    obtain ⟨hb, lt⟩ := List.mem_filter.mp hb
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp h
    exact ⟨of_decide_eq_true lt, mem_through.mp ha, mem_through.mp hb,
      Bool.and_eq_true_iff.mp (List.mem_filter.mp hr).2⟩
  · rintro ⟨lt, ha, hb, cr⟩
    refine List.mem_flatMap.mpr ⟨t.u, List.mem_finRange _, ?_⟩
    refine List.mem_flatMap.mpr ⟨t.a, mem_through.mpr ha, ?_⟩
    refine List.mem_flatMap.mpr ⟨t.b, List.mem_filter.mpr
      ⟨mem_through.mpr hb, decide_eq_true lt⟩, ?_⟩
    exact List.mem_map.mpr ⟨t.r, List.mem_filter.mpr
      ⟨List.mem_finRange _, Bool.and_eq_true_iff.mpr cr⟩, rfl⟩

theorem shapes_good {t : Shape} (h : t ∈ shapes) : t.Good := mem_shapes.mp h

variable {t : Shape} {e f : Edge} {stop : Option Edge}

private theorem Shape.mem_residual : e ∈ t.residual ↔ t.Outside e := by
  simp [residual, Outside]

private theorem Shape.mem_targets : stop ∈ t.targets e ↔ t.Target e stop := by
  rw [targets, List.mem_append, List.mem_map]
  split <;> cases stop <;> simp [Target, mem_residual, Cross, *]

theorem mem_graph_iff {v : TriEdge} : v ∈ t.graph ↔
    ∃ e stop, t.Outside e ∧ t.Target e stop ∧
      v = ⟨t.nodes.idxOf (t.src e), t.nodes.idxOf (dst e stop), (t.used e).map (term e stop)⟩ := by
  simp only [Shape.graph, List.mem_flatMap, List.mem_map, Shape.mem_residual, Shape.mem_targets]
  constructor
  · rintro ⟨e, he, stop, hs, eq⟩
    exact ⟨e, stop, he, hs, eq.symm⟩
  · rintro ⟨e, stop, he, hs, eq⟩
    exact ⟨e, he, stop, hs, eq.symm⟩

theorem mem_graph {v : TriEdge} (h : v ∈ t.graph) :
    ∃ e stop, t.Outside e ∧ t.Target e stop ∧
      v = ⟨t.nodes.idxOf (t.src e), t.nodes.idxOf (dst e stop), (t.used e).map (term e stop)⟩ :=
  mem_graph_iff.mp h

theorem Shape.vertex_mem {v : Fin 17} (hv : v ≠ t.u) : Node.vertex v ∈ t.nodes := by
  unfold nodes
  refine List.mem_append.mpr (.inl (List.mem_append.mpr (.inl ?_)))
  exact List.mem_map.mpr ⟨v, List.mem_filter.mpr ⟨List.mem_finRange _, bne_iff_ne.mpr hv⟩, rfl⟩

theorem Shape.free_mem (he : t.Outside e) (hv : (theta2610Endpoints e).1 = t.u) :
    Node.free e ∈ t.nodes := by
  unfold nodes
  refine List.mem_append.mpr (.inr ?_)
  exact List.mem_map.mpr ⟨e, List.mem_filter.mpr ⟨mem_residual.mpr he, beq_iff_eq.mpr hv⟩, rfl⟩

theorem Shape.crossing_mem (he : t.Outside e) (hf : t.Outside f) (lt : e < f) (cr : Cross e f) :
    Node.crossing e f ∈ t.nodes := by
  unfold nodes
  refine List.mem_append.mpr (.inl (List.mem_append.mpr (.inr ?_)))
  refine List.mem_flatMap.mpr ⟨e, mem_residual.mpr he, List.mem_map.mpr ⟨f, ?_, rfl⟩⟩
  exact List.mem_filter.mpr ⟨mem_residual.mpr hf, Bool.and_eq_true_iff.mpr ⟨decide_eq_true lt, cr⟩⟩

theorem Shape.src_mem (he : t.Outside e) : t.src e ∈ t.nodes := by
  simp only [src]
  split
  · exact free_mem he ‹_›
  · exact vertex_mem ‹_›

theorem Shape.dst_mem (he : t.Outside e) (hs : t.Target e stop) : dst e stop ∈ t.nodes := by
  cases stop with
  | none => exact vertex_mem hs
  | some f =>
    obtain ⟨hf, cr⟩ := hs
    have ne : e ≠ f := by
      rintro rfl
      exact Bool.noConfusion ((theta2610SimpleGraph.mustCross_irrefl e).symm.trans cr)
    rcases lt_or_gt_of_ne ne with lt | lt
    · rw [dst, min_eq_left lt.le, max_eq_right lt.le]
      exact crossing_mem he hf lt cr
    · rw [dst, min_eq_right lt.le, max_eq_left lt.le]
      exact crossing_mem hf he lt ((theta2610SimpleGraph.mustCross_symm f e).trans cr)

end Db666.ThetaT

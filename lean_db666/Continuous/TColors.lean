import TPath
import TGraphs

/-!
# A single coloring of the entire parity graph

Vertices are colored by their location in the sphere chart. Both
visits to any shared crossing see the same side. At the apex the
reference node instead uses an initial point chosen once per edge.
-/

open Set
open scoped unitInterval

namespace Db666.ThetaT

open D2Plane D2Geometry SphereReduction Theta2610Encoder R3

variable {U : Drawing} (A : Chart U) {t : Shape} {e f : Edge} {stop : Option Edge}

open scoped Classical in
noncomputable def vertexBit (L : Set Plane) (v : Fin 17) : Bool :=
  decide (∃ (e : Edge) (x : I), (Concrete.parameters U).edgePath e x = U.vertexPos v ∧
    A.path e x ∈ L)

theorem vertexBit_eq {L : Set Plane} {v : Fin 17} {x : I}
    (eq : (Concrete.parameters U).edgePath e x = U.vertexPos v) :
    vertexBit A L v = paint L (A.path e x) := by
  classical
  rw [Bool.eq_iff_iff]
  simp only [vertexBit,paint,decide_eq_true_eq]
  constructor
  · rintro ⟨f,y,other,h⟩
    exact A.path_eq.mpr (other.trans eq.symm) ▸ h
  · exact fun h => ⟨e,x,eq,h⟩

noncomputable def nodeBit (L : Set Plane) : Node → Bool
  | .vertex v => vertexBit A L v
  | .free i => paint L (A.path i (early U i))
  | .crossing i j => paint L (A.path i (param U i j))

noncomputable def coloring (t : Shape) (L : Set Plane) (i : Nat) : Bool :=
  (t.nodes[i]?.map (nodeBit A L)).getD false

theorem coloring_at (L : Set Plane) {n : Node} (h : n ∈ t.nodes) :
    coloring A t L (t.nodes.idxOf n) = nodeBit A L n := by
  rw [coloring,List.getElem?_idxOf h]
  rfl

theorem coloring_src (L : Set Plane) (he : t.Outside e) :
    coloring A t L (t.nodes.idxOf (t.src e)) = paint L (A.path e (sourceTime U t e)) := by
  rw [coloring_at A L (Shape.src_mem he)]
  by_cases eq : (theta2610Endpoints e).1 = t.u
  · simp only [Shape.src,eq,ite_true,nodeBit,sourceTime]
  · simp only [Shape.src,ite_eq_right eq,nodeBit,sourceTime]
    exact vertexBit_eq A ((Concrete.parameters U).edgePath e).source

theorem shared_crossing (hc : Cross e f) :
    A.path e (param U e f) = A.path f (param U f e) := by
  have rev := (theta2610SimpleGraph.mustCross_symm f e).trans hc
  rw [param_eq U hc,param_eq U rev]
  exact A.crossing_center hc

theorem coloring_dst (L : Set Plane) (he : t.Outside e) (target : t.Target e stop) :
    coloring A t L (t.nodes.idxOf (dst e stop)) = paint L (A.path e (stopTime U e stop)) := by
  rw [coloring_at A L (Shape.dst_mem he target)]
  cases stop with
  | none => exact vertexBit_eq A ((Concrete.parameters U).edgePath e).target
  | some f =>
    rcases le_total e f with le|le
    · rw [dst,min_eq_left le,max_eq_right le]; rfl
    · rw [dst,min_eq_right le,max_eq_left le,nodeBit,stopTime,shared_crossing A target.2]

theorem all_rows (ht : t.Good) {L R : Set Plane} (reg : Regions (t.outline A) L R) :
    ∀ v ∈ t.graph, Row U (coloring A t L) v := by
  intro v h
  obtain ⟨i,j,he,target,rfl⟩ := mem_graph h
  refine ⟨i,j,t.used i,rfl,fun _ => used_valid ht he target,?_⟩
  dsimp only
  rw [coloring_src A L he,coloring_dst A L he target]
  exact path_parity A ht he target reg

include A in
theorem rows_of_schoenflies (sf : RelativeSchoenflies) :
    ∀ tri ∈ graphs, ∃ color, ∀ edge ∈ tri, Row U color edge := by
  intro tri h
  obtain ⟨t,mem,rfl⟩ := List.mem_map.mp h
  have ht := shapes_good mem
  obtain ⟨L,R,reg⟩ := regions sf A ht
  exact ⟨_,all_rows A ht reg⟩

theorem all_of_schoenflies (sf : RelativeSchoenflies) :
    SatisfiesAllTris (primaryAssign (read A)) graphs := by
  intro tri h
  obtain ⟨_,rows⟩ := rows_of_schoenflies A sf tri h
  exact color_rows A rows

end Db666.ThetaT

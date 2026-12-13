import TShape

/-!
# Vertices on a triangular outline

Both times defining the base are interior times of its edge. Each
spoke has just one possible vertex, its common starting point.
-/

open Set
open scoped unitInterval

namespace Db666.ThetaT

open D2Geometry SphereReduction Theta2610Encoder R3 D2Incidence

variable {U : Drawing}

private theorem param_mid (U : Drawing) {e f : Edge} (h : Cross e f) :
    param U e f ∈ Ioo (0 : I) 1 := by
  rw [param_eq U h]
  exact (Concrete.parameters U).crossingParameter_interior _ _ h

private theorem spoke_time {t : Shape} {j : Edge} (inc : Incident theta2610SimpleGraph j t.u)
    (cross : Cross j t.r) {y : I}
    (mem : y ∈ uIcc ((spoke t.u j t.r).start U) ((spoke t.u j t.r).finish U)) :
    (Concrete.parameters U).edgePath j y = U.vertexPos t.u ∨ y ∈ Ioo (0 : I) 1 := by
  have first : (spoke t.u j t.r).start U = terminalTime theta2610SimpleGraph t.u j := by
    simp only [spoke, Side.start, decide_eq_true_eq, terminalTime]
    rfl
  rw [first] at mem
  have last : (spoke t.u j t.r).finish U ∈ Ioo (0 : I) 1 := param_mid U cross
  by_cases atStart : y = terminalTime theta2610SimpleGraph t.u j
  · exact .inl (atStart.symm ▸ terminal_pos (Concrete.parameters U) inc)
  right
  rcases mem_uIcc.mp mem with ⟨l,r⟩ | ⟨l,r⟩
  · exact ⟨unitInterval.nonneg'.trans_lt (l.lt_of_ne (Ne.symm atStart)), r.trans_lt last.2⟩
  · exact ⟨last.1.trans_le l, (r.lt_of_ne atStart).trans_le unitInterval.le_one'⟩

theorem vertex_off (A : R3.Chart U) {t : Shape} (ht : t.Good) {e : Edge} {v : Fin 17} (hv : v ≠ t.u)
    {x : I} (eq : (Concrete.parameters U).edgePath e x = U.vertexPos v) :
    A.path e x ∉ t.outline A := by
  rintro ⟨s,hs,y,mem,hit⟩
  have same := (A.path_eq.mp hit).trans eq
  have mid : y ∉ Ioo (0 : I) 1 := fun h => U.edge_no_extra_vertex _ v ⟨y,h,same⟩
  obtain ⟨_,ia,ib,ar,br⟩ := ht
  simp only [Shape.sides,List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl | rfl
  · have apex := (spoke_time ia ar mem).resolve_right mid
    exact hv (U.vertexPos_inj _ _ (same.symm.trans apex))
  · have apex := (spoke_time ib br mem).resolve_right mid
    exact hv (U.vertexPos_inj _ _ (same.symm.trans apex))
  · have ra := param_mid U ((theta2610SimpleGraph.mustCross_symm t.r t.a).trans ar)
    have rb := param_mid U ((theta2610SimpleGraph.mustCross_symm t.r t.b).trans br)
    apply mid
    rcases mem_uIcc.mp mem with ⟨l,r⟩ | ⟨l,r⟩
    · exact ⟨ra.1.trans_le l, r.trans_lt rb.2⟩
    · exact ⟨rb.1.trans_le l, r.trans_lt ra.2⟩

end Db666.ThetaT

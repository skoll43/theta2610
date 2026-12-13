import TDatabase

/-! Local regressions for triangle indexing and the link to LRAT. -/

namespace Db666.CheckTGeometry

open ThetaT Theta2610Encoder D2Incidence R3

private def t : Shape := ⟨0,0,2,4⟩
private def u : Shape := ⟨1,1,7,9⟩

theorem both_ends : t ∈ shapes ∧ u ∈ shapes := by
  rw [mem_shapes, mem_shapes]
  exact ⟨⟨by decide, Or.inl rfl, Or.inl rfl, rfl, rfl⟩,
    ⟨by decide, Or.inr rfl, Or.inr rfl, rfl, rfl⟩⟩

theorem incident_base : (⟨0,0,2,3⟩ : Shape) ∉ shapes := by
  rw [mem_shapes]
  intro h
  have impossible : false = true := h.2.2.2.2
  contradiction

theorem free_tail : t.src 8 = .free 8 ∧ t.src 1 = .vertex 2 := by decide

theorem missing_head : ¬ u.Target 17 none := by
  simp [Shape.Target, u, theta2610Endpoints]

theorem common_node : dst 5 (some 8) = dst 8 (some 5) ∧
    dst 5 (some 8) = .crossing 5 8 := by decide

theorem three_sides : (t.used 10).map Side.axis = [0,2,4] := by decide

private def db : FastClauseDB := #[none, some [posLit 1]]
private def cnf := "p cnf 1 2\n1 0\n-1 0\n".toUTF8
private def proofBytes := "3 0 1 2 0\n".toUTF8

private def tiny (unit : Lit) (steps : List LratStep) : Bool :=
  checkLratFast (appendCubeUnitsFast db [unit]) 1 steps

theorem tiny_leaf : tiny (negLit 1) [.addRup 3 [] [1,2]] = true := by decide

theorem wrong_cube : tiny (posLit 1) [.addRup 3 [] [1,2]] = false := by decide

theorem missing_proof : tiny (negLit 1) [] = false := by decide

-- Exercise the byte parsers separately from the kernel reductions above.
#eval show IO Unit from do
  unless leafOK db [negLit 1] (cnf, proofBytes) &&
      !leafOK db [posLit 1] (cnf, proofBytes) &&
      !leafOK db [negLit 1] (cnf, .empty) do
    throw (IO.userError "tiny LRAT regression")

#print axioms both_ends
#print axioms incident_base
#print axioms free_tail
#print axioms missing_head
#print axioms common_node
#print axioms three_sides
#print axioms tiny_leaf
#print axioms wrong_cube
#print axioms missing_proof

end Db666.CheckTGeometry

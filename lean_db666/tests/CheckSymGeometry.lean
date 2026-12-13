import SymPair

/-! Small kernel regressions independent of the DIMACS archive. -/

namespace Db666.CheckSymGeometry

open D2Geometry SphereReduction Theta2610Encoder ThetaSym KSignedSum

theorem table_edges : revE 0 = 1 ∧ revE 3 = 6 ∧ revE 7 = 2 ∧
    revE 9 = 16 ∧ revE 13 = 12 ∧ revV 0 = 1 ∧ revV 1 = 0 := by decide

theorem double_read {U : Drawing} (A : R3.Chart U) :
    primaryAssign (R3.read (partner (partner A))) = primaryAssign (R3.read A) :=
  (partner_twice A).primary

theorem first_sign {U : Drawing} (A : R3.Chart U) :
    (R3.read (partner A)).sgn (0 : Edge) (3 : Edge) = !((R3.read A).sgn (1 : Edge) (6 : Edge)) :=
  partner_sign (e := 0) (f := 3) A (by unfold R3.Cross; decide)

theorem first_order {U : Drawing} (A : R3.Chart U) :
    (R3.read (partner A)).crossOrder (0 : Edge) (3 : Edge) (4 : Edge) = (R3.read A).crossOrder (1 : Edge) (5 : Edge) (6 : Edge) :=
  partner_order (e := 0) (f := 3) (g := 4) A
    (by unfold R3.Cross; decide) (by unfold R3.Cross; decide)

theorem ties {U : Drawing} (A : R3.Chart U)
    (h : word (R3.signs (R3.read A)) = word (R3.signs (R3.read (partner A)))) :
    Chosen (R3.signs (R3.read A)) ∧ Chosen (R3.signs (R3.read (partner A))) := by
  have twice : R3.signs (R3.read (partner (partner A))) = R3.signs (R3.read A) := congrArg R3.bits (partner_twice A).primary
  rw [chosen_iff, chosen_iff, twice, h]
  exact ⟨fun _ _ eq => eq, fun _ _ eq => eq⟩

private def tied : Assign := fun n => decide (1 ≤ n ∧ n ≤ 10 ∨ 1939 ≤ n ∧ n ≤ 1947)

theorem gates : (block 1939).eval tied = true ∧
    (block 1939).eval (fun n => tied n && n != 1947) = false ∧
    (block 1939).eval (fun n => tied n || n == 24) = false := by decide

theorem nonunique : (block 1939).eval (fun _ => false) = true ∧
    (block 1939).eval (fun n => n == 1947) = true := by decide

theorem last_violation :
    ¬ ∃ b, Agrees 1939 (fun n => tied n || n == 24) b ∧ (block 1939).eval b = true := by
  rw [projection _ (by decide)]
  unfold Chosen R3.bits
  decide

theorem special : blocked [negLit 19,negLit 87,posLit 1917] = true ∧
    blocked [negLit 19,negLit 87,negLit 1917] = true ∧
    blocked [negLit 19,posLit 87,negLit 1917] = false := by decide

#print axioms table_edges
#print axioms double_read
#print axioms first_sign
#print axioms first_order
#print axioms ties
#print axioms gates
#print axioms nonunique
#print axioms last_violation
#print axioms special

end Db666.CheckSymGeometry

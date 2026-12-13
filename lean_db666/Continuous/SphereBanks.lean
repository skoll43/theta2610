import SphereCells

/-!
# Comparison parity on the two sides of edge 0

Each transverse edge contributes one port to each bank, in opposite
rank order. The head corner for edge 1 separates the banks. Both tail
corners lie after the banks, with edge 8 just before edge 2.
-/

namespace Db666.D2Geometry.PoleParity

open KCompare Theta2610Encoder D2Orientation

private def front (a : Fin 18) : Fin 72 := (KPortOrder.Port.bank (y := 18) (x := 18) a true).slot
private def back (a : Fin 18) : Fin 72 := (KPortOrder.Port.bank (y := 18) (x := 18) a false).slot

private theorem bank (p : Pattern) (i : Edge)
    (hi : theta2610SimpleGraph.mustCross (0 : Edge) i = true) (f : Fin 72 → Bool) :
    (parity (group i) fun x => f (pos p x)) =
      (f (front (rankAlong p 0 true i hi)) ^^ f (back (rankAlong p 0 true i hi))) := by
  have ne : head i ≠ tail i := (theta2610SimpleGraph.no_loops i).symm
  rw [group, ite_eq_left hi]
  simp only [parity, List.foldr_cons, List.foldr_nil, Bool.xor_false, pos, port, dite_eq_left hi,
    atTail, beq_eq_false_iff_ne.mpr ne, beq_self_eq_true]
  cases p.sgn i (0 : Edge)
  · exact Bool.xor_comm _ _
  · rfl

private theorem corner (p : Pattern) (i : Edge)
    (hi : theta2610SimpleGraph.mustCross (0 : Edge) i = false) (f : Fin 72 → Bool) :
    (parity (group i) fun x => f (pos p x)) = f (cornerPort false 0 i).slot := by
  simp [group, hi, parity, pos, port]

private theorem bank_bank (a b : Fin 18) (ne : a ≠ b) :
    ((decide (front a < front b) ^^ decide (front a < back b)) ^^
      (decide (back a < front b) ^^ decide (back a < back b))) = false := by
  have ab : front a < back b := by change a.val < 53 - b.val; omega
  have ba : ¬ back a < front b := by change ¬ 53 - a.val < b.val; omega
  have reverse : back a < back b ↔ ¬ front a < front b := by
    change 53 - a.val < 53 - b.val ↔ ¬ a.val < b.val
    omega
  by_cases h : front a < front b <;> simp [ab, ba, reverse, h]

private theorem distinct (i j : Edge)
    (hi : i ∈ ([1,2,3,4,5,6,7] : List Edge))
    (hj : j ∈ ([1,8,9,10,11,12,13,14,15,16,17] : List Edge))
    (ci : theta2610SimpleGraph.mustCross (0 : Edge) i = true)
    (cj : theta2610SimpleGraph.mustCross (0 : Edge) j = true) :
    i ≠ j ∧ i ≠ 1 ∧ j ≠ 1 := by
  have ni : i ≠ 1 := by rintro rfl; contradiction
  have nj : j ≠ 1 := by rintro rfl; contradiction
  refine ⟨?_, ni, nj⟩
  rintro rfl
  have disjoint : ∀ k : Edge, k ∈ ([1,2,3,4,5,6,7] : List Edge) →
      k ∈ ([1,8,9,10,11,12,13,14,15,16,17] : List Edge) → k = 1 := by decide
  exact ni (disjoint i hi hj)

private theorem single_left (i : Edge)
    (hi : i ∈ ([1,2,3,4,5,6,7] : List Edge))
    (ci : theta2610SimpleGraph.mustCross (0 : Edge) i = false) :
    i = 1 ∨ i = 2 := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | decide | contradiction

private theorem single_right (j : Edge)
    (hj : j ∈ ([1,8,9,10,11,12,13,14,15,16,17] : List Edge))
    (cj : theta2610SimpleGraph.mustCross (0 : Edge) j = false) :
    j = 1 ∨ j = 8 := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
  rcases hj with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | decide | contradiction

theorem bank_comparisons (p : Pattern) (i j : Edge)
    (hi : i ∈ ([1,2,3,4,5,6,7] : List Edge))
    (hj : j ∈ ([1,8,9,10,11,12,13,14,15,16,17] : List Edge)) :
    (parity (group i) fun x => parity (group j) fun y => decide (pos p x < pos p y)) =
      ((i == 1 && j == 8) ^^
        ((i == 1 && theta2610SimpleGraph.mustCross (0 : Edge) j) ^^
          (theta2610SimpleGraph.mustCross (0 : Edge) i && j == 1))) := by
  cases ci : theta2610SimpleGraph.mustCross (0 : Edge) i with
  | false =>
    rw [corner p i ci (fun u => parity (group j) fun y => decide (u < pos p y))]
    cases cj : theta2610SimpleGraph.mustCross (0 : Edge) j with
    | false =>
      rw [corner p j cj (fun v => decide ((cornerPort false 0 i).slot < v))]
      rcases single_left i hi ci with rfl | rfl <;>
        rcases single_right j hj cj with rfl | rfl <;> decide
    | true =>
      rw [bank p j cj (fun v => decide ((cornerPort false 0 i).slot < v))]
      have ne : j ≠ 8 := by rintro rfl; contradiction
      simp only [beq_eq_false_iff_ne.mpr ne, Bool.and_false, Bool.false_xor,
        Bool.and_true, Bool.false_and, Bool.xor_false]
      generalize rankAlong p 0 true j cj = b
      rcases single_left i hi ci with rfl | rfl <;> revert b <;> decide
  | true =>
    rw [bank p i ci (fun u => parity (group j) fun y => decide (u < pos p y))]
    cases cj : theta2610SimpleGraph.mustCross (0 : Edge) j with
    | false =>
      let a := rankAlong p 0 true i ci
      rw [corner p j cj (fun v => decide (front a < v)),
        corner p j cj (fun v => decide (back a < v))]
      have ne : i ≠ 1 := by rintro rfl; contradiction
      simp only [beq_eq_false_iff_ne.mpr ne, Bool.false_and, Bool.false_xor, Bool.true_and]
      generalize a = b
      rcases single_right j hj cj with rfl | rfl <;> revert b <;> decide
    | true =>
      obtain ⟨ne, first, last⟩ := distinct i j hi hj ci cj
      let a := rankAlong p 0 true i ci
      rw [bank p j cj (fun v => decide (front a < v)),
        bank p j cj (fun v => decide (back a < v)), bank_bank _ _ (rankAlong_ne p true ci cj ne)]
      simp [beq_eq_false_iff_ne.mpr first, beq_eq_false_iff_ne.mpr last]

end Db666.D2Geometry.PoleParity

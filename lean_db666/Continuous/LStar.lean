import TCore

/-!
# Twenty-six leaves excluded by the second K star

The star starts after all jobs on cut edge zero. Its first free variable
remains symbolic. Resolving its second and seventh clauses eliminates this
variable and gives the implication from sign 15 to sign 20.
-/

namespace Db666.ThetaT

open KCompare KSignedSum Theta2610Encoder

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1600000 in
private theorem star_clauses (n : Nat) :
    (starCut false 1 (starIdFrom false 1 n))[1]? =
        some [negLit 15, posLit 20, negLit n] ∧
    (starCut false 1 (starIdFrom false 1 n))[6]? = some [posLit n] := by
  exact ⟨rfl,rfl⟩

private theorem star_imp {a : Assign} (n : Nat)
    (h : (starCut false 1 (starIdFrom false 1 n)).eval a = true) :
    a 15 = true → a 20 = true := by
  have u := List.all_eq_true.mp h _ (List.mem_of_getElem? (star_clauses n).1)
  have v := List.all_eq_true.mp h _ (List.mem_of_getElem? (star_clauses n).2)
  simp only [Clause.eval,negLit,posLit,Lit.eval,List.any_cons,List.any_nil,Bool.or_false] at u v
  intro x
  cases h1 : a 20 <;> cases h2 : a n <;> simp_all

private theorem family_imp {a : Assign} {rs : List Edge} {first : Nat}
    (h : (runFamily false (0 :: 1 :: rs) first).cnf.eval a = true) :
    a 15 = true → a 20 = true := by
  let n := (runCut false 0 first).state.next
  have rem : (runFamily false (1 :: rs) n).cnf.eval a = true :=
    ((append_iff a (runCut false 0 first).cnf (runFamily false (1 :: rs) n).cnf).mp h).2
  have one : (runCut false 1 n).cnf.eval a = true :=
    ((append_iff a (runCut false 1 n).cnf
      (runFamily false rs (runCut false 1 n).state.next).cnf).mp rem).1
  exact star_imp n ((append_iff a (starCut false 1 (starIdFrom false 1 n))
      (pairLoop false (PortState.initial false 1 n) (jobs 1)).cnf).mp one).1

theorem star_implication {a : Assign} (sat : ThetaSym.fullPrefix.eval a = true) :
    a 15 = true → a 20 = true := by
  have r := ((append_iff a R3.fullPrefix ThetaSym.added).mp sat).1
  have k := ((append_iff a K13.fullPrefix R3.added).mp r).1
  have d := ((append_iff a D2Geometry.archivedPrefix K13.added).mp k).1
  have o := ((append_iff a (orderCNF ++ (family false).cnf)
      (D2Geometry.PairFamily.run false (D2Geometry.PairFamily.archivedCuts false)
        (family false).next).cnf).mp d).1
  exact family_imp (rs := (List.finRange 18).drop 2) (first := 1939)
    ((append_iff a orderCNF (family false).cnf).mp o).2

def starLeaves : List Nat :=
  [290,159,157,160,208,207,183,139,182,191,198,177,244,176,245,190,200,186,247,171,197,169,168,195,
    166,194]

def starBlocked (c : List Lit) : Bool := c.contains (posLit 15) && c.contains (negLit 20)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
theorem star_count :
    (theta2610IndexedLeaves293.filter (fun p => starBlocked p.2)).map Prod.fst = starLeaves ∧
    starLeaves.length = 26 ∧ starLeaves.Nodup ∧
    (theta2610IndexedLeaves293.all (fun p => starLeaves.contains p.1 == starBlocked p.2)) = true := by
  decide +kernel

theorem star_not_blocked {a : Assign} (sat : ThetaSym.fullPrefix.eval a = true)
    {c : List Lit} (hc : cubeSat a c = true) : starBlocked c = false := by
  apply Bool.eq_false_iff.mpr
  intro b
  simp only [starBlocked,Bool.and_eq_true,List.contains_iff_mem] at b
  simp only [cubeSat,List.all_eq_true] at hc
  have u : a 15 = true := by simpa [Lit.eval,posLit] using hc _ b.1
  simpa [Lit.eval,negLit,star_implication sat u] using hc _ b.2

theorem star_excludes {a : Assign} (sat : ThetaSym.fullPrefix.eval a = true)
    {item : Nat × List Lit} (mem : item ∈ theta2610IndexedLeaves293)
    (idx : item.1 ∈ starLeaves) : ¬ cubeSat a item.2 = true := by
  have eq : starLeaves.contains item.1 = starBlocked item.2 :=
    beq_iff_eq.mp (List.all_eq_true.mp star_count.2.2.2 item mem)
  intro h
  exact Bool.false_ne_true ((star_not_blocked sat h).symm.trans
    (eq.symm.trans (List.contains_iff_mem.mpr idx)))

end Db666.ThetaT

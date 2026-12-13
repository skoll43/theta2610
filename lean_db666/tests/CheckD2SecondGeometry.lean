import D2SecondCache
import D2SecondLeg

/-!
# D2-05. The second endpoint block of the boundary

Exercise the order of the second block, transfer the six clauses by
permutation, and test signed cache keys and both bases of a terminal leg.
-/

namespace Db666.CheckD2SecondGeometry

open D2Geometry D2Incidence D2Intervals D2Orientation Theta2610Encoder KSignedSum

/-- Rebase the padded circle at stretch 0 and check the two joins
from bank 2 through corner 3 to bank 4. -/
theorem seam (i j k : Fin 18) :
    let p := D2Boundary.rotate 36 (position .e2 ⟨some true, i⟩)
    let q := D2Boundary.rotate 36 (position .e2 ⟨none, j⟩)
    let r := D2Boundary.rotate 36 (position .e2 ⟨some false, k⟩)
    p.val / 18 = 2 ∧ q.val / 18 = 3 ∧ r.val / 18 = 4 ∧ p < q ∧ q < r ∧
      cwStrictBetween 144 p.val q.val r.val = true := by
  dsimp only
  rw [D2Boundary.cwStrictBetween_rotate]
  have steps : (position .e2 ⟨some true, i⟩).val < (position .e2 ⟨some false, k⟩).val := by
    simp only [position]
    omega
  rw [KPortOrder.cwStrictBetween_of_lt _ _ _ steps]
  simp only [D2Boundary.rotate, position, Fin.lt_def]
  rw [show (36 : Fin (8 * 18)).val = 36 by rfl]
  grind

variable {n : ℕ} (x₁ : Port n)

theorem across_corner (i j k : Fin n) :
    inArc x₁ ⟨none, j⟩ .e2 ⟨some true, i⟩ = true ∧
    inArc x₁ ⟨some false, k⟩ .e2 ⟨none, j⟩ = true ∧
    inArc x₁ ⟨some true, i⟩ .e2 ⟨none, j⟩ = false ∧
    inArc x₁ ⟨none, j⟩ .e2 ⟨some false, k⟩ = false := by
  simp only [inArc_eq_ordered, endpoint, ordered, position]
  grind

/-- The query of rank j must precede the endpoint of rank i. This
reverses the comparison in D2-04. Both comparisons exclude ties. -/
theorem within_stretch (i j : Fin n) :
    (inArc x₁ ⟨some true, i⟩ .e2 ⟨some true, j⟩ = true ↔ j < i) ∧
    (inArc x₁ ⟨none, i⟩ .e2 ⟨none, j⟩ = true ↔ j < i) ∧
    (inArc x₁ ⟨some false, i⟩ .e2 ⟨some false, j⟩ = true ↔ i < j) := by
  simp only [inArc_eq_ordered, endpoint, ordered, position, Fin.lt_def]
  grind

def swapFirstTwo {α : Type} : List α → List α
  | a :: b :: tail => b :: a :: tail
  | xs => xs

theorem swap_perm {α : Type} (xs : List α) : (swapFirstTwo xs).Perm xs := by
  match xs with
  | [] | [_] => exact List.Perm.refl _
  | a :: b :: tail => exact List.Perm.swap a b tail

/-- Exchange the first two literals of each clause and reorder the
clauses as 2,1,3,4,5,6. This identity holds even for repeated literals. -/
theorem six_clauses (a b o z : Lit) :
    bankCNF .e2 a b o z = swapFirstTwo ((bankCNF .e1 a b o z).map swapFirstTwo) ∧
    (bankCNF .e2 a b o z).Perm ((bankCNF .e1 a b o z).map swapFirstTwo) ∧
    ([2, 1, 3, 4, 5, 6] : List ℕ).map
      (fun k => (bankCNF .e1 a b o z)[k-1]?.map swapFirstTwo) =
        (bankCNF .e2 a b o z).map some :=
  ⟨rfl, swap_perm ((bankCNF .e1 a b o z).map swapFirstTwo), rfl⟩

/-- Transfer the semantics of D2-04 by permutation alone. -/
theorem clauses_transfer (fn : Assign) (a b o z : Lit) :
    (bankCNF .e2 a b o z).eval fn = true ↔
      z.eval fn = bankValue (a.eval fn) (b.eval fn) (o.eval fn) := by
  have inside (c : Clause) : Clause.eval fn (swapFirstTwo c) = Clause.eval fn c :=
    (swap_perm c).any_eq
  have same : (bankCNF .e2 a b o z).eval fn = (bankCNF .e1 a b o z).eval fn := by
    unfold CNF.eval
    rw [(six_clauses a b o z).2.1.all_eq, List.all_map]
    rw [show Clause.eval fn ∘ swapFirstTwo = Clause.eval fn from funext inside]
  rw [same, bankCNF_iff]

/-- Negate the stored comparison to ask for (g,f), as well as both bank
literals and the output. The variable z then complements membership. -/
theorem negative_output (fn : Assign) (a b o z : Lit) (i j : Fin n) (ne : i ≠ j)
    (order : o.eval fn = decide (i.val < j.val)) :
    let call := query .e2 false i j (some a.neg) (some b.neg) o.neg z.neg
    call.1 = .lit z.neg ∧ call.2.length = 6 ∧
    (call.2.eval fn = true ↔ z.eval fn =
      !inArc x₁ ⟨some (!a.eval fn), i⟩ .e2 ⟨some (!b.eval fn), j⟩) := by
  have reverse : o.neg.eval fn = ordered .e2 i.val j.val := by
    rw [lit_eval_neg, order, ordered, Bool.eq_iff_iff]
    simp
    omega
  refine ⟨rfl, rfl, ?_⟩
  have eq := bankCNF_iff_inArc fn .e2 a.neg b.neg o.neg z.neg
    x₁ ⟨some (a.neg.eval fn), i⟩ i j rfl ne reverse
  rw [lit_eval_neg, lit_eval_neg, lit_eval_neg] at eq
  exact eq.trans (by cases z.eval fn <;> simp)

theorem opposite_port (fn : Assign) (a o z : Lit) (i : Fin n) :
    let call := query .e2 true i i (some a) (some a.neg) o z
    call = (.lit a.neg, []) ∧ call.1.eval fn =
      inArc x₁ ⟨some (a.eval fn), i⟩ .e2 ⟨some (a.neg.eval fn), i⟩ := by
  have valid : ValidBanks true (⟨some (a.eval fn), i⟩ : Port n) ⟨some (a.neg.eval fn), i⟩ := by
    simp [ValidBanks, lit_eval_neg]
  refine ⟨rfl, ?_⟩
  rw [← value_eq_inArc _ _ .e2 true _ valid]
  exact lit_eval_neg _ _

/-- A head call with false order and true sign revisits the endpoint
on stretch 4. The inactive guard prevents consumption of this false positive. -/
theorem coincident_counterexample (i : Fin n) :
    let x : Port n := ⟨some (endpointBank .e2 (.mid false) true true), i⟩
    let q : Port n := ⟨some (queryBank true true), i⟩
    guardBit .e2 (.mid false) true = true ∧ q = x ∧ ¬ValidBanks true x q ∧
      value .e2 true x q = true ∧ inArc x₁ x .e2 q = false := by
  refine ⟨rfl, rfl, fun h => h.2 rfl, rfl, ?_⟩
  exact Bool.eq_false_iff.mpr fun h => (Fin.lt_irrefl i) ((within_stretch x₁ i i).2.2.mp h)

/-- The signed equation consumes the shortcut only on active calls. -/
theorem leg_consumer (p : SecondLeg) (fn : Assign) (a : Lit) (i : Fin n)
    (crossing : Option D2Pair.Crossing) (other : Bit)
    (bank : (p.q.values fn).t2 = some (a.eval fn)) :
    let inside := inArc x₁ ⟨some (a.eval fn), i⟩ .e2 ⟨some (p.bank.eval fn), i⟩
    ((D2Pair.Pair.mk (.lit a.neg) crossing).emit p.guard other).eval fn =
      ((D2Pair.Pair.mk (.const inside) crossing).emit p.guard other).eval fn := by
  apply p.consumer_congr
  intro active
  have opposite := Option.some.inj (bank.symm.trans (p.opposite active))
  have valid : ValidBanks true (⟨some (a.eval fn), i⟩ : Port n) ⟨some (p.bank.eval fn), i⟩ := by
    simp [ValidBanks, opposite]
  simp only [Bit.eval, ← value_eq_inArc _ _ .e2 true _ valid]
  exact lit_eval_neg _ _

/-- The definition of z remains mandatory even with the guard true. -/
theorem inactive_still_checks (p : SecondLeg) (fn : Assign) (a o z : Lit)
    (off : p.guard.eval fn = true) (wrong : z.eval fn = a.eval fn) :
    let consume := (D2Pair.Pair.mk (.lit z) none).emit p.guard (.const false)
    consume.eval fn = true ∧ (bankCNF .e2 a a.neg o z ++ consume).eval fn = false := by
  refine ⟨p.inactive_consumer off _ _, Bool.eq_false_iff.mpr ?_⟩
  rw [Ne, append_iff, clauses_transfer, lit_eval_neg, wrong]
  cases a.eval fn <;> simp [bankValue]

/-! The short path of Θ(2,6,10) in the two possible directions. -/

def shortCut : Cut theta2610SimpleGraph :=
  ⟨(0 : Edge), (1 : Edge), (2 : Fin 17), (0 : Fin 17), (1 : Fin 17),
    by change (0 : Edge) ≠ 1; decide, .inr rfl, .inl rfl⟩

def backCut : Cut theta2610SimpleGraph :=
  ⟨(1 : Edge), (0 : Edge), (2 : Fin 17), (1 : Fin 17), (0 : Fin 17),
    by change (1 : Edge) ≠ 0; decide, .inl rfl, .inr rfl⟩

def middle : ChordInput :=
  ⟨shortCut, 3, by change (3 : Edge) ≠ 0 ∧ (3 : Edge) ≠ 1; decide, by unfold Incident; decide⟩

def baseTail : SecondLeg :=
  ⟨middle, 3, .inl rfl, by
    change (3 : Fin 17) ≠ 2 ∧ (3 : Fin 17) ≠ 0 ∧ (3 : Fin 17) ≠ 1
    decide, by unfold Incident; decide⟩

def baseHead : SecondLeg :=
  ⟨middle, 4, .inr rfl, by
    change (4 : Fin 17) ≠ 2 ∧ (4 : Fin 17) ≠ 0 ∧ (4 : Fin 17) ≠ 1
    decide, by unfold Incident; decide⟩

/-- The query from the tail uses the positive guard. From the head
both the order guard and the bank literal are negated. -/
theorem two_bases (fn : Assign) :
    middle.mode = .mid ∧
    baseTail.head = false ∧ baseTail.bank = middle.s₂ ∧ baseTail.guard = [middle.ord] ∧
    baseHead.head = true ∧ baseHead.bank = middle.s₂.neg ∧ baseHead.guard = [middle.ord.neg] ∧
    (baseTail.guard.eval fn = false ↔ middle.ord.eval fn = false) ∧
    (baseHead.guard.eval fn = false ↔ middle.ord.eval fn = true) ∧
    baseTail.guard.eval fn ≠ baseHead.guard.eval fn := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, baseTail.active_mid rfl fn,
    baseHead.active_mid rfl fn, ?_⟩
  change Clause.eval fn [middle.ord] ≠ Clause.eval fn [middle.ord.neg]
  simp [Clause.eval, lit_eval_neg]

def firstAtTail : SecondLeg :=
  ⟨⟨shortCut, 2, by change (2 : Edge) ≠ 0 ∧ (2 : Edge) ≠ 1; decide, by unfold Incident; decide⟩,
    3, .inr rfl, baseTail.outside, by unfold Incident; decide⟩

def firstAtHead : SecondLeg :=
  ⟨⟨backCut, 7, by change (7 : Edge) ≠ 1 ∧ (7 : Edge) ≠ 0; decide, by unfold Incident; decide⟩,
    7, .inl rfl, by
      change (7 : Fin 17) ≠ 2 ∧ (7 : Fin 17) ≠ 1 ∧ (7 : Fin 17) ≠ 0
      decide, by unfold Incident; decide⟩

theorem unguarded_incidence (fn : Assign) :
    firstAtTail.q.mode = .v1Tail ∧ firstAtTail.head = true ∧ firstAtTail.guard = [] ∧
    firstAtHead.q.mode = .v1Head ∧ firstAtHead.head = false ∧ firstAtHead.guard = [] ∧
    (firstAtTail.q.values fn).t2 = some (!(firstAtTail.bank.eval fn)) ∧
    (firstAtHead.q.values fn).t2 = some (!(firstAtHead.bank.eval fn)) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, firstAtTail.opposite rfl, firstAtHead.opposite rfl⟩

/-- The query key keeps (3,4). The order literal reads (4,3) on the
second cut edge. The two residual edges share vertex 4. -/
theorem adjacent_residuals (P : Pattern) (fn : Assign) (keep : Agrees 1939 (primaryAssign P) fn)
    (x₁ : Port 18) (a b : Lit) (z : ℕ) :
    let p : SecondCall := ⟨3, some a, 4, some b⟩
    theta2610SimpleGraph.edgesAdj (3 : Edge) (4 : Edge) = true ∧
    theta2610SimpleGraph.mustCross (3 : Edge) (4 : Edge) = false ∧
    p.ord shortCut = ordAlong 1 true 4 3 ∧
    ((p.cnf shortCut z).eval fn = true ↔
      fn z = inArc x₁ ⟨some (a.eval fn), rankAlong P 1 true 3 (by decide)⟩ .e2
        ⟨some (b.eval fn), rankAlong P 1 true 4 (by decide)⟩) := by
  refine ⟨by decide, by decide, rfl, ?_⟩
  exact bankClauses_iff (e := 1) (f := 3) (g := 4) keep .e2 true (by decide) (by decide)
    (by decide) x₁ ⟨some (a.eval fn), rankAlong P 1 true 3 (by decide)⟩ a b ⟨z, true⟩ rfl

/-- The identical signed key hits the cache without consuming a variable.
Reversing just the query literal makes a fresh six-clause entry. -/
theorem cache_polarity (a b : Lit) (idx : Edge → Fin 18) (z : ℕ) :
    let p : SecondCall := ⟨3, some a, 4, some b⟩
    let q : SecondCall := ⟨3, some a, 4, some b.neg⟩
    let miss := SecondCache.step SecondCache.empty shortCut idx p z
    let hit := SecondCache.step miss.cache shortCut idx p miss.next
    let changed := SecondCache.step hit.cache shortCut idx q hit.next
    miss.cnf.length = 6 ∧ miss.next = z+1 ∧ hit.out = miss.out ∧ hit.cnf = [] ∧
      hit.next = z+1 ∧ changed.out = .lit ⟨z+1, true⟩ ∧ changed.cnf.length = 6 ∧
      changed.next = z+2 := by
  intro p q miss hit changed
  have diff : q ≠ p := by
    intro eq
    have bad := congrArg SecondCall.b eq
    change some b.neg = some b at bad
    have pol := congrArg Lit.pol (Option.some.inj bad)
    simp [Lit.neg] at pol
  have fresh : miss.cache q = none := SecondCache.other shortCut idx SecondCache.empty z diff
  have again : hit = ⟨miss.out, miss.cache, miss.next, [], miss.effective⟩ :=
    SecondCache.repeat_call (p := p) shortCut idx SecondCache.empty rfl z miss.next
  unfold changed
  rw [again]
  dsimp only
  rw [SecondCache.miss shortCut idx (p := q) rfl fresh]
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

#print axioms seam
#print axioms across_corner
#print axioms within_stretch
#print axioms swap_perm
#print axioms six_clauses
#print axioms clauses_transfer
#print axioms negative_output
#print axioms opposite_port
#print axioms coincident_counterexample
#print axioms leg_consumer
#print axioms inactive_still_checks
#print axioms two_bases
#print axioms unguarded_incidence
#print axioms adjacent_residuals
#print axioms cache_polarity

end Db666.CheckD2SecondGeometry

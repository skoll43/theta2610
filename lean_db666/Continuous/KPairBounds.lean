import KPairSyntax
import D2PairBounds

/-!
# K2. Bounds on activation gates and signed terms

Each independent pair of legs contributes one term. It consumes one ID
exactly when both membership tests are literals. Its gate is placed after
the IDs consumed by the preceding slots and before the grouped sum.
-/

namespace Db666.KCompare.PairInput

open Theta2610Encoder KIntersection KSignedSum D2Pair EncoderCircuit D2Orientation

variable (p : PairInput)

def Valid : Prop :=
  KCompare.Valid p.r p.p1 ∧ KCompare.Valid p.r p.p2 ∧
    KCompare.Valid p.r p.q1 ∧ KCompare.Valid p.r p.q2

theorem valid_left (valid : p.Valid) (i : Bool) : KCompare.Valid p.r (p.left i) := by
  cases i
  · exact valid.2.1
  · exact valid.1

theorem valid_right (valid : p.Valid) (i : Bool) : KCompare.Valid p.r (p.right i) := by
  cases i
  · exact valid.2.2.2
  · exact valid.2.2.1

private structure SlotBounds (start stop : Nat) (xs : List Crossing) : Prop where
  valid : EncoderCircuit.Valid start (xs.flatMap Crossing.andGates)
  next : nextLower start (xs.flatMap Crossing.andGates) = stop
  count : start + (xs.flatMap Crossing.andGates).length = stop
  terms : ∀ t ∈ xs.map Crossing.term, t.below stop

private theorem SlotBounds.append {a b c : Nat} {xs ys : List Crossing}
    (left : SlotBounds a b xs) (right : SlotBounds b c ys) :
    SlotBounds a c (xs ++ ys) := by
  have le : b ≤ c := right.count ▸ Nat.le_add_right _ _
  constructor
  · rw [List.flatMap_append]
    exact valid_append_from _ _ _ _ left.valid left.next right.valid
  · rw [List.flatMap_append, nextLower_append, left.next, right.next]
  · rw [List.flatMap_append, List.length_append, ← Nat.add_assoc, left.count, right.count]
  · rw [List.map_append, List.forall_mem_append]
    refine ⟨fun t h => ?_, right.terms⟩
    obtain ⟨pos, act⟩ := left.terms t h
    exact ⟨pos.trans_le le, fun l hl => (act l hl).trans_le le⟩

private theorem chain (ss : List Slot) (nd : ss.Nodup)
    (addr count : Slot → Nat) (xs : Slot → List Crossing)
    (bounds : ∀ s, SlotBounds (addr s) (addr s + count s) (xs s))
    (first : Nat)
    (idx : ∀ s ∈ ss, addr s = first + ((ss.takeWhile (· != s)).map count).sum) :
    SlotBounds first (first + (ss.map count).sum) (ss.flatMap xs) := by
  induction ss generalizing first with
  | nil => exact ⟨trivial, rfl, rfl, by simp⟩
  | cons s ss ih =>
    obtain ⟨away, nodup⟩ := List.nodup_cons.mp nd
    have current : addr s = first := by
      simpa [List.takeWhile_cons] using idx s List.mem_cons_self
    have here := bounds s
    rw [current] at here
    have rest := ih nodup (first + count s) (by
      intro u hu
      have ne : s ≠ u := fun eq => away (eq.symm ▸ hu)
      simpa [List.takeWhile_cons, bne_iff_ne.mpr ne, Nat.add_assoc] using
        idx u (List.mem_cons_of_mem s hu))
    rw [List.map_cons, List.sum_cons, ← Nat.add_assoc, List.flatMap_cons]
    exact here.append rest

private theorem input_kind (e g : Edge) (a : Label) :
    (meetsInput e g a).isSome = theta2610SimpleGraph.mustCross a.1 e := by
  cases h : theta2610SimpleGraph.mustCross a.1 e <;> cases u : atTail a <;>
    simp [meetsInput, meetsLeg, h, u]

private theorem input_low {e g : Edge} {a : Label} (ne : g ≠ e)
    (hc : theta2610SimpleGraph.mustCross a.1 g = true) {i : Nat} (lo : 1939 ≤ i) :
    ∀ l ∈ meetsInput e g a, l.var < i := by
  have h := meetsLeg_below ne hc
  unfold meetsInput
  cases eq : meetsLeg e g a <;> simp [eq, Bit.below] at h ⊢
  exact h.trans_le lo

private theorem single_bounds {n : Nat} {x y : Option Lit} {l : Lit} (a b : Bool)
    (low : l.var < n) (hx : ∀ u ∈ x, u.var < n) (hy : ∀ u ∈ y, u.var < n) :
    SlotBounds n (n + (x.isSome && y.isSome).toNat)
      [⟨⟨.const a, .const b, l, 0, 0⟩, x, y, n⟩] := by
  have pos : (Factors.mk (.const a) (.const b) l 0 0).pos.var < n := by
    cases a <;> cases b <;> exact low
  cases x <;> cases y <;> constructor <;>
    simp [Crossing.andGates, EncoderCircuit.Valid, nextLower, Crossing.term,
      Term.below, pos] at hx hy ⊢ <;> omega

private theorem slot_bounds (valid : p.Valid) {first : Nat} (lo : 1939 ≤ first)
    (s : Slot) :
    SlotBounds (p.andId first s) (p.andId first s + p.andCount s) (p.atSlot first s) := by
  let x := p.left s.1
  let y := p.right s.2
  have base : 1939 ≤ p.andId first s := lo.trans (Nat.le_add_right _ _)
  unfold atSlot crossings andCount
  cases cross : theta2610SimpleGraph.mustCross (p.left s.1).1 (p.right s.2).1 with
  | false =>
    simp only [cross, Bool.false_eq_true, ↓reduceIte, Bool.false_and, Bool.toNat_false, Nat.add_zero]
    exact ⟨trivial, rfl, rfl, by simp⟩
  | true =>
    have rev := (theta2610SimpleGraph.mustCross_symm y.1 x.1).trans cross
    have l := input_low (p.valid_right valid s.2).ne cross base
    have r := input_low (p.valid_left valid s.1).ne rev base
    simp only [cross, ↓reduceIte, Bool.true_and]
    rw [← input_kind p.r y.1 (p.left s.1), ← input_kind p.r x.1 (p.right s.2)]
    exact single_bounds _ _ ((sign_bound rev).trans_le base) l r

private theorem all_bounds (valid : p.Valid) {first : Nat} (lo : 1939 ≤ first) :
    SlotBounds first (p.sumStart first) (slots.flatMap (p.atSlot first)) := by
  have all := chain slots (by decide) (p.andId first) p.andCount (p.atSlot first)
    (p.slot_bounds valid lo) first (fun _ _ => rfl)
  rw [sumStart, gates, all.count]
  exact all

theorem bounds (valid : p.Valid) {first : Nat} (lo : 1939 ≤ first) :
    EncoderCircuit.Valid first (p.gates first) ∧ first ≤ p.sumStart first ∧
      (∀ c ∈ clauses (p.gates first), ∀ l ∈ c, l.var < p.sumStart first) ∧
      ∀ t ∈ p.terms first, t.below (p.sumStart first) := by
  have all := p.all_bounds valid lo
  have low := D2Geometry.gate_clauses_below all.valid
  rw [all.next] at low
  exact ⟨all.valid, low.1, low.2, all.terms⟩

variable {first : Nat} {b₁ b₂ : Bit}

private theorem bit_bound {u : Bit} {stop : Nat} (h : u.below first) (le : first ≤ stop) :
    u.below stop := by
  cases u
  · trivial
  · exact Nat.lt_of_lt_of_le h le

private theorem rhs_bound (g : Clause) (v : Int) (guard : ∀ l ∈ g, l.var < first)
    (h₁ : b₁.below first) (h₂ : b₂.below first) : ClausesBelow first (rhs g v b₁ b₂) := by
  have hneg {u : Bit} (h : u.below first) : u.neg.below first := by cases u <;> exact h
  have emit_bound {bs : List Bit} (hs : ∀ b ∈ bs, b.below first) :
      ClausesBelow first (emit g bs) := by
    induction bs generalizing g with
    | nil => simpa [ClausesBelow, emit] using guard
    | cons b bs ih =>
      obtain ⟨hb, rest⟩ := List.forall_mem_cons.mp hs
      rcases b with ⟨_ | _⟩ | l
      · exact ih g guard rest
      · exact .nil
      · exact ih _ (List.forall_mem_append.mpr
          ⟨guard, List.forall_mem_singleton.mpr hb⟩) rest
  unfold rhs
  split_ifs
  · exact (emit_bound (by simp [h₁])).append (emit_bound (by simp [hneg h₂]))
  · exact (emit_bound (by simp [hneg h₁])).append (emit_bound (by simp [h₂]))
  · exact (emit_bound (by simp [hneg h₁, h₂])).append (emit_bound (by simp [h₁, hneg h₂]))
  · simpa [ClausesBelow] using guard

private theorem rows_bound {ts : List Term} (ht : ∀ t ∈ ts, t.below first) :
    ∀ row ∈ rows ts, ∀ l ∈ row.1, l.var < first := by
  induction ts with
  | nil => simp [rows]
  | cons t ts ih =>
    obtain ⟨head, tail⟩ := List.forall_mem_cons.mp ht
    have choice : ∀ x ∈ choices t, ∀ l ∈ x.1, l.var < first := by
      rcases t with ⟨_ | u, sign⟩ <;>
        simp [Term.below, choices, Lit.neg] at head ⊢ <;> grind
    intro row hr
    obtain ⟨⟨g, v⟩, mem, rest⟩ := List.mem_flatMap.mp hr
    obtain ⟨⟨h, w⟩, hw, rfl⟩ := List.mem_map.mp rest
    exact List.forall_mem_append.mpr ⟨choice _ mem, ih tail _ hw⟩

private theorem group_bound {ts : List Term} (ht : ∀ t ∈ ts, t.below first)
    {start stop : Nat} (le : first ≤ stop) (last : next start ts ≤ stop) :
    ClausesBelow stop (group start ts) := by
  intro c hc l hl
  obtain ⟨⟨g, v⟩, row, rfl⟩ := List.mem_map.mp hc
  rcases List.mem_append.mp hl with guard | fresh
  · exact (rows_bound ht _ row l guard).trans_le le
  · obtain rfl := List.mem_singleton.mp fresh
    have hv : v ∈ candidates ts := by
      rw [candidates, List.mem_mergeSort, List.mem_eraseDups]
      exact List.mem_map.mpr ⟨_, row, rfl⟩
    exact (index_bounds start hv).2.trans_le last

private theorem grouped_bound {xs ys : List Term}
    (hx : ∀ t ∈ xs, t.below first) (hy : ∀ t ∈ ys, t.below first)
    (h₁ : b₁.below first) (h₂ : b₂.below first) :
    ClausesBelow (next (next first xs) ys) (grouped first xs ys b₁ b₂) := by
  have second : next first xs ≤ next (next first xs) ys := Nat.le_add_right _ _
  have le : first ≤ next (next first xs) ys := (Nat.le_add_right _ _).trans second
  refine ClausesBelow.append
    ((group_bound hx le second).append (group_bound hy le le_rfl)) ?_
  intro c hc
  obtain ⟨u, hu, rest⟩ := List.mem_flatMap.mp hc
  obtain ⟨v, hv, mem⟩ := List.mem_flatMap.mp rest
  have a := (index_bounds first hu).2.trans_le second
  have b := (index_bounds (next first xs) hv).2
  exact rhs_bound _ _ (by simp [a,b]) (bit_bound h₁ le) (bit_bound h₂ le) _ mem

/-- The grouped sum allocates two consecutive ranges, one for each
half of the list. Short sums allocate neither range. -/
theorem body_below (valid : p.Valid) (lo : 1939 ≤ first)
    (h₁ : b₁.below first) (h₂ : b₂.below first) :
    first ≤ p.after first ∧ ClausesBelow (p.after first) (p.body first b₁ b₂) := by
  obtain ⟨_, start, gates, terms⟩ := p.bounds valid lo
  have le : p.sumStart first ≤ p.after first := by
    simp only [after]
    split
    · exact le_rfl
    · exact (Nat.le_add_right _ _).trans (Nat.le_add_right _ _)
  refine ⟨start.trans le, ClausesBelow.append
    (fun c hc l hl => (gates c hc l hl).trans_le le) ?_⟩
  have u := bit_bound h₁ start
  have v := bit_bound h₂ start
  simp only [after, encode]
  split
  · exact D2Geometry.direct_below (by simp) terms u v
  · exact grouped_bound (fun t ht => terms t (List.mem_of_mem_take ht))
      (fun t ht => terms t (List.mem_of_mem_drop ht)) u v

end Db666.KCompare.PairInput

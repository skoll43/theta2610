import KPairSyntax

/-!
# K2. Soundness of a comparison lookup

The cache stores IDs of canonical comparisons. A query in either order
uses the same clauses. Comparisons that simplify to constants or primary
literals need no entry and leave the cursor unchanged.
-/

namespace Db666.KCompare

open Theta2610Encoder KSignedSum

structure PortState.Sound (st : PortState) (mirror : Bool) (r : Edge) (pat : Pattern)
    (fn : Assign) : Prop where
  base : 1939 ≤ st.next
  keep : Agrees 1939 (primaryAssign pat) fn
  cached : ∀ p q, Valid r p → Valid r q → p ≠ q → Needs mirror r p q →
    ∀ i, st.cache (key p q) = some i →
      i < st.next ∧ (prec mirror r p q i).2.eval fn = true

variable {n m : Nat} {fn g : Assign} {cs : CNF} {s : KPortOrder.Signal}

theorem SignalBelow.mono (h : SignalBelow n s) (le : n ≤ m) : SignalBelow m s := by
  cases s with
  | inl => trivial
  | inr => exact Nat.lt_of_lt_of_le h le

theorem ClausesBelow.mono (h : ClausesBelow n cs) (le : n ≤ m) : ClausesBelow m cs :=
  fun c hc l hl => Nat.lt_of_lt_of_le (h c hc l hl) le

theorem SignalBelow.congr (h : SignalBelow n s) (same : Agrees n fn g) :
    KPortOrder.eval g s = KPortOrder.eval fn s := by
  cases s with
  | inl => rfl
  | inr l => rw [KPortOrder.eval, KPortOrder.eval, Lit.eval, Lit.eval, same l.var h]

theorem ClausesBelow.congr (h : ClausesBelow n cs) (same : Agrees n fn g) :
    cs.eval g = cs.eval fn :=
  EncoderCircuit.cnf_eval_congr _ _ _ fun c hc l hl => same l.var (h c hc l hl)

namespace PortState.Sound

variable {st : PortState} {mirror : Bool} {r : Edge} {pat : Pattern}
variable (h : st.Sound mirror r pat fn)
include h

theorem lift (le : st.next ≤ n) (same : Agrees st.next fn g) :
    ({st with next := n} : PortState).Sound mirror r pat g := by
  refine ⟨h.base.trans le, fun i hi =>
    (same i (Nat.lt_of_lt_of_le hi h.base)).trans (h.keep i hi), ?_⟩
  intro p q hp hq ne need i found
  obtain ⟨lt, sat⟩ := h.cached p q hp hq ne need i found
  have bound := (prec_below mirror r p q i h.base (fun _ => lt)).2
  exact ⟨Nat.lt_of_lt_of_le lt le, (bound.congr same).trans sat⟩

variable {p q : Label}

/-- A new entry uses the next free ID and the canonical order of the
labels, independently of the order of the query that requested it. -/
private theorem allocate (hp : Valid r p) (hq : Valid r q) (ne : p ≠ q)
    (gate : (prec mirror r p q st.next).2 ≠ []) :
    let st' : PortState := ⟨st.next + 1,
      fun j => if j = key p q then some st.next else st.cache j⟩
    ∃ g : Assign, Agrees st.next fn g ∧ st'.Sound mirror r pat g ∧
      (prec mirror r p q st.next).2.eval g = true := by
  intro st'
  let a := (key p q).1
  let b := (key p q).2
  have valid : Valid r a ∧ Valid r b ∧ a ≠ b := by
    unfold a b key
    split
    · exact ⟨hq, hp, ne.symm⟩
    · exact ⟨hp, hq, ne⟩
  let value := KPortOrder.before (port mirror r pat a) (port mirror r pat b)
  let g := Function.update fn st.next value
  have same : Agrees st.next fn g := fun i hi => Function.update_of_ne hi.ne _ _
  have raised := h.lift (Nat.le_succ st.next) same
  have sat : (prec mirror r p q st.next).2.eval g = true := by
    rw [prec_clauses] at gate ⊢
    apply (canonical_iff mirror st.next raised.keep valid.1 valid.2.1 valid.2.2).mpr
    rw [canonical_gate _ _ _ _ _ gate]
    simp [KPortOrder.eval, Lit.eval, g, value]
  refine ⟨g, same, ⟨raised.base, raised.keep, ?_⟩, sat⟩
  intro x y hx hy xy need i found
  change (if key x y = key p q then some st.next else st.cache (key x y)) = some i at found
  split at found
  · rename_i eq
    obtain rfl := Option.some.inj found
    refine ⟨Nat.lt_succ_self _, ?_⟩
    rw [prec_clauses, eq, ← prec_clauses]
    exact sat
  · exact raised.cached x y hx hy xy need i found

theorem ask (hp : Valid r p) (hq : Valid r q) (ne : p ≠ q) :
    let z := st.ask mirror r p q
    ∃ g : Assign, Agrees st.next fn g ∧ z.state.Sound mirror r pat g ∧
      z.cnf.eval g = true ∧ st.next ≤ z.state.next ∧ ClausesBelow z.state.next z.cnf ∧
      SignalBelow z.state.next z.out ∧ KPortOrder.eval g z.out =
        KPortOrder.before (port mirror r pat p) (port mirror r pat q) := by
  unfold PortState.ask
  dsimp only
  cases entry : st.cache (key p q) with
  | some i =>
    have found := fun need => h.cached p q hp hq ne need i entry
    have bound := (prec_below mirror r p q i h.base (fun need => (found need).1)).1
    refine ⟨fn, fun _ _ => rfl, h, rfl, le_rfl, ClausesBelow.nil, bound,
      (prec_iff mirror i h.keep hp hq ne).mp ?_⟩
    by_cases gate : (prec mirror r p q i).2 = []
    · rw [gate]
      rfl
    · exact (found ((needs_iff ..).mpr ((prec_ne ..).mp gate))).2
  | none =>
    dsimp only
    split
    · rename_i empty
      have gate := List.isEmpty_iff.mp empty
      have no : ¬Needs mirror r p q := fun need =>
        (prec_ne mirror r p q st.next).mpr ((needs_iff ..).mp need) gate
      have bound := (prec_below mirror r p q st.next h.base (fun need => (no need).elim)).1
      refine ⟨fn, fun _ _ => rfl, h, rfl, le_rfl, ClausesBelow.nil, bound,
        (prec_iff mirror st.next h.keep hp hq ne).mp ?_⟩
      rw [gate]
      rfl
    · rename_i nonempty
      obtain ⟨g, same, raised, sat⟩ := h.allocate hp hq ne (mt List.isEmpty_iff.mpr nonempty)
      have bound := prec_below mirror r p q st.next raised.base (fun _ => Nat.lt_succ_self _)
      exact ⟨g, same, raised, sat, Nat.le_succ _, bound.2, bound.1,
        (prec_iff mirror st.next raised.keep hp hq ne).mp sat⟩

end PortState.Sound

end Db666.KCompare

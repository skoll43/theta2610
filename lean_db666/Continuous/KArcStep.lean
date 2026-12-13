import KAsk

/-!
# K2. Extending the assignment for an open boundary arc

The cache supplies comparisons in the order PQ, QX, XP. After constant
folding the remaining XOR chain uses zero, one, or two fresh variables.
All earlier outputs and definitions remain valid at the new cursor.
-/

namespace Db666.KCompare

open Theta2610Encoder KSignedSum
open KPortOrder (Signal collect collect_length arcGates applyParity inArc inArc_extend)

variable {n m : Nat} {s : Signal}

theorem keep_next {f g h : Assign} (a : Agrees n f g) (le : n ≤ m) (b : Agrees m g h) :
    Agrees n f h :=
  fun i hi => (b i (hi.trans_le le)).trans (a i hi)

theorem SignalBelow.bit (h : SignalBelow n s) : (asBit s).below n := by
  cases s <;> exact h

theorem asBit_eval (s : Signal) (fn : Assign) : (asBit s).eval fn = KPortOrder.eval fn s := by
  cases s <;> rfl

private theorem SignalBelow.earlier (h : SignalBelow n s) : KPortOrder.Earlier n s := by
  cases s <;> exact h

private theorem parity_bound (b : Bool) {l : Lit} (h : l.var < n) :
    SignalBelow n (applyParity b l) := by
  cases b <;> exact h

private theorem xor_bound {x y z : Lit} (hx : x.var < n) (hy : y.var < n) (hz : z.var < n) :
    ClausesBelow n (tseitinXor2 x y z) := by
  simp [ClausesBelow, tseitinXor2, Lit.neg, hx, hy, hz]

private theorem gate_bounds (target : Bool) (ls : List Lit) (len : ls.length ≤ 3)
    (fresh : ∀ l ∈ ls, l.var < n) :
    let next := n + (ls.length - 1)
    SignalBelow next (arcGates n target ls len).1 ∧
      ClausesBelow next (arcGates n target ls len).2 := by
  match ls with
  | [] => exact ⟨trivial, ClausesBelow.nil⟩
  | [u] => exact ⟨parity_bound target (fresh u (by simp)), ClausesBelow.nil⟩
  | [u, v] =>
    have lt : (⟨n, true⟩ : Lit).var < n + 1 := Nat.lt_succ_self _
    exact ⟨parity_bound target lt, xor_bound (Nat.lt_succ_of_lt (fresh u (by simp)))
      (Nat.lt_succ_of_lt (fresh v (by simp))) lt⟩
  | [u, v, w] =>
    have one : (⟨n, true⟩ : Lit).var < n + 2 := Nat.lt_succ_of_lt (Nat.lt_succ_self _)
    have two : (⟨n+1, true⟩ : Lit).var < n + 2 := Nat.lt_succ_self _
    have bound (l : Lit) (hl : l ∈ [u, v, w]) : l.var < n + 2 :=
      (fresh l hl).trans_le (Nat.le_add_right ..)
    exact ⟨parity_bound target two,
      (xor_bound (bound u (by simp)) (bound v (by simp)) one).append
        (xor_bound one (bound w (by simp)) two)⟩
  | _ :: _ :: _ :: _ :: _ =>
    simp only [List.length_cons] at len
    omega

theorem inArc_below {a b c : Signal}
    (ha : SignalBelow n a) (hb : SignalBelow n b) (hc : SignalBelow n c) :
    let next := n + ((collect a b c).2.length - 1)
    SignalBelow next (inArc n a b c).1 ∧ ClausesBelow next (inArc n a b c).2 :=
  gate_bounds _ _ (collect_length a b c) (collect_below ha hb hc)

namespace PortState.Sound

variable {st : PortState} {mirror : Bool} {r : Edge} {pat : Pattern} {fn : Assign}

/-- Every valid ordered triple admits an extension reading the open clockwise
arc from P to Q at X. Cache hits and constant comparisons use the same proof. -/
theorem arc (h : st.Sound mirror r pat fn) {x p q : Label}
    (hx : Valid r x) (hp : Valid r p) (hq : Valid r q)
    (pq : p ≠ q) (qx : q ≠ x) (xp : x ≠ p) :
    let z := st.arc mirror r x p q
    ∃ g : Assign, Agrees st.next fn g ∧ z.state.Sound mirror r pat g ∧
      z.cnf.eval g = true ∧ st.next ≤ z.state.next ∧
      ClausesBelow z.state.next z.cnf ∧ SignalBelow z.state.next z.out ∧
      KPortOrder.eval g z.out = cwStrictBetween 72 (port mirror r pat p).slot.val
        (port mirror r pat x).slot.val (port mirror r pat q).slot.val := by
  let a := st.ask mirror r p q
  let b := a.state.ask mirror r q x
  let c := b.state.ask mirror r x p
  let next := c.state.next + ((collect a.out b.out c.out).2.length - 1)
  obtain ⟨fa, ka, sa, ca, na, ba, la, ra⟩ := h.ask hp hq pq
  obtain ⟨fb, kb, sb, cb, nb, bb, lb, rb⟩ := sa.ask hq hx qx
  obtain ⟨fc, kc, sc, cc, nc, bc, lc, rc⟩ := sb.ask hx hp xp
  have ac : a.state.next ≤ c.state.next := nb.trans nc
  have keep : Agrees a.state.next fa fc := keep_next kb nb kc
  have start : Agrees st.next fn fc := keep_next ka na keep
  have aLow : SignalBelow c.state.next a.out := la.mono ac
  have bLow : SignalBelow c.state.next b.out := lb.mono nc
  have small : ClausesBelow c.state.next (a.cnf ++ b.cnf ++ c.cnf) :=
    ((ba.mono ac).append (bb.mono nc)).append bc
  have sat : (a.cnf ++ b.cnf ++ c.cnf).eval fc = true :=
    (append_iff ..).mpr ⟨(append_iff ..).mpr
      ⟨(ba.congr keep).trans ca, (bb.congr kc).trans cb⟩, cc⟩
  obtain ⟨g, kd, cd, read⟩ := inArc_extend
    (port mirror r pat p) (port mirror r pat x) (port mirror r pat q)
    (mt (port_injective mirror r pat hp hq) pq)
    (mt (port_injective mirror r pat hq hx) qx)
    (mt (port_injective mirror r pat hx hp) xp)
    fc c.state.next a.out b.out c.out ((la.congr keep).trans ra)
    ((lb.congr kc).trans rb) rc aLow.earlier bLow.earlier lc.earlier
  have before : st.next ≤ c.state.next := na.trans ac
  have le : c.state.next ≤ next := Nat.le_add_right ..
  obtain ⟨out, gates⟩ := inArc_below aLow bLow lc
  exact ⟨g, keep_next start before kd, sc.lift le kd,
    (append_iff ..).mpr ⟨(small.congr kd).trans sat, cd⟩, before.trans le,
    (small.mono le).append gates, out, read⟩

end PortState.Sound

end Db666.KCompare

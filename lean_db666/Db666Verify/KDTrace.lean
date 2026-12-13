import Db666Verify.KGroupedSum
import Db666Verify.KStar
import Db666Verify.D2Intervals

/-!
Compose the finite K and chord-only D2 encoder in emission order. Definitions
write their outputs, so only the star parities and signed intersection
equations need semantic justification. The trace can be checked for allocation
errors independently of any drawing. A first ID denotes the next free variable.
-/

namespace Db666.KDTrace

open KSignedSum

inductive Step where
  | gate (kind : EncoderCircuit.GateKind) (x y : Lit)
  | prec (x y ord : Lit)
  | interval (side : D2Intervals.Side) (x y ord : Lit)
  | star (ac cb ba : KPortOrder.Signal)
  | balance (ts : List Term) (b₁ b₂ : Bit)

def Step.after (first : Nat) : Step → Nat
  | .star .. => first
  | .balance ts .. =>
    if ts.length ≤ 2 then first else next (next first (ts.take 2)) (ts.drop 2)
  | _ => first + 1

def Step.clauses (first : Nat) : Step → CNF
  | .gate k x y => EncoderCircuit.gateClauses ⟨k, x, y, first⟩
  | .prec x y o => KPortOrder.bankCNF x y o ⟨first, true⟩
  | .interval s x y o => D2Intervals.bankCNF s x y o ⟨first, true⟩
  | .star ac cb ba => KStar.triple ac cb ba
  | .balance ts x y => encode first ts x y

private def write (a : Assign) (i : Nat) (value : Bool) : Assign :=
  fun j => if j = i then value else a j

def Step.assign (first : Nat) (a : Assign) : Step → Assign
  | .gate k x y => EncoderCircuit.execute ⟨k, x, y, first⟩ a
  | .prec x y o => write a first (KPortOrder.bankOrder (x.eval a) (y.eval a) (o.eval a))
  | .interval _ x y o => write a first (D2Intervals.bankValue (x.eval a) (y.eval a) (o.eval a))
  | .star .. => a
  | .balance ts .. => extend a first ts

def Step.law (a : Assign) : Step → Prop
  | .star x y z =>
    ((KPortOrder.eval a x != KPortOrder.eval a y) != KPortOrder.eval a z) = true
  | .balance ts x y => total a ts = diff a x y
  | _ => True

private def bitReady (first : Nat) : Bit → Bool
  | .const _ => true
  | .lit x => x.var < first

private def signalReady (first : Nat) : KPortOrder.Signal → Bool
  | .inl _ => true
  | .inr x => x.var < first

private def termReady (first : Nat) (t : Term) : Bool :=
  t.pos.var < first && t.act.all (fun l => l.var < first)

def Step.ready (first : Nat) : Step → Bool
  | .gate _ x y => x.var < first && y.var < first
  | .prec x y o | .interval _ x y o => x.var < first && y.var < first && o.var < first
  | .star x y z => signalReady first x && signalReady first y && signalReady first z
  | .balance ts x y =>
    ts.length ≤ 4 && ts.all (termReady first) && bitReady first x && bitReady first y

def bounded (first : Nat) (f : CNF) : Bool :=
  f.all fun c => c.all fun l => l.var < first

def Step.valid (first : Nat) (s : Step) : Bool :=
  s.ready first && bounded (s.after first) (s.clauses first)

theorem Step.monotone (s : Step) (first : Nat) : first ≤ s.after first := by
  cases s <;> simp [Step.after]
  split <;> simp [next, Nat.add_assoc]

theorem Step.keep (s : Step) (first : Nat) (a : Assign) :
    Agrees first a (s.assign first a) := by
  intro i hi
  cases s with
  | balance ts x y => exact extend_agrees a first ts i hi
  | gate k x y => exact EncoderCircuit.execute_preserves ⟨k, x, y, first⟩ a i hi
  | _ => simp [Step.assign, write, Nat.ne_of_lt hi]

private theorem ready_bit {first : Nat} (x : Bit) (h : bitReady first x = true) :
    x.below first := by
  cases x <;> simp_all [bitReady, Bit.below]

private theorem ready_term {first : Nat} (t : Term) (h : termReady first t = true) :
    t.below first := by
  rcases t with ⟨_|l, p⟩ <;> simp_all [Term.below, termReady]

theorem Step.correct (s : Step) (first : Nat) (a : Assign)
    (h : s.ready first = true) (hl : s.law a) :
    (s.clauses first).eval (s.assign first a) = true := by
  cases s with
  | gate k x y =>
    simp only [ready, Bool.and_eq_true, decide_eq_true_eq] at h
    exact EncoderCircuit.execute_satisfies ⟨k, x, y, first⟩ a h.1 h.2
  | star x y z => exact (KStar.triple_iff ..).mpr hl
  | balance ts x y =>
    simp only [ready, Bool.and_eq_true, List.all_eq_true] at h
    exact encode_complete a first ts x y (fun t ht => ready_term t (h.1.1.2 t ht))
      (ready_bit x h.1.2) (ready_bit y h.2) hl
  | prec x y o | interval _ x y o =>
    simp only [ready, Bool.and_eq_true, decide_eq_true_eq] at h
    first | rw [clauses, KPortOrder.bankCNF_iff] | rw [clauses, D2Intervals.bankCNF_iff]
    simp [assign, write, Lit.eval, Nat.ne_of_lt h.1.1, Nat.ne_of_lt h.1.2, Nat.ne_of_lt h.2]

def valid (first : Nat) : List Step → Bool
  | [] => true
  | s :: ss => s.valid first && valid (s.after first) ss

def laws (first : Nat) (a : Assign) : List Step → Prop
  | [] => True
  | s :: ss => s.law a ∧ laws (s.after first) (s.assign first a) ss

def run (first : Nat) (a : Assign) : List Step → Assign
  | [] => a
  | s :: ss => run (s.after first) (s.assign first a) ss

def emitTrace (first : Nat) : List Step → CNF
  | [] => []
  | s :: ss => s.clauses first ++ emitTrace (s.after first) ss

theorem run_preserves (ss : List Step) (first : Nat) (a : Assign) :
    Agrees first a (run first a ss) := by
  induction ss generalizing first a with
  | nil => exact fun _ _ => rfl
  | cons s ss ih =>
    intro i hi
    exact (ih _ (s.assign first a) i (Nat.lt_of_lt_of_le hi (s.monotone first))).trans
      (s.keep first a i hi)

private theorem preserve {a b : Assign} {first : Nat} {f : CNF}
    (ha : Agrees first a b) (hf : bounded first f = true) : f.eval b = f.eval a := by
  simp only [bounded, List.all_eq_true, decide_eq_true_eq] at hf
  exact EncoderCircuit.cnf_eval_congr b a f (fun c hc l hl => ha _ (hf c hc l hl))

theorem run_satisfies (ss : List Step) (first : Nat) (a : Assign)
    (hv : valid first ss = true) (hl : laws first a ss) :
    (emitTrace first ss).eval (run first a ss) = true := by
  induction ss generalizing first a with
  | nil => rfl
  | cons s ss ih =>
    simp only [valid, Step.valid, Bool.and_eq_true] at hv
    rw [laws] at hl
    rw [emitTrace, run, append_iff]
    refine ⟨?_, ih _ _ hv.2 hl.2⟩
    rw [preserve (run_preserves ss _ (s.assign first a)) hv.1.2]
    exact s.correct first a hv.1.1 hl.1

/-- K-06 and D2-09 for a finite trace of the chord-only encoder. Each
    geometric identity is evaluated before the current auxiliary allocation.
    No model of the emitted K or D2 clauses is an input. -/
theorem extend_prefix (ss : List Step) (first : Nat) (a : Assign) (base : CNF)
    (hv : valid first ss = true) (hl : laws first a ss)
    (hb : bounded first base = true) (hm : base.eval a = true) :
    Agrees first a (run first a ss) ∧
    (base ++ emitTrace first ss).eval (run first a ss) = true := by
  have ha := run_preserves ss first a
  exact ⟨ha, (append_iff ..).mpr ⟨(preserve ha hb).trans hm, run_satisfies ss first a hv hl⟩⟩

#print axioms extend_prefix

end Db666.KDTrace

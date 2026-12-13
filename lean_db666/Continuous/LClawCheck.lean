import LClawRead
import LPack

/-!
# Semantic certificates for the K₁,₃ inputs of the local RUP proofs

A single table of expressions interprets the auxiliary variables in
both claws. A row is justified by a gate or by a guarded equation
selected from the program. Verification checks the expression read by
every input as well as membership of each supplied clause in the
resulting group. No assumption on the producer of this data is needed.
-/

namespace Db666.ThetaT.LBatch.Claw

open K13 KSignedSum EncoderCircuit

abbrev Signals := Nat → E

def extend (sig : Signals) (a : Assign) (s : Sides) (f : Assign) : Assign :=
  fun i => if 63593 ≤ i ∧ i < 83783 then (sig i).eval a s else f i

theorem extend_keep (sig : Signals) (a : Assign) (s : Sides) (f : Assign) :
    Agrees 63593 f (extend sig a s f) :=
  fun _ hi => ite_eq_right (by omega)

private def complement : E → E
  | .input l => .input l.neg
  | .neg e => e
  | e => .neg e

private def normal : E → E
  | .neg x => complement (normal x)
  | e => e

private theorem eval_complement (a : Assign) (s : Sides) (e : E) :
    (complement e).eval a s = !(e.eval a s) := by
  cases e <;> simp [complement, E.eval, lit_eval_neg]

private theorem eval_normal (a : Assign) (s : Sides) (e : E) :
    (normal e).eval a s = e.eval a s := by
  induction e with
  | neg x ih => rw [normal, eval_complement, ih, E.eval]
  | _ => rfl

private def compatible (sig : Signals) (l : Lit) (e : E) : Bool :=
  if l.var < 1939 then normal e == .input l
  else decide (63593 ≤ l.var ∧ l.var < 83783) &&
    (normal e == normal (if l.pol then sig l.var else (sig l.var).neg))

private theorem compatible_eval {sig : Signals} {l : Lit} {e : E}
    {a f : Assign} (s : Sides) (keep : Agrees 1939 a f)
    (h : compatible sig l e = true) :
    l.eval (extend sig a s f) = e.eval a s := by
  rw [← eval_normal a s e]
  unfold compatible at h
  split at h
  · rename_i lo
    rw [beq_iff_eq.mp h, E.eval, Lit.eval, Lit.eval, extend,
      ite_eq_right (by omega), keep _ lo]
  · obtain ⟨bound,eq⟩ := Bool.and_eq_true_iff.mp h
    rw [beq_iff_eq.mp eq, eval_normal, Lit.eval, extend, ite_eq_left (of_decide_eq_true bound)]
    cases l.pol <;> simp [E.eval]

private def resolve : List E → List Lit → E → Lit
  | x :: xs, l :: ls, e => if e == x then l else resolve xs ls e
  | _, _, _ => ⟨0,false⟩

private def verify (sig : Signals) (ins : List E) (ls : List Lit) (rows : ClauseDB)
    (emit : (E → Lit) → CNF) : Bool :=
  let read := resolve ins ls
  ins.all (fun x => compatible sig (read x) x) &&
    rows.all (fun row => (emit read).contains row.2)

private theorem verify_sat {sig : Signals} {ins : List E} {ls : List Lit} {rows : ClauseDB}
    {emit : (E → Lit) → CNF} {a f : Assign} {s : Sides} (keep : Agrees 1939 a f)
    (just : ∀ read : E → Lit, (∀ x ∈ ins, (read x).eval (extend sig a s f) = x.eval a s) →
      (emit read).eval (extend sig a s f) = true)
    (ok : verify sig ins ls rows emit = true) :
    dbEval (extend sig a s f) rows = true := by
  obtain ⟨compat, mem⟩ := Bool.and_eq_true_iff.mp ok
  have sat := just (resolve ins ls) fun x hx =>
    compatible_eval s keep (List.all_eq_true.mp compat x hx)
  apply List.all_eq_true.mpr
  intro r hr
  exact clause_eval_of_mem sat (List.contains_iff_mem.mp (List.all_eq_true.mp mem r hr))

private def gate (v : Nat) (e : E) (read : E → Lit) : CNF :=
  match e with
  | .xor x y => gateClauses ⟨.xorGate, read x, read y, v⟩
  | .conj x y => gateClauses ⟨.andGate, read x, read y, v⟩
  | .bank x y o => KPortOrder.bankCNF (read x) (read y) (read o) ⟨v,true⟩
  | _ => []

private theorem gate_sat {a b : Assign} {s : Sides} {v : Nat} {e : E}
    (val : b v = e.eval a s) (read : E → Lit)
    (hr : ∀ x ∈ e.deps, (read x).eval b = x.eval a s) :
    (gate v e read).eval b = true := by
  cases e with
  | input | neg | side => rfl
  | xor x y | conj x y =>
    rw [gate, gateClauses_iff]
    simp only [E.deps, List.forall_mem_cons] at hr
    simp only [hr.1, hr.2.1, gateValue, val, E.eval]
  | bank x y o =>
    rw [gate, KPortOrder.bankCNF_iff]
    simp only [E.deps, List.forall_mem_cons] at hr
    rw [hr.1, hr.2.1, hr.2.2.1]
    simp [Lit.eval, val, E.eval]

inductive Origin
  | gate (v : Nat)
  | equation (u : Source)

structure Group where
  origin : Origin
  args : List Lit
  rows : ClauseDB

def Group.valid (sig : Signals) (g : Group) : Bool :=
  match g.origin with
  | .gate v => decide (63593 ≤ v ∧ v < 83783) &&
    verify sig (sig v).deps g.args g.rows (gate v (sig v))
  | .equation u =>
    match u.fastRead with
    | none => false
    | some q => verify sig q.inputs g.args g.rows (fun read => q.emit read)

theorem Group.sat {sig : Signals} {g : Group} {a f : Assign} {s : Sides}
    (h : Both a s) (keep : Agrees 1939 a f) (ok : g.valid sig = true) :
    dbEval (extend sig a s f) g.rows = true := by
  unfold valid at ok
  split at ok
  · rename_i v hv
    obtain ⟨lo, checks⟩ := Bool.and_eq_true_iff.mp ok
    apply verify_sat keep _ checks
    apply gate_sat
    exact ite_eq_left (of_decide_eq_true lo)
  · split at ok
    · contradiction
    · rename_i q eq
      refine verify_sat keep ?_ ok
      intro read ready
      exact (q.emit_iff read ready).mpr (Source.holds h ((Source.fastRead_eq _).symm.trans eq))

def valid (sig : Signals) (gs : List Group) : Bool := gs.all (Group.valid sig)

def rows (gs : List Group) : ClauseDB := gs.flatMap Group.rows

theorem sat {sig : Signals} {gs : List Group} {a f : Assign} {s : Sides}
    (h : Both a s) (keep : Agrees 1939 a f) (ok : valid sig gs = true) :
    dbEval (extend sig a s f) (rows gs) = true := by
  apply List.all_eq_true.mpr
  intro r hr
  obtain ⟨g, mem, hg⟩ := List.mem_flatMap.mp hr
  exact List.all_eq_true.mp (Group.sat h keep (List.all_eq_true.mp ok _ mem)) _ hg

end Db666.ThetaT.LBatch.Claw

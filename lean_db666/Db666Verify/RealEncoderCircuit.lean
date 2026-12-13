import Db666Verify.SatGraphBridge

/-!
Constructive auxiliary-variable extension for the actual Python CNFBuilder.

Inputs may be signed literals. Outputs are fresh positive variables, in increasing
order; unused variable IDs may occur between outputs. The AND clauses below use
the Python order `[z,-a,-b]`, which differs from the old library gadget's last
clause. This file proves the exact variant and then reuses the certified gadgets.

No realization, CNF model, or semantic law is assumed for the gate clauses:
`extend` computes their satisfying auxiliary values from any initial assignment.
The theorem does not establish the encoder's geometric/parity constraints.
-/

namespace Db666.EncoderCircuit

inductive GateKind where
  | andGate
  | xorGate
  deriving DecidableEq, Repr

structure Gate where
  kind : GateKind
  left : Lit
  right : Lit
  output : Nat
  deriving DecidableEq, Repr

def gateValue (kind : GateKind) (left right : Bool) : Bool :=
  match kind with
  | .andGate => left && right
  | .xorGate => left != right

def pythonAnd (left right output : Lit) : CNF :=
  [[output.neg, left], [output.neg, right], [output, left.neg, right.neg]]

theorem pythonAnd_eval_eq (a : Assign) (left right output : Lit) :
    (pythonAnd left right output).eval a = (tseitinAnd left right output).eval a := by
  simp only [pythonAnd, tseitinAnd, CNF.eval, Clause.eval, List.all_cons,
    List.all_nil, List.any_cons, List.any_nil, lit_eval_neg,
    Bool.or_false, Bool.and_true]
  cases left.eval a <;> cases right.eval a <;> cases output.eval a <;> rfl

def gateClauses (gate : Gate) : CNF :=
  match gate.kind with
  | .andGate => pythonAnd gate.left gate.right ⟨gate.output, true⟩
  | .xorGate => tseitinXor2 gate.left gate.right ⟨gate.output, true⟩

theorem gateClauses_iff (gate : Gate) (a : Assign) :
    (gateClauses gate).eval a = true ↔
      a gate.output = gateValue gate.kind (gate.left.eval a) (gate.right.eval a) := by
  cases hk : gate.kind with
  | andGate =>
    simp only [gateClauses, hk, pythonAnd_eval_eq, tseitin_and_iff, gateValue]
    simp [Lit.eval]
  | xorGate =>
    simp only [gateClauses, hk, tseitin_xor2_iff, gateValue]
    simp [Lit.eval]

def execute (gate : Gate) (a : Assign) : Assign :=
  fun index => if index = gate.output
    then gateValue gate.kind (gate.left.eval a) (gate.right.eval a)
    else a index

theorem execute_output (gate : Gate) (a : Assign) :
    execute gate a gate.output = gateValue gate.kind (gate.left.eval a) (gate.right.eval a) := by
  simp [execute]

theorem execute_preserves (gate : Gate) (a : Assign) (index : Nat)
    (h : index < gate.output) : execute gate a index = a index := by
  simp [execute, Nat.ne_of_lt h]

theorem execute_satisfies (gate : Gate) (a : Assign)
    (hleft : gate.left.var < gate.output) (hright : gate.right.var < gate.output) :
    (gateClauses gate).eval (execute gate a) = true := by
  apply (gateClauses_iff gate (execute gate a)).mpr
  have hleftEval : gate.left.eval (execute gate a) = gate.left.eval a := by
    unfold Lit.eval
    rw [execute_preserves gate a gate.left.var hleft]
  have hrightEval : gate.right.eval (execute gate a) = gate.right.eval a := by
    unfold Lit.eval
    rw [execute_preserves gate a gate.right.var hright]
  rw [execute_output, hleftEval, hrightEval]

/-- The lower bound is exclusive for variables that must remain unchanged. -/
def Valid (lower : Nat) : List Gate → Prop
  | [] => True
  | gate :: rest => lower ≤ gate.output ∧ gate.left.var < gate.output ∧
      gate.right.var < gate.output ∧ Valid (gate.output + 1) rest

instance instDecidableValid : (lower : Nat) → (gates : List Gate) → Decidable (Valid lower gates)
  | _, [] => isTrue True.intro
  | lower, gate :: rest =>
    haveI := instDecidableValid (gate.output + 1) rest
    inferInstanceAs (Decidable (lower ≤ gate.output ∧ gate.left.var < gate.output ∧
      gate.right.var < gate.output ∧ Valid (gate.output + 1) rest))

def extend : List Gate → Assign → Assign
  | [], a => a
  | gate :: rest, a => extend rest (execute gate a)

def clauses : List Gate → CNF
  | [] => []
  | gate :: rest => gateClauses gate ++ clauses rest

def nextLower (lower : Nat) : List Gate → Nat
  | [] => lower
  | gate :: rest => nextLower (gate.output + 1) rest

theorem valid_append (first second : List Gate) (lower : Nat) :
    Valid lower (first ++ second) ↔
      Valid lower first ∧ Valid (nextLower lower first) second := by
  induction first generalizing lower with
  | nil => simp [Valid, nextLower]
  | cons gate rest ih => simp [Valid, nextLower, ih, and_assoc]

theorem nextLower_append (first second : List Gate) (lower : Nat) :
    nextLower lower (first ++ second) = nextLower (nextLower lower first) second := by
  induction first generalizing lower with
  | nil => rfl
  | cons gate rest ih => exact ih (gate.output + 1)

theorem valid_append_from (first second : List Gate) (lower next : Nat)
    (hfirst : Valid lower first) (hnext : nextLower lower first = next)
    (hsecond : Valid next second) : Valid lower (first ++ second) := by
  apply (valid_append first second lower).mpr
  exact ⟨hfirst, hnext ▸ hsecond⟩

theorem extend_preserves_below (gates : List Gate) (lower : Nat) (a : Assign)
    (hvalid : Valid lower gates) (index : Nat) (hindex : index < lower) :
    extend gates a index = a index := by
  induction gates generalizing lower a with
  | nil => rfl
  | cons gate rest ih =>
    obtain ⟨hlower, _, _, hrest⟩ := hvalid
    change extend rest (execute gate a) index = a index
    rw [ih (gate.output + 1) (execute gate a) hrest (by omega)]
    exact execute_preserves gate a index (by omega)

/-- Every gate clause is true under the computed extension, for any initial assignment. -/
theorem extend_satisfies (gates : List Gate) (lower : Nat) (a : Assign)
    (hvalid : Valid lower gates) : (clauses gates).eval (extend gates a) = true := by
  induction gates generalizing lower a with
  | nil => rfl
  | cons gate rest ih =>
    obtain ⟨_, hleft, hright, hrest⟩ := hvalid
    have hgate : (gateClauses gate).eval (extend rest (execute gate a)) = true := by
      apply (gateClauses_iff gate _).mpr
      have hout := extend_preserves_below rest (gate.output + 1) (execute gate a)
        hrest gate.output (by omega)
      have hleftEq : gate.left.eval (extend rest (execute gate a)) = gate.left.eval a := by
        unfold Lit.eval
        rw [extend_preserves_below rest (gate.output + 1) (execute gate a)
          hrest gate.left.var (by omega), execute_preserves gate a gate.left.var hleft]
      have hrightEq : gate.right.eval (extend rest (execute gate a)) = gate.right.eval a := by
        unfold Lit.eval
        rw [extend_preserves_below rest (gate.output + 1) (execute gate a)
          hrest gate.right.var (by omega), execute_preserves gate a gate.right.var hright]
      rw [hout, execute_output, hleftEq, hrightEq]
    have htail := ih (gate.output + 1) (execute gate a) hrest
    change (gateClauses gate ++ clauses rest).eval (extend rest (execute gate a)) = true
    simp only [CNF.eval, List.all_append, Bool.and_eq_true]
    exact ⟨hgate, htail⟩

theorem clause_eval_congr (a b : Assign) (clause : Clause)
    (hagree : ∀ literal ∈ clause, a literal.var = b literal.var) :
    clause.eval a = clause.eval b := by
  induction clause with
  | nil => rfl
  | cons literal rest ih =>
    change (literal.eval a || Clause.eval a rest) = (literal.eval b || Clause.eval b rest)
    have hhead : literal.eval a = literal.eval b := by
      unfold Lit.eval
      rw [hagree literal (List.mem_cons_self ..)]
    rw [hhead, ih (fun l hl => hagree l (List.mem_cons_of_mem literal hl))]

theorem cnf_eval_congr (a b : Assign) (cnf : CNF)
    (hagree : ∀ clause ∈ cnf, ∀ literal ∈ clause, a literal.var = b literal.var) :
    cnf.eval a = cnf.eval b := by
  induction cnf with
  | nil => rfl
  | cons clause rest ih =>
    change (clause.eval a && CNF.eval a rest) = (clause.eval b && CNF.eval b rest)
    rw [clause_eval_congr a b clause (hagree clause (List.mem_cons_self ..)),
      ih (fun c hc => hagree c (List.mem_cons_of_mem clause hc))]

/-- Existing constraints on primary variables survive extension by the fresh circuit. -/
theorem extend_models_prefix (gates : List Gate) (lower : Nat) (a : Assign)
    (hvalid : Valid lower gates) (base : CNF)
    (hbounded : ∀ clause ∈ base, ∀ literal ∈ clause, literal.var < lower)
    (hprefix : base.eval a = true) :
    (base ++ clauses gates).eval (extend gates a) = true := by
  have hsame : base.eval (extend gates a) = base.eval a :=
    cnf_eval_congr _ _ base (fun c hc l hl =>
      extend_preserves_below gates lower a hvalid l.var (hbounded c hc l hl))
  simp only [CNF.eval, List.all_append, Bool.and_eq_true]
  exact ⟨hsame.trans hprefix, extend_satisfies gates lower a hvalid⟩

theorem extend_models_db (gates : List Gate) (lower : Nat) (a : Assign)
    (hvalid : Valid lower gates) (base : CNF)
    (hbounded : ∀ clause ∈ base, ∀ literal ∈ clause, literal.var < lower)
    (hprefix : base.eval a = true) (startId : Nat) :
    dbEval (extend gates a) (clauseListToDB startId (base ++ clauses gates)) = true := by
  rw [dbEval_clauseListToDB_eq_cnfEval]
  exact extend_models_prefix gates lower a hvalid base hbounded hprefix

end Db666.EncoderCircuit

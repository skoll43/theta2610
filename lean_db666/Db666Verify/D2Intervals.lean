import Db666Verify.D2Chord
import Db666Verify.KPortOrder
import Db666Verify.KSignedSum
import Db666Verify.RealEncoderCircuit

/-!
The two D2 interval tests of `tk_hybrid_probe.py` (D2-04 and D2-05).

We assume the eight stretches of D2-01, the endpoint descriptions of D2-02,
and faithful ranks for each bank and corner. The ranks on banks are along
the oriented path v₁ → u → v₂. The signs and order bits below are values
under a single assignment, so they may share variables.
-/

namespace Db666.D2Intervals

inductive Side where
  | e1
  | e2

/-- A port in one of the two endpoint blocks. `none` denotes a corner, with
rank `cv1` or `cv2`. A bank has the crossing rank and `some t`, where
`true` selects the left (forward) bank. -/
structure Port (n : Nat) where
  kind : Option Bool
  rank : Fin n

variable {n : Nat}

/-- Number the circle from stretch 6, allowing up to n slots per stretch.
Unused slots may be empty. The blocks are 6,7,0 and 2,3,4, separated by
the sectors 1 and 5 at u. In particular, 7 → 0 is inside the first block. -/
def position (side : Side) (p : Port n) : Fin (8 * n) :=
  let i := p.rank.val
  have hi : i < n := p.rank.isLt
  match side, p.kind with
  | .e1, some false => ⟨n - 1 - i, by omega⟩
  | .e1, none       => ⟨n + i, by omega⟩
  | .e1, some true  => ⟨2 * n + i, by omega⟩
  | .e2, some true  => ⟨4 * n + i, by omega⟩
  | .e2, none       => ⟨5 * n + i, by omega⟩
  | .e2, some false => ⟨7 * n - 1 - i, by omega⟩

theorem first_before_second (x₁ x₂ : Port n) :
    (position .e1 x₁).val < (position .e2 x₂).val := by
  rcases x₁ with ⟨_ | (_ | _), i⟩ <;> rcases x₂ with ⟨_ | (_ | _), j⟩ <;>
    simp only [position] <;> omega

/-- Independent geometric test, using the disk's strict cyclic order. -/
def inArc (x₁ x₂ : Port n) (s : Side) (q : Port n) : Bool :=
  cwStrictBetween (8 * n) (position .e1 x₁).val (position s q).val (position .e2 x₂).val

def endpoint (x₁ x₂ : Port n) : Side → Port n
  | .e1 => x₁
  | .e2 => x₂

/-- At e₁ compare the endpoint with the query. At e₂ compare the query
with the endpoint. This also fixes the order of arguments to `ord_along`. -/
def ordered (s : Side) (i j : Nat) : Bool :=
  match s with
  | .e1 => decide (i < j)
  | .e2 => decide (j < i)

theorem inArc_eq_ordered (x₁ x₂ : Port n) (s : Side) (q : Port n) :
    inArc x₁ x₂ s q =
      ordered s (position s (endpoint x₁ x₂ s)).val (position s q).val := by
  unfold inArc
  rw [KPortOrder.cwStrictBetween_of_lt _ (position s q) _ (first_before_second x₁ x₂)]
  cases s
  · simp [endpoint, ordered, first_before_second q x₂]
    rfl
  · simp [endpoint, ordered, first_before_second x₁ q]
    rfl

/-- The six clauses in source order. a is the endpoint's bank bit, b the
query's. The order literal o uses (f,g) on e₁ and (g,f) on e₂. -/
def bankCNF (s : Side) (a b o z : Lit) : CNF :=
  match s with
  | .e1 =>
    [ [a.neg, b, z.neg], [a, b.neg, z],
      [a.neg, b.neg, o.neg, z], [a.neg, b.neg, o, z.neg],
      [a, b, o, z], [a, b, o.neg, z.neg] ]
  | .e2 =>
    [ [b.neg, a, z], [b, a.neg, z.neg],
      [b.neg, a.neg, o.neg, z], [b.neg, a.neg, o, z.neg],
      [b, a, o, z], [b, a, o.neg, z.neg] ]

def bankValue (a b o : Bool) : Bool :=
  (!a && b) || (a && b && o) || (!a && !b && !o)

theorem bankCNF_iff (s : Side) (fn : Assign) (a b o z : Lit) :
    (bankCNF s a b o z).eval fn = true ↔
      z.eval fn = bankValue (a.eval fn) (b.eval fn) (o.eval fn) := by
  cases s <;> simp only [bankCNF, CNF.eval, Clause.eval, List.all_cons,
    List.all_nil, List.any_cons, List.any_nil, lit_eval_neg]
  all_goals
    cases a.eval fn <;> cases b.eval fn <;> cases o.eval fn <;> cases z.eval fn <;> decide

/-- A fresh output extends any model of the previous clauses, preserving
every variable other than z. Input literals may have either polarity. -/
theorem extend_bankCNF (s : Side) (fn : Assign) (base : CNF) (a b o : Lit) (z : Nat)
    (ha : a.var ≠ z) (hb : b.var ≠ z) (ho : o.var ≠ z)
    (fresh : ∀ c ∈ base, ∀ l ∈ c, l.var ≠ z) (hbase : base.eval fn = true) :
    ∃ fn' : Assign, (∀ i, i ≠ z → fn' i = fn i) ∧
      (base ++ bankCNF s a b o ⟨z, true⟩).eval fn' = true := by
  let fn' : Assign := fun i =>
    if i = z then bankValue (a.eval fn) (b.eval fn) (o.eval fn) else fn i
  have keep (i : Nat) (h : i ≠ z) : fn' i = fn i := by simp [fn', h]
  have prev := EncoderCircuit.cnf_eval_congr fn' fn base
    (fun c hc l hl => keep l.var (fresh c hc l hl))
  refine ⟨fn', keep, ?_⟩
  simp only [CNF.eval, List.all_append, Bool.and_eq_true]
  refine ⟨prev.trans hbase, (bankCNF_iff s fn' a b o ⟨z, true⟩).mpr ?_⟩
  simp [Lit.eval, fn', ha, hb, ho]

/-- `same` is the test g == f. Only the two-bank case needs a restriction.
For distinct edges, general position supplies distinct crossing ranks.
For the same edge, the caller must supply opposite ports of one crossing. -/
def ValidBanks (same : Bool) (x q : Port n) : Prop :=
  match x.kind, q.kind with
  | some a, some b =>
    if same then x.rank = q.rank ∧ a ≠ b else x.rank ≠ q.rank
  | _, _ => True

/-- Literal, constant or value for the fresh variable returned by
`in_arc_e1_pt` or `in_arc_e2_pt`. -/
def value (s : Side) (same : Bool) (x q : Port n) : Bool :=
  let o := ordered s x.rank.val q.rank.val
  match x.kind, q.kind with
  | none, none => o
  | none, some b => b
  | some a, none => !a
  | some a, some b => if same then !a else bankValue a b o

/-- Reusing a cached output with the same key preserves its meaning. -/
theorem output_unique {s : Side} {fn : Assign} {a b o z z' : Lit}
    (h : (bankCNF s a b o z).eval fn = true) (h' : (bankCNF s a b o z').eval fn = true) :
    z.eval fn = z'.eval fn := by
  rw [bankCNF_iff] at h h'
  exact h.trans h'.symm

theorem value_eq_ordered (s : Side) (same : Bool) (x q : Port n)
    (h : ValidBanks same x q) :
    value s same x q = ordered s (position s x).val (position s q).val := by
  apply Bool.eq_iff_iff.mpr
  rcases x with ⟨_ | (_ | _), i⟩ <;> rcases q with ⟨_ | (_ | _), j⟩ <;>
    cases s <;> cases same <;>
    simp [ValidBanks, value, bankValue, position, ordered] at h ⊢ <;> grind

/-- All branches, including mixed corner/bank and same-edge shortcuts. -/
theorem value_eq_inArc (x₁ x₂ : Port n) (s : Side) (same : Bool) (q : Port n)
    (h : ValidBanks same (endpoint x₁ x₂ s) q) :
    value s same (endpoint x₁ x₂ s) q = inArc x₁ x₂ s q := by
  rw [value_eq_ordered s same _ _ h, inArc_eq_ordered]

/-- Completeness and soundness for the branch allocating an output.
The hypotheses specify the endpoints, distinct ranks and `ord_along`. -/
theorem bankCNF_iff_inArc (fn : Assign) (s : Side) (a b o z : Lit)
    (x₁ x₂ : Port n) (i j : Fin n)
    (hx : endpoint x₁ x₂ s = ⟨some (a.eval fn), i⟩)
    (hne : i ≠ j) (ho : o.eval fn = ordered s i.val j.val) :
    (bankCNF s a b o z).eval fn = true ↔
      z.eval fn = inArc x₁ x₂ s ⟨some (b.eval fn), j⟩ := by
  have valid : ValidBanks false (endpoint x₁ x₂ s) ⟨some (b.eval fn), j⟩ := by
    rw [hx]
    exact hne
  rw [bankCNF_iff, ho, ← value_eq_inArc x₁ x₂ s false _ valid, hx]
  rfl

/-- The symbolic return value used by the signed equations and the CNF
to add on a cache miss. Absent literals are corners. The arguments
o and z are only read for distinct edges on banks. -/
def query (s : Side) (same : Bool) (i j : Fin n) (a b : Option Lit) (o z : Lit) :
    KSignedSum.Bit × CNF :=
  match a, b with
  | none, none => (.const (ordered s i.val j.val), [])
  | none, some t => (.lit t, [])
  | some t, none => (.lit t.neg, [])
  | some t, some u =>
    if same then (.lit t.neg, []) else (.lit z, bankCNF s t u o z)

/-- The symbolic query characterizes membership for all branches. The
order literal needs to be faithful only when the source actually reads it. -/
theorem query_iff_inArc (fn : Assign) (s : Side) (same : Bool) (i j : Fin n)
    (a b : Option Lit) (o z : Lit) (x₁ x₂ : Port n)
    (hx : endpoint x₁ x₂ s = ⟨a.map (Lit.eval fn), i⟩)
    (valid : ValidBanks same (endpoint x₁ x₂ s) ⟨b.map (Lit.eval fn), j⟩)
    (ho : a.isSome → b.isSome → same = false → o.eval fn = ordered s i.val j.val) :
    let result := query s same i j a b o z
    result.2.eval fn = true ↔
      result.1.eval fn = inArc x₁ x₂ s ⟨b.map (Lit.eval fn), j⟩ := by
  have noClauses : CNF.eval fn [] = true := rfl
  dsimp only
  rw [← value_eq_inArc x₁ x₂ s same _ valid, hx]
  cases a <;> cases b <;> cases same <;>
    simp [query, value, KSignedSum.Bit.eval, noClauses, lit_eval_neg, bankCNF_iff] at ho ⊢
  rw [ho]

/-! ## Chord-leg calls with g = f

The base z is outside the cut path. An edge meeting v₂ calls e₁, one
meeting v₁ calls e₂, and a middle chord calls both, with opposite guards.
The variable `atHead` is the test z == h(f). The sign is s₁ or s₂ for
the side being queried. In the middle case o is the common order o_f = o_g.
-/

inductive Leg where
  | incident
  | mid (o : Bool)

def endpointBank (s : Side) (leg : Leg) (atHead sign : Bool) : Bool :=
  match leg with
  | .incident => if atHead then sign else !sign
  | .mid o =>
    match s with
    | .e1 => o ^^ sign
    | .e2 => !(o ^^ sign)

/-- When the queried edge is the chord edge, an incident mode meets the
*other* endpoint of the cut. In middle mode the order comes from the
actual two encounters on the chord edge. -/
def legOfCut (s : Side) (atHead : Bool) (c : D2Chord.Cut) : Option Leg :=
  match s, atHead, c.mode with
  | .e1, false, .v2Head | .e1, true, .v2Tail
  | .e2, false, .v1Head | .e2, true, .v1Tail => some .incident
  | _, _, .mid => some (.mid (decide (c.j1.pos < c.j2.pos)))
  | _, _, _ => none

/-- The shortcut's bank bit agrees with the endpoints of the geometric
gap in D2-02 for all four incident cases and both orders of a middle chord. -/
theorem endpointBank_eq_gap (c : D2Chord.Cut) (s : Side) (leg : Leg)
    (atHead s₁ s₂ : Bool) (h : legOfCut s atHead c = some leg) :
    let ports := c.gapFields s₁ s₂
    match s with
    | .e1 => ports.t1 = some (endpointBank s leg atHead s₁)
    | .e2 => ports.t2 = some (endpointBank s leg atHead s₂) := by
  rw [← D2Chord.chords_correct]
  cases hm : c.mode <;> cases s <;> cases atHead <;>
    simp [legOfCut, hm] at h <;> subst leg <;> rfl

def queryBank (atHead sign : Bool) : Bool := if atHead then !sign else sign

/-- The literal prefixed to the consuming equation. The empty guard
has disjunction false. -/
def guardBit (s : Side) (leg : Leg) (atHead : Bool) : Bool :=
  match leg with
  | .incident => false
  | .mid o =>
    match s with
    | .e1 => if atHead then o else !o
    | .e2 => if atHead then !o else o

theorem active_opposite (s : Side) (leg : Leg) (atHead sign : Bool)
    (active : guardBit s leg atHead = false) :
    queryBank atHead sign = !(endpointBank s leg atHead sign) := by
  rcases leg with _ | (_ | _) <;> cases s <;> cases atHead <;> cases sign <;>
    first | rfl | contradiction

theorem active_valid (s : Side) (leg : Leg) (atHead sign : Bool) (i : Fin n)
    (active : guardBit s leg atHead = false) :
    ValidBanks true ⟨some (endpointBank s leg atHead sign), i⟩
      ⟨some (queryBank atHead sign), i⟩ := by
  rw [active_opposite s leg atHead sign active]
  simp [ValidBanks]

/-- A guarded consumer may read the geometric bit in place of the shortcut.
The guard only disables the consumer. It makes no assertion about any
separate auxiliary definitions prepared by the caller. -/
theorem guarded_same_edge (x₁ x₂ : Port n) (s : Side) (leg : Leg) (atHead sign : Bool)
    (i : Fin n) (hx : endpoint x₁ x₂ s = ⟨some (endpointBank s leg atHead sign), i⟩)
    (consumer : Bool → Bool) :
    let q : Port n := ⟨some (queryBank atHead sign), i⟩
    (guardBit s leg atHead || consumer (!(endpointBank s leg atHead sign))) =
    (guardBit s leg atHead || consumer (inArc x₁ x₂ s q)) := by
  dsimp only
  cases hg : guardBit s leg atHead with
  | true => rfl
  | false =>
    rw [inArc_eq_ordered, hx, ← value_eq_ordered s true _ _ (active_valid s leg atHead sign i hg)]
    rfl

end Db666.D2Intervals

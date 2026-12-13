import Db666Verify.DiskTopology
import Db666Verify.SatEncodingSoundness

/-!
K-01 and K-02 of the v3.8 K/D2 checkpoint. The input data are crossing ranks,
signed bank literals and corner indices in reverse rotation order, as used by
`TKEncoder._encode_cut` in `tk_db666_proto.py`. Corner germs have individual
slots, even when several legs abut the same endpoint of the cut.
-/

namespace Db666.KPortOrder

/-! ## Linear and cyclic order on a finite boundary -/

private theorem dist_eq {L : Nat} (p x : Fin L) :
    cwDist L p.val x.val =
      if p.val ≤ x.val then x.val - p.val else x.val + L - p.val := by
  unfold cwDist
  split
  · rw [show x.val + L - p.val = x.val - p.val + L by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  · exact Nat.mod_eq_of_lt (by omega)

theorem cwStrictBetween_of_lt {L : Nat} (p x q : Fin L) (hpq : p.val < q.val) :
    cwStrictBetween L p.val x.val q.val = decide (p.val < x.val ∧ x.val < q.val) := by
  simp only [cwStrictBetween, dist_eq p x, dist_eq p q]
  grind

/-- The three calls used by `in_arc(X, P, Q)`, in the order used by the encoder. -/
theorem cwStrictBetween_xor {L : Nat} (p x q : Fin L)
    (hpq : p ≠ q) (hqx : q ≠ x) (hxp : x ≠ p) :
    cwStrictBetween L p.val x.val q.val =
      ((decide (p.val < q.val) != decide (q.val < x.val)) != decide (x.val < p.val)) := by
  simp only [cwStrictBetween, dist_eq p x, dist_eq p q]
  grind

/-! ## Constants and signed literals -/

abbrev Signal := Bool ⊕ Lit

def eval (fn : Assign) : Signal → Bool
  | .inl b => b
  | .inr l => l.eval fn

def flip : Signal → Signal
  | .inl b => .inl (!b)
  | .inr l => .inr l.neg

theorem eval_flip (fn : Assign) (s : Signal) : eval fn (flip s) = !eval fn s := by
  cases s <;> simp [flip, eval, lit_eval_neg]

/-- Fold constants into the target parity and preserve the order of all literals. -/
def peel : Signal → Bool × List Lit → Bool × List Lit
  | .inl b, (p, ls) => (p != b, ls)
  | .inr l, (p, ls) => (p, l :: ls)

def collect (a b c : Signal) : Bool × List Lit :=
  peel a (peel b (peel c (true, [])))

theorem collect_length (a b c : Signal) : (collect a b c).2.length ≤ 3 := by
  cases a <;> cases b <;> cases c <;> simp [collect, peel]

theorem collect_iff (fn : Assign) (a b c : Signal) :
    listXorEval fn (collect a b c).2 = (collect a b c).1 ↔
      ((eval fn a != eval fn b) != eval fn c) = true := by
  cases a <;> cases b <;> cases c <;>
    simp only [collect, peel, listXorEval, List.foldl_cons, List.foldl_nil, eval]
  all_goals
    rename_i u v w
    first | cases Lit.eval fn u | cases u
    all_goals first | cases Lit.eval fn v | cases v
    all_goals first | cases Lit.eval fn w | cases w
    all_goals decide

/-! ## K-01. Linear precedence in the four stretches -/

/-- Zero-based position of germ `i` when walking backwards in the local
rotation of degree `d+1`, starting immediately before the cut edge `r`. -/
def cornerRank {d : Nat} (r i : Fin (d+1)) (h : i ≠ r) : Fin d :=
  ⟨cwDist (d+1) i.val r.val - 1, by rw [dist_eq i r]; split <;> omega⟩

/-- The Python subscript `(idx - step) % k` for `step = pos + 1`.
Adding one full turn avoids truncated natural-number subtraction. -/
theorem cornerRank_iff {d : Nat} (r i : Fin (d+1)) (h : i ≠ r) (pos : Fin d) :
    cornerRank r i h = pos ↔ i.val = (r.val + (d+1) - (pos.val+1)) % (d+1) := by
  rw [Fin.ext_iff]
  simp only [cornerRank, dist_eq i r]
  by_cases hp : pos.val + 1 ≤ r.val
  · rw [show r.val + (d+1) - (pos.val+1) = r.val - (pos.val+1) + (d+1) by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    split <;> omega
  · rw [Nat.mod_eq_of_lt (by omega)]
    split <;> omega

/-- There are `k` crossings on the cut, `y` germs at its head and `x` at its tail.
The rank on both banks is measured along the original oriented edge. -/
inductive Port (k y x : Nat) where
  | bank (rank : Fin k) (left : Bool)
  | head (rank : Fin y)
  | tail (rank : Fin x)
  deriving DecidableEq

variable {k y x : Nat}

/-- Linearize the positively oriented boundary just before the left bank. -/
def Port.slot : Port k y x → Fin (2 * k + y + x)
  | .bank i left => ⟨if left then i.val else 2 * k + y - 1 - i.val, by split <;> omega⟩
  | .head i => ⟨k + i.val, by omega⟩
  | .tail i => ⟨2 * k + y + i.val, by omega⟩

theorem slot_ne {p q : Port k y x} (h : p ≠ q) : p.slot ≠ q.slot := by
  intro heq
  have hs := congrArg Fin.val heq
  cases p <;> cases q <;> grind [Port.slot]

def before (p q : Port k y x) : Bool := decide (p.slot.val < q.slot.val)

/-- A cached comparison in the reverse label order is complemented, including
when its value is a constant. -/
theorem flip_cached {p q : Port k y x} (hpq : p ≠ q) (fn : Assign) (s : Signal)
    (hs : eval fn s = before q p) : eval fn (flip s) = before p q := by
  rw [eval_flip, hs]
  have hslots := slot_ne hpq
  unfold before
  grind

/-- In `leg_on_left_lit` the sign is taken at the tail and negated at the head. -/
def bankLit (sgn : Lit) (atTail : Bool) := if atTail then sgn else sgn.neg

theorem bankLit_eval (fn : Assign) (sgn : Lit) (atTail : Bool) :
    (bankLit sgn atTail).eval fn = (sgn.eval fn == atTail) := by
  cases atTail <;> simp [bankLit, lit_eval_neg]

/-- The six clauses for *different* independent edges in `prec`. -/
def bankCNF (a b ord z : Lit) : CNF :=
  [[a.neg, b, z], [a, b.neg, z.neg],
   [a.neg, b.neg, ord.neg, z], [a.neg, b.neg, ord, z.neg],
   [a, b, ord, z], [a, b, ord.neg, z.neg]]

def bankOrder (a b ord : Bool) : Bool :=
  (a && !b) || (a && b && ord) || (!a && !b && !ord)

theorem bankCNF_iff (fn : Assign) (a b ord z : Lit) :
    (bankCNF a b ord z).eval fn = true ↔
      z.eval fn = bankOrder (a.eval fn) (b.eval fn) (ord.eval fn) := by
  simp only [bankCNF, CNF.eval, Clause.eval, List.all_cons, List.all_nil,
    List.any_cons, List.any_nil, lit_eval_neg, Bool.or_false, Bool.and_true]
  cases a.eval fn <;> cases b.eval fn <;> cases ord.eval fn <;> cases z.eval fn <;> decide

/-- In a faithful crossing ranking, equality of ranks identifies the same
independent edge. The unused arguments of each branch need no semantic hypotheses. -/
def prec (p q : Port k y x) (a b ord z : Lit) : Signal × CNF :=
  match p, q with
  | .head i, .head j => (.inl (decide (i.val < j.val)), [])
  | .tail i, .tail j => (.inl (decide (i.val < j.val)), [])
  | .tail _, _ => (.inl false, [])
  | _, .tail _ => (.inl true, [])
  | .head _, .bank .. => (.inr b.neg, [])
  | .bank .., .head _ => (.inr a, [])
  | .bank i _, .bank j _ =>
    if i = j then (.inr a, []) else (.inr z, bankCNF a b ord z)

def BankInput (fn : Assign) (p : Port k y x) (a : Lit) : Prop :=
  match p with
  | .bank _ left => a.eval fn = left
  | _ => True

def OrderInput (fn : Assign) (p q : Port k y x) (ord : Lit) : Prop :=
  match p, q with
  | .bank i _, .bank j _ => i ≠ j → ord.eval fn = decide (i.val < j.val)
  | _, _ => True

/-- Soundness and completeness of every canonical branch. For two right-bank
ports, the order is reversed. For one crossing, the two ports are opposite. -/
theorem prec_iff (fn : Assign) (p q : Port k y x) (a b ord z : Lit)
    (hpq : p ≠ q) (ha : BankInput fn p a) (hb : BankInput fn q b)
    (ho : OrderInput fn p q ord) :
    (prec p q a b ord z).2.eval fn = true ↔
      eval fn (prec p q a b ord z).1 = before p q := by
  cases p <;> cases q
  case bank.bank i l j r =>
    simp only [BankInput] at ha hb
    by_cases hij : i = j
    · subst j
      cases l <;> cases r <;> simp [prec, eval, ha, before, Port.slot, CNF.eval] <;> grind
    · have horder := ho hij
      cases l <;> cases r <;>
        simp [prec, hij, eval, bankCNF_iff, ha, hb, horder, bankOrder, before, Port.slot] <;>
        grind
  all_goals
    simp only [BankInput] at ha hb
    simp [prec, eval, lit_eval_neg, before, CNF.eval]
    all_goals grind [Port.slot]

/-- Assign the comparator's fresh output without changing any earlier ID. -/
theorem prec_extend (fn : Assign) (p q : Port k y x) (a b ord : Lit) (next : Nat)
    (hpq : p ≠ q) (ha : BankInput fn p a) (hb : BankInput fn q b)
    (ho : OrderInput fn p q ord)
    (fa : a.var < next) (fb : b.var < next) (fo : ord.var < next) :
    ∃ g : Assign, (∀ i < next, g i = fn i) ∧
      (prec p q a b ord ⟨next, true⟩).2.eval g = true ∧
      eval g (prec p q a b ord ⟨next, true⟩).1 = before p q := by
  let z : Lit := ⟨next, true⟩
  by_cases empty : (prec p q a b ord z).2 = []
  · have hs : (prec p q a b ord z).2.eval fn = true := by rw [empty]; rfl
    exact ⟨fn, fun _ _ => rfl, hs, (prec_iff fn p q a b ord z hpq ha hb ho).mp hs⟩
  let g : Assign := fun i => if i = next then before p q else fn i
  have keep : ∀ i < next, g i = fn i := by
    intro i hi
    simp [g, Nat.ne_of_lt hi]
  have keepLit (l : Lit) (h : l.var < next) : l.eval g = l.eval fn := by
    unfold Lit.eval
    rw [keep l.var h]
  have ha' : BankInput g p a := by
    cases p <;> simp only [BankInput, keepLit a fa] at ha ⊢ <;> exact ha
  have hb' : BankInput g q b := by
    cases q <;> simp only [BankInput, keepLit b fb] at hb ⊢ <;> exact hb
  have ho' : OrderInput g p q ord := by
    cases p <;> cases q <;> simp only [OrderInput, keepLit ord fo] at ho ⊢ <;> exact ho
  have output : (prec p q a b ord z).1 = .inr z := by
    cases p <;> cases q <;> simp [prec] at empty ⊢
    split <;> grind
  have hs : eval g (prec p q a b ord z).1 = before p q := by
    rw [output]
    simp [eval, Lit.eval, z, g]
  exact ⟨g, keep, (prec_iff g p q a b ord z hpq ha' hb' ho').mpr hs, hs⟩

/-! ## K-02. The result of `in_arc` is a bit, with only definitional XOR gates. -/

def applyParity (target : Bool) (l : Lit) : Signal :=
  .inr (if target then l else l.neg)

theorem applyParity_iff (fn : Assign) (target : Bool) (l : Lit) :
    eval fn (applyParity target l) = true ↔ l.eval fn = target := by
  cases target <;> simp [applyParity, eval, lit_eval_neg]

/-- The input list is the residual list of at most three signed literals.
The two consecutive fresh IDs implement the left-associated XOR. -/
def arcGates (next : Nat) (target : Bool) (ls : List Lit) (hlen : ls.length ≤ 3) : Signal × CNF :=
  let t : Lit := ⟨next, true⟩
  let z : Lit := ⟨next + 1, true⟩
  match ls with
  | [] => (.inl (!target), [])
  | [u] => (applyParity target u, [])
  | [u, v] => (applyParity target t, tseitinXor2 u v t)
  | [u, v, w] => (applyParity target z, tseitinXor2 u v t ++ tseitinXor2 t w z)
  | _ :: _ :: _ :: _ :: _ => False.elim (by simp at hlen)

theorem arcGates_iff (fn : Assign) (next : Nat) (target : Bool) (ls : List Lit)
    (hlen : ls.length ≤ 3) (h : (arcGates next target ls hlen).2.eval fn = true) :
    eval fn (arcGates next target ls hlen).1 = true ↔ listXorEval fn ls = target := by
  match ls with
  | [] => cases target <;> simp [arcGates, eval, listXorEval]
  | [u] => simp [arcGates, applyParity_iff, listXorEval]
  | [u, v] =>
    simp only [arcGates, tseitin_xor2_iff] at h
    simp [arcGates, applyParity_iff, h, listXorEval]
  | [u, v, w] =>
    simp only [arcGates, CNF.eval, List.all_append, Bool.and_eq_true] at h
    have ht := (tseitin_xor2_iff fn u v ⟨next, true⟩).mp h.1
    have hz := (tseitin_xor2_iff fn ⟨next, true⟩ w ⟨next + 1, true⟩).mp h.2
    simp [arcGates, applyParity_iff, hz, ht, listXorEval]
  | _ :: _ :: _ :: _ :: _ => simp at hlen

def inArc (next : Nat) (pq qx xp : Signal) : Signal × CNF :=
  arcGates next (collect pq qx xp).1 (collect pq qx xp).2 (collect_length pq qx xp)

/-- Any model of the emitted definitions gives the correct cyclic interval bit.
The three comparisons can be constants, signed literals, or cached results. -/
theorem inArc_sound {L : Nat} (p x q : Fin L) (hpq : p ≠ q) (hqx : q ≠ x) (hxp : x ≠ p)
    (fn : Assign) (next : Nat) (pq qx xp : Signal)
    (epq : eval fn pq = decide (p.val < q.val))
    (eqx : eval fn qx = decide (q.val < x.val))
    (exp : eval fn xp = decide (x.val < p.val))
    (h : (inArc next pq qx xp).2.eval fn = true) :
    eval fn (inArc next pq qx xp).1 = cwStrictBetween L p.val x.val q.val := by
  apply Bool.eq_iff_iff.mpr
  rw [cwStrictBetween_xor p x q hpq hqx hxp, ← epq, ← eqx, ← exp, ← collect_iff]
  exact arcGates_iff fn next _ _ (collect_length pq qx xp) h

private theorem arcGates_extend (fn : Assign) (next : Nat) (target : Bool) (ls : List Lit)
    (hlen : ls.length ≤ 3) (fresh : ∀ l ∈ ls, l.var < next) :
    ∃ g : Assign, (∀ i < next, g i = fn i) ∧ (arcGates next target ls hlen).2.eval g = true := by
  match ls with
  | [] => exact ⟨fn, fun _ _ => rfl, rfl⟩
  | [_] => exact ⟨fn, fun _ _ => rfl, rfl⟩
  | u :: v :: rest =>
    let first := u.eval fn != v.eval fn
    let g : Assign := fun i =>
      if i = next then first
      else if i = next + 1 then
        match rest with
        | [] => fn i
        | w :: _ => first != w.eval fn
      else fn i
    have keep : ∀ i < next, g i = fn i := by
      intro i hi
      simp [g, Nat.ne_of_lt hi, show i ≠ next + 1 by omega]
    have keepLit (l : Lit) (hl : l ∈ u :: v :: rest) : l.eval g = l.eval fn := by
      unfold Lit.eval
      rw [keep l.var (fresh l hl)]
    have ht : (⟨next, true⟩ : Lit).eval g = first := by simp [Lit.eval, g]
    have sat : (tseitinXor2 u v ⟨next, true⟩).eval g = true := by
      rw [tseitin_xor2_iff, ht, keepLit u (by simp), keepLit v (by simp)]
    refine ⟨g, keep, ?_⟩
    cases rest with
    | nil => exact sat
    | cons w ws =>
      cases ws with
      | cons => simp at hlen
      | nil =>
        have sat' : (tseitinXor2 ⟨next, true⟩ w ⟨next+1, true⟩).eval g = true := by
          rw [tseitin_xor2_iff, ht, keepLit w (by simp)]
          simp [Lit.eval, g]
        simp only [arcGates, CNF.eval, List.all_append, Bool.and_eq_true]
        exact ⟨sat, sat'⟩

def Earlier (next : Nat) : Signal → Prop
  | .inl _ => True
  | .inr l => l.var < next

/-- K-02 applied to the refined boundary. For any three distinct ports, extend
the valuation of the three comparisons while preserving the previous variables.
Both possible arc-membership bits are allowed by the emitted definitions. -/
theorem inArc_extend (p x' q : Port k y x) (hpq : p ≠ q) (hqx : q ≠ x') (hxp : x' ≠ p)
    (fn : Assign) (next : Nat) (pq qx xp : Signal)
    (epq : eval fn pq = before p q)
    (eqx : eval fn qx = before q x')
    (exp : eval fn xp = before x' p)
    (fpq : Earlier next pq) (fqx : Earlier next qx) (fxp : Earlier next xp) :
    ∃ g : Assign, (∀ i < next, g i = fn i) ∧
      (inArc next pq qx xp).2.eval g = true ∧
      eval g (inArc next pq qx xp).1 =
        cwStrictBetween (2*k+y+x) p.slot.val x'.slot.val q.slot.val := by
  have fresh : ∀ l ∈ (collect pq qx xp).2, l.var < next := by
    cases pq <;> cases qx <;> cases xp <;>
      simp [collect, peel, Earlier] at fpq fqx fxp ⊢ <;> grind
  obtain ⟨g, keep, sat⟩ :=
    arcGates_extend fn next (collect pq qx xp).1 _ (collect_length pq qx xp) fresh
  have stable (s : Signal) (hs : Earlier next s) : eval g s = eval fn s := by
    cases s with
    | inl => rfl
    | inr l => simp only [eval, Lit.eval, keep l.var hs]
  exact ⟨g, keep, sat, inArc_sound p.slot x'.slot q.slot
    (slot_ne hpq) (slot_ne hqx) (slot_ne hxp) g next pq qx xp
    ((stable pq fpq).trans epq) ((stable qx fqx).trans eqx) ((stable xp fxp).trans exp) sat⟩

end Db666.KPortOrder

import Db666Verify.KSignedSum
import Db666Verify.RealEncoderCircuit
import Db666Verify.Db666GlobalRefutation

/-!
# Signed D2 constraints for a chord pair and an incident star

The inputs describe the ports, crossing orders and signs from
`HybridTKEncoder._encode_disk2_cut`. An open-arc query can return either a
constant or a literal. A fresh gate is represented by its actual output ID.
The list of required gates expresses membership in the full gate trace,
so a cached output may be used more than once.

The geometric interface is a sequence of *local* signed changes of side.
The results below derive the integer equation and satisfaction of the emitted
CNF. Constructing the cut and obtaining the side changes from continuous arcs
are separate geometric obligations.
-/

namespace Db666.D2Pair

open Db666.KSignedSum Db666.EncoderCircuit

def sign (b : Bool) : Int := if b then 1 else -1

theorem sign_xnor (p q : Bool) :
    sign (!(p != q)) = sign p * sign q := by
  cases p <;> cases q <;> rfl

/-- The indicator on the right of the oriented chord decreases at a
positive crossing and increases at a negative crossing. -/
inductive SideTrace : Bool → List Int → Bool → Prop where
  | same (s) : SideTrace s [] s
  | positive {xs s} : SideTrace false xs s → SideTrace true (1 :: xs) s
  | negative {xs s} : SideTrace true xs s → SideTrace false (-1 :: xs) s

theorem SideTrace.telescope {q side : Bool} {xs : List Int}
    (trace : SideTrace q xs side) :
    xs.sum = (q.toNat : Int) - side.toNat := by
  induction trace with
  | same s => simp
  | positive _ ih | negative _ ih => simp [ih] <;> omega

private def signedLit (positive : Bool) (l : Lit) : Lit :=
  if positive then l else l.neg

private theorem signedLit_sign (a : Assign) (b : Bool) (l : Lit) :
    sign ((signedLit b l).eval a) = sign b * sign (l.eval a) := by
  cases b <;> simp only [signedLit, Bool.false_eq_true, ↓reduceIte, lit_eval_neg]
  all_goals cases l.eval a <;> rfl

/-- `_xnor_lits([delta_f, delta_g_or_eps_z, sgn_lit(f,g)])` always has
at least one literal. Only a pair of literals allocates an XOR output. -/
structure Factors where
  delta : Bit
  orientation : Bit
  crossing : Lit
  xor₁ : Nat
  xor₂ : Nat

private def negOut (id : Nat) : Lit := ⟨id, false⟩

def Factors.gates (f : Factors) : List Gate :=
  match f.delta, f.orientation with
  | .const _, .const _ => []
  | .lit x, .const _ | .const _, .lit x => [⟨.xorGate, x, f.crossing, f.xor₁⟩]
  | .lit x, .lit y =>
      [⟨.xorGate, x, y, f.xor₁⟩, ⟨.xorGate, negOut f.xor₁, f.crossing, f.xor₂⟩]

def Factors.pos (f : Factors) : Lit :=
  match f.delta, f.orientation with
  | .const x, .const y => signedLit (x == y) f.crossing
  | .lit _, .const b | .const b, .lit _ => signedLit b (negOut f.xor₁)
  | .lit _, .lit _ => negOut f.xor₂

def Factors.product (a : Assign) (f : Factors) : Int :=
  sign (f.delta.eval a) * sign (f.orientation.eval a) * sign (f.crossing.eval a)

def Defined (a : Assign) (gs : List Gate) : Prop :=
  ∀ g ∈ gs, (gateClauses g).eval a = true

private theorem negOut_sign (a : Assign) (x y : Lit) (id : Nat)
    (h : (gateClauses ⟨.xorGate, x, y, id⟩).eval a = true) :
    sign ((negOut id).eval a) = sign (x.eval a) * sign (y.eval a) := by
  have hout : a id = (x.eval a != y.eval a) := (gateClauses_iff _ _).mp h
  rw [← sign_xnor]
  simp [negOut, Lit.eval, hout]

/-- The sign fold preserves reversed literals and constant factors, even
when several factors use the same variable. -/
theorem Factors.pos_sign (a : Assign) (f : Factors) (h : Defined a f.gates) :
    sign (f.pos.eval a) = f.product a := by
  rcases f with ⟨δ, ε, s, i, j⟩
  cases δ with
  | const x =>
    cases ε with
    | const y =>
      simp only [pos, product, Bit.eval, signedLit_sign]
      cases x <;> cases y <;> cases s.eval a <;> rfl
    | lit y =>
      have hy := negOut_sign a y s i (h _ (List.mem_cons_self ..))
      simp only [pos, product, Bit.eval, signedLit_sign, hy, Int.mul_assoc]
  | lit x =>
    cases ε with
    | const y =>
      have hx := negOut_sign a x s i (h _ (List.mem_cons_self ..))
      simp only [pos, product, Bit.eval, signedLit_sign, hx]
      rw [Int.mul_left_comm, Int.mul_assoc]
    | lit y =>
      have h₁ := negOut_sign a x y i (h _ (List.mem_cons_self ..))
      have h₂ := negOut_sign a (negOut i) s j (h _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
      simp only [pos, product, Bit.eval, h₂, h₁]

/-- An absent input denotes the syntactic constant True, not a literal
which happens to be true under this particular assignment. -/
structure Crossing where
  factors : Factors
  onChord : Option Lit
  onOther : Option Lit
  andId : Nat

def hit (a : Assign) : Option Lit → Bool
  | none => true
  | some l => l.eval a

def Crossing.andGates (c : Crossing) : List Gate :=
  match c.onChord, c.onOther with
  | some x, some y => [⟨.andGate, x, y, c.andId⟩]
  | _, _ => []

def Crossing.term (c : Crossing) : Term :=
  let act := match c.onChord, c.onOther with
    | none, y => y
    | x, none => x
    | some _, some _ => some ⟨c.andId, true⟩
  ⟨act, c.factors.pos⟩

theorem Crossing.active_eq (a : Assign) (c : Crossing) (h : Defined a c.andGates) :
    c.term.active a = (hit a c.onChord && hit a c.onOther) := by
  rcases c with ⟨f, x, y, id⟩
  cases x <;> cases y <;> simp [term, Term.active, hit]
  rename_i l r
  have hout : a id = (l.eval a && r.eval a) :=
    (gateClauses_iff ⟨.andGate, l, r, id⟩ a).mp (h _ (List.mem_cons_self ..))
  simp [Lit.eval, hout]

/-- The two pieces either miss their unique parent-edge crossing or
contain it with the sign corrected for both orientations. -/
def Crossing.events (a : Assign) (c : Crossing) : List Int :=
  if hit a c.onChord && hit a c.onOther then [c.factors.product a] else []

theorem Crossing.value_eq (a : Assign) (c : Crossing)
    (h : Defined a (c.andGates ++ c.factors.gates)) :
    c.term.value a = (c.events a).sum := by
  have hact := c.active_eq a (fun g hg => h g (List.mem_append_left _ hg))
  have hpos := c.factors.pos_sign a (fun g hg => h g (List.mem_append_right _ hg))
  change (if c.term.active a then sign (c.factors.pos.eval a) else 0) = _
  rw [hact, hpos]
  unfold events
  split <;> simp

/-- The same emitter is used with an empty guard for chord-chord and
with a possibly guarded side query for chord-leg. A dependent pair
has no crossing data, so no sign literal is ever queried. -/
structure Pair where
  port : Bit
  crossing : Option Crossing

def Pair.gates (p : Pair) : List Gate :=
  match p.crossing with
  | none => []
  | some c => c.andGates ++ c.factors.gates

def Pair.events (a : Assign) (p : Pair) : List Int :=
  match p.crossing with
  | none => []
  | some c => c.events a

def Pair.emit (p : Pair) (guard : Clause) (other : Bit) : CNF :=
  direct guard (p.crossing.toList.map Crossing.term) p.port other

/-- D2-06 and D2-07. The prefix is *disjunctive*. Only an all-false
prefix enforces the signed equation, while the gates stay unconditional. -/
theorem Pair.emit_iff (a : Assign) (p : Pair) (guard : Clause) (other : Bit)
    (h : Defined a p.gates) :
    (p.emit guard other).eval a = true ↔
      (guard.eval a = false →
        (p.events a).sum = ((p.port.eval a).toNat : Int) - (other.eval a).toNat) := by
  rw [emit, direct_iff]
  rcases p with ⟨port, _ | c⟩
  · rfl
  · simp [events, c.value_eq a h]

theorem chord_chord (a : Assign) (p : Pair) (other : Bit) (h : Defined a p.gates)
    (geom : SideTrace (p.port.eval a) (p.events a) (other.eval a)) :
    (p.emit [] other).eval a = true :=
  (p.emit_iff a [] other h).mpr (fun _ => geom.telescope)

private theorem miss {x y : Bool} (h : (x != y) = false) : SideTrace x [] y := by
  cases x <;> cases y <;> first | contradiction | exact .same _

private theorem one_hit {x y : Bool} (h : (x != y) = true) : SideTrace x [sign x] y := by
  cases x <;> cases y
  · contradiction
  · exact .negative (.same _)
  · exact .positive (.same _)
  · contradiction

/-- Geometric D2-06 bridge. The existing slit-disk theorem supplies both
non-interleaving for adjacent edges and the endpoint parity for independent
ones. Its parity statement does not determine a signed crossing: the local
orientation hypothesis is required only when there is an actual hit. -/
theorem chord_from_slit {S : S2JordanSchoenfliesModel} {G : SimpleGraphFin}
    {T : TopologicalS2Thrackle S G} {P : CrossingPattern G} {e₁ e₂ : Fin G.numEdges}
    (D : Slit2DiskData S G T P e₁ e₂)
    (f g : CutDiskLeg S G (slit2BoundaryLen D.numCross1 D.numCross2))
    (hf : D.realizedLeg f) (hg : D.realizedLeg g)
    (h₁₁ : g.p1 ≠ f.p1) (h₁₂ : g.p1 ≠ f.p2) (h₂₁ : g.p2 ≠ f.p1) (h₂₂ : g.p2 ≠ f.p2)
    (a : Assign) (p : Pair) (other : Bit) (defs : Defined a p.gates)
    (q₁ : p.port.eval a = S.sideOf (D.legLoop f) (D.boundaryPt g.p1))
    (q₂ : other.eval a = S.sideOf (D.legLoop f) (D.boundaryPt g.p2))
    (indep : p.crossing.isSome = G.mustCross g.edge f.edge)
    (meets : ∀ c, p.crossing = some c →
      ((hit a c.onChord && hit a c.onOther) = true ↔ D.legCrossCount g f = 1))
    (sgn : ∀ c, p.crossing = some c → c.factors.crossing.eval a = P.sgn f.edge g.edge)
    (orientation : ∀ c, p.crossing = some c → D.legCrossCount g f = 1 →
      sign (c.factors.delta.eval a) * sign (c.factors.orientation.eval a) *
        sign (P.sgn f.edge g.edge) = sign (S.sideOf (D.legLoop f) (D.boundaryPt g.p1))) :
    (p.emit [] other).eval a = true := by
  have parity := topological_s2_thrackle_satisfies_D2_chord_only T D f g hf hg h₁₁ h₁₂ h₂₁ h₂₂
  dsimp only [chordsInterleave2, chordsCross] at parity
  rw [← D.legLoop_side_cw f hf g.p1 h₁₁ h₁₂, ← D.legLoop_side_cw f hf g.p2 h₂₁ h₂₂,
      ← q₁, ← q₂, ← indep] at parity
  apply chord_chord a p other defs
  unfold Pair.events
  cases hc : p.crossing with
  | none =>
    rw [hc] at parity
    exact miss (parity.2 rfl)
  | some c =>
    rw [hc] at parity
    have iffHit := (parity.1 rfl).2.1
    simp only [Crossing.events]
    split
    · rename_i h
      have count := (meets c hc).mp h
      rw [Factors.product, sgn c hc, orientation c hc count, ← q₁]
      exact one_hit (iffHit.mp count)
    · rename_i h
      apply miss
      exact Bool.eq_false_iff.mpr fun hx => h ((meets c hc).mpr (iffHit.mpr hx))

/-! ## D2-08. The incident edge and both complementary guards -/

/-- An edge attached to the cut has a single unguarded call. For an edge
meeting both cut edges, the two candidate calls are emitted together. -/
inductive Route where
  | single (p : Pair)
  | mid (order : Lit) (first second : Pair)

def Route.selected (a : Assign) : Route → Pair
  | .single p => p
  | .mid order first second => if order.eval a then first else second

/-- These are required gates, including those of the inactive branch.
This list is a membership test, not an allocation schedule. -/
def Route.required : Route → List Gate
  | .single p => p.gates
  | .mid _ first second => first.gates ++ second.gates

def Route.emit (side : Nat) : Route → CNF
  | .single p => p.emit [] (.lit ⟨side, true⟩)
  | .mid order first second =>
      first.emit [order.neg] (.lit ⟨side, true⟩) ++
      second.emit [order] (.lit ⟨side, true⟩)

theorem Route.emit_iff (a : Assign) (side : Nat) (r : Route) (h : Defined a r.required) :
    (r.emit side).eval a = true ↔
      ((r.selected a).events a).sum =
        (((r.selected a).port.eval a).toNat : Int) - (a side).toNat := by
  cases r with
  | single p =>
    rw [emit, Pair.emit_iff _ _ _ _ h]
    simp [selected, Clause.eval, Bit.eval, Lit.eval]
  | mid o first second =>
    have h₁ : Defined a first.gates := fun g hg => h g (List.mem_append_left _ hg)
    have h₂ : Defined a second.gates := fun g hg => h g (List.mem_append_right _ hg)
    rw [emit, append_iff, Pair.emit_iff _ _ _ _ h₁, Pair.emit_iff _ _ _ _ h₂]
    simp only [selected, Clause.eval, List.any_cons, List.any_nil, lit_eval_neg]
    cases o.eval a <;> simp [Bit.eval, Lit.eval]

/-- Data of a call to in_arc_e1_pt or in_arc_e2_pt at a bank. The
comparison before is ord_lit(g,f,eᵢ), used only for independent f,g. -/
structure Bank where
  bankSign : Lit
  inArc : Lit → Bit
  before : Lit
  andId : Nat

def Bank.port (b : Bank) (head : Bool) : Bit :=
  b.inArc (if head then b.bankSign.neg else b.bankSign)

def Bank.meets (b : Bank) (head : Bool) : Lit :=
  if head then b.before.neg else b.before

/-- The leg ends at the first encounter seen from z. A crossing on the
leg is after this encounter for a head and before it for a tail. -/
theorem Bank.meets_iff (a : Assign) (b : Bank) (head : Bool) (f e : Nat)
    (hne : f ≠ e) (h : b.before.eval a = decide (f < e)) :
    (b.meets head).eval a = true ↔ if head then e < f else f < e := by
  cases head <;> simp [meets, lit_eval_neg, h] <;> omega

/-- Only independent parent edges need a crossing sign or chord query. -/
structure LegCrossing where
  delta : Bit
  crossing : Lit
  onChord : Option Lit
  xorId : Nat

structure Leg where
  head : Bool
  interaction : Option LegCrossing

def Leg.pair (l : Leg) (q : Bit) (onLeg : Option Lit) (andId : Nat) : Pair :=
  ⟨q, l.interaction.map fun c =>
    -- The head bit is constant, so at most one XOR is used.
    ⟨⟨c.delta, .const l.head, c.crossing, c.xorId, c.xorId⟩, c.onChord, onLeg, andId⟩⟩

def Leg.atBank (l : Leg) (b : Bank) : Pair :=
  l.pair (b.port l.head) (some (b.meets l.head)) b.andId

inductive Origin where
  | hub (top : Bool)
  | v₁ (e₂ : Bank)
  | v₂ (e₁ : Bank)
  | exterior (order : Lit) (e₁ e₂ : Bank)

/-- The four families of callers. At the hub the whole exterior piece
is a leg, so onLeg is constant True and no AND output is read. -/
def Leg.calls (l : Leg) : Origin → Route
  | .hub top => .single (l.pair (.const top) none 0)
  | .v₁ e₂ => .single (l.atBank e₂)
  | .v₂ e₁ => .single (l.atBank e₁)
  | .exterior order e₁ e₂ =>
      if l.head then .mid order (l.atBank e₂) (l.atBank e₁)
      else .mid order (l.atBank e₁) (l.atBank e₂)

/-- All four order/head selections recover the nearest of the two
encounters, without imposing a condition on the unused port. -/
theorem Leg.exterior_nearest (a : Assign) (l : Leg) (o : Lit) (e₁ e₂ : Bank)
    (x₁ x₂ : Nat) (hne : x₁ ≠ x₂) (ho : o.eval a = decide (x₁ < x₂)) :
    (l.calls (.exterior o e₁ e₂)).selected a =
      l.atBank (if (if l.head then x₂ < x₁ else x₁ < x₂) then e₁ else e₂) := by
  cases hh : l.head <;> rcases Nat.lt_or_gt_of_ne hne with h | h <;>
    simp [calls, Route.selected, hh, ho, h, Nat.not_lt_of_gt h]

/-! ## Conservative extension for all legs at one vertex -/

theorem defined_iff (a : Assign) (gs : List Gate) :
    Defined a gs ↔ (clauses gs).eval a = true := by
  induction gs with
  | nil => simp [Defined, clauses, CNF.eval]
  | cons g gs ih =>
    rw [clauses, append_iff, ← ih]
    simp [Defined]

/-- Add the required gates in their actual allocation order and append
the signed chord constraints without changing any older literal. -/
theorem extend_chord (a : Assign) (base : CNF) (next : Nat)
    (gs : List Gate) (p : Pair) (other : Bit)
    (old : ∀ cl ∈ base, ∀ l ∈ cl, l.var < next) (sat : base.eval a = true)
    (valid : Valid next gs) (included : ∀ g ∈ p.gates, g ∈ gs)
    (geom : let b := extend gs a
            SideTrace (p.port.eval b) (p.events b) (other.eval b)) :
    let b := extend gs a
    (∀ i < next, b i = a i) ∧ (base ++ clauses gs ++ p.emit [] other).eval b = true := by
  have defs := (defined_iff (extend gs a) gs).mpr (extend_satisfies gs _ a valid)
  exact ⟨extend_preserves_below gs _ a valid,
    (append_iff _ _ _).mpr ⟨extend_models_prefix gs _ a valid base old sat,
      chord_chord _ p other (fun g hg => defs g (included g hg)) geom⟩⟩

/-- Reserve exactly one unconstrained bit before processing the whole star. -/
def reserve (a : Assign) (next : Nat) (s : Bool) : Assign :=
  fun i => if i = next then s else a i

/-- The side trace uses the selected port after the AND/XOR circuit runs.
The caller must already have resolved the bank queries, including their
six-clause definitions when applicable. The assignment is total: Valid
orders gate outputs but allows unused IDs between them. Independence from
initial values in those gaps is proved separately in star_independent. -/
theorem extend_star (a : Assign) (base : CNF) (next : Nat) (s : Bool)
    (gs : List Gate) (star : List Route)
    (old : ∀ cl ∈ base, ∀ l ∈ cl, l.var < next) (sat : base.eval a = true)
    (valid : Valid (next + 1) gs)
    (included : ∀ r ∈ star, ∀ g ∈ r.required, g ∈ gs)
    (geom : let b := extend gs (reserve a next s)
            ∀ r ∈ star, SideTrace ((r.selected b).port.eval b) ((r.selected b).events b) s) :
    let b := extend gs (reserve a next s)
    (∀ i < next, b i = a i) ∧ b next = s ∧
      (base ++ clauses gs ++ star.flatMap (Route.emit next)).eval b = true := by
  let b := extend gs (reserve a next s)
  have preserved (i : Nat) (hi : i ≤ next) : b i = reserve a next s i :=
    extend_preserves_below gs _ _ valid i (by omega)
  have prior (i : Nat) (hi : i < next) : b i = a i := by
    rw [preserved i (Nat.le_of_lt hi)]
    simp [reserve, Nat.ne_of_lt hi]
  have side : b next = s := by
    rw [preserved next (Nat.le_refl _)]
    simp [reserve]
  have previous : base.eval b = true :=
    (cnf_eval_congr b a base fun cl hc l hl => prior _ (old cl hc l hl)).trans sat
  have gates : (clauses gs).eval b = true := extend_satisfies gs _ _ valid
  refine ⟨prior, side, (append_iff _ _ _).mpr ⟨(append_iff _ _ _).mpr ⟨previous, gates⟩, ?_⟩⟩
  apply (blocks_iff b star (Route.emit next)).mpr
  intro r hr
  have hreq : Defined b r.required := fun g hg =>
    (defined_iff b gs).mpr gates g (included r hr g hg)
  apply (r.emit_iff b next hreq).mpr
  rw [side]
  exact (geom r hr).telescope

/-! ## Dependence on reserved variables only -/

/-- Variables that have actually been provided, excluding unused gaps. -/
def Known (initial : Nat → Prop) (gs : List Gate) (i : Nat) : Prop :=
  initial i ∨ ∃ g ∈ gs, i = g.output

/-- Each gate reads only an initial variable or a previous output.
This is a support condition, independent of numerical allocation order. -/
def ReadsDefined (initial : Nat → Prop) : List Gate → Prop
  | [] => True
  | g :: gs => initial g.left.var ∧ initial g.right.var ∧
      ReadsDefined (fun i => initial i ∨ i = g.output) gs

theorem extend_agrees (initial : Nat → Prop) (gs : List Gate)
    (reads : ReadsDefined initial gs) (a b : Assign)
    (same : ∀ i, initial i → a i = b i) (i : Nat) (hi : Known initial gs i) :
    extend gs a i = extend gs b i := by
  induction gs generalizing initial a b with
  | nil =>
    simp only [Known, List.not_mem_nil, false_and, exists_false, or_false] at hi
    exact same i hi
  | cons g gs ih =>
    obtain ⟨left, right, rest⟩ := reads
    apply ih _ rest (execute g a) (execute g b)
    · intro j hj
      unfold execute
      split
      · simp only [Lit.eval, same _ left, same _ right]
      · rename_i ne
        exact same j (hj.resolve_right ne)
    · rcases hi with h | ⟨k, hk, h⟩
      · exact .inl (.inl h)
      · rcases List.mem_cons.mp hk with rfl | later
        · exact .inl (.inr h)
        · exact .inr ⟨k, later, h⟩

/-- Two arbitrary total completions of the same reserved prefix give
identical results for the incident star with the same geometric side.
The support check covers every literal in the emitted clauses, including
order guards and both port queries. A bank output computed separately
must be among the initial variables, with its definition already met. -/
theorem star_independent (a b : Assign) (next : Nat) (s : Bool)
    (gs : List Gate) (star : List Route)
    (same : ∀ i < next, a i = b i)
    (reads : ReadsDefined (· ≤ next) gs)
    (used : ∀ cl ∈ star.flatMap (Route.emit next), ∀ l ∈ cl, Known (· ≤ next) gs l.var) :
    CNF.eval (extend gs (reserve a next s)) (star.flatMap (Route.emit next)) =
    CNF.eval (extend gs (reserve b next s)) (star.flatMap (Route.emit next)) := by
  have initial (i : Nat) (hi : i ≤ next) : reserve a next s i = reserve b next s i := by
    unfold reserve
    split
    · rfl
    · exact same i (by omega)
  exact cnf_eval_congr _ _ _ fun cl hc l hl =>
    extend_agrees _ _ reads _ _ initial _ (used cl hc l hl)

end Db666.D2Pair

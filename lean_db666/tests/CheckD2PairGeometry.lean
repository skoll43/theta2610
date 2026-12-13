import D2PairSolve
import D2PairXNOR

/-!
# D2-06. Oriented chord pairs

Test a tripod outside the unit square, both signs in the emitted
difference, and the gates of two consecutive invocations of one pair.
The cache tests use the source iteration on concrete Θ(2,6,10) inputs.
-/

open Set
open scoped unitInterval

namespace Db666.CheckD2PairGeometry

open D2Geometry D2Plane D2Pair D2Incidence Theta2610Encoder KSignedSum

noncomputable def arm (s : ℝ) (t : I) : Plane := (s * t, 2 - (t : ℝ))

theorem fork {s u : ℝ} (ne : s ≠ u) : Fork (arm s) (arm u) := by
  refine ⟨by simp [arm], ?_⟩
  intro a b eq
  have vertical : 2 - (a : ℝ) = 2 - b := congrArg Prod.snd eq
  have same : a = b := Subtype.ext (sub_right_injective vertical)
  subst b
  have h : s * (a : ℝ) = u * a := congrArg Prod.fst eq
  have zero : a = 0 := by
    by_contra nz
    exact ne (mul_right_cancel₀ (unitInterval.coe_ne_zero.mpr nz) h)
  exact ⟨zero, zero⟩

theorem exterior_tripod : Tripod (arm 1) (arm 0) (arm (-1)) := by
  have cont (s : ℝ) : Continuous (arm s) := by unfold arm; fun_prop
  exact ⟨cont _, cont _, cont _, fork one_ne_zero, fork (by norm_num), fork (by norm_num)⟩

/-- From (0,2) look down at three points of the top side. The local
order is clockwise. The order of their position vectors is reversed. -/
theorem exterior_orientation :
    0 < exterior_tripod.turn ∧
    CycleCW (arm 1 1) (arm (-1) 1) (arm 0 1) ∧
    ¬CycleCW (arm 1 1) (arm 0 1) (arm (-1) 1) := by
  have outside (s : ℝ) (t : I) : 1 ≤ ‖arm s t‖ := by
    simp only [arm, Prod.norm_def, Real.norm_eq_abs]
    exact le_max_of_le_right ((show 1 ≤ 2 - (t : ℝ) by linarith [t.2.2]).trans (le_abs_self _))
  rw [exterior_tripod.exterior_turn zero_lt_one (outside 1) (outside 0) (outside (-1))
    (by norm_num [arm, Prod.norm_def]) (by norm_num [arm, Prod.norm_def])
    (by norm_num [arm, Prod.norm_def])]
  norm_num [CycleCW, arm, det]

/-- Reversing only the guest chord changes +1 into −1. With the original
endpoint indicators the second signed equation is unsatisfiable. -/
theorem signed_difference (fn : Assign) (sgn : Lit) (positive : sgn.eval fn = true) :
    let pos := pairCrossing (.const true) (.const true) sgn none none 1
    let neg := pairCrossing (.const true) (.const false) sgn none none 1
    let p : Pair := ⟨.const true, some pos⟩
    let q : Pair := ⟨.const false, some neg⟩
    let wrong : Pair := ⟨.const true, some neg⟩
    pos.events fn = [1] ∧ neg.events fn = [-1] ∧
      (p.emit [] (.const false)).eval fn = true ∧
      (q.emit [] (.const true)).eval fn = true ∧
      (wrong.emit [] (.const false)).eval fn = false := by
  intro pos neg p q wrong
  have first : pos.events fn = [1] := by
    simp [pos, pairCrossing, Crossing.events, hit, Factors.product, Bit.eval, positive, sign]
  have second : neg.events fn = [-1] := by
    simp [neg, pairCrossing, Crossing.events, hit, Factors.product, Bit.eval, positive, sign]
  have defs : Defined fn [] := (defined_iff fn []).mpr rfl
  refine ⟨first, second, chord_chord _ p _ defs ?_, chord_chord _ q _ defs ?_, ?_⟩
  · change SideTrace true (pos.events fn) false
    rw [first]
    exact .positive (.same _)
  · change SideTrace false (neg.events fn) true
    rw [second]
    exact .negative (.same _)
  · apply Bool.eq_false_iff.mpr
    intro bad
    have eq := (wrong.emit_iff fn [] (.const false) defs).mp bad rfl
    change (neg.events fn).sum = 1 at eq
    rw [second] at eq
    contradiction

/-- Repeated negative literals cancel. One false constant reverses the
final polarity, so the second XOR is read as a positive literal. -/
theorem repeated_xnor (fn : Assign) (l : Lit) (start : ℕ) (low : l.var < start) :
    let items : List Bit := [.const false, .lit l, .const true, .lit l.neg, .lit l.neg]
    let out := PairXNOR.build items start
    let g := EncoderCircuit.extend out.2 fn
    out.1 = .lit ⟨start + 1, true⟩ ∧ out.2.length = 2 ∧
      Agrees start fn g ∧ (EncoderCircuit.clauses out.2).eval g = true ∧
      out.1.eval g = !(l.eval fn) := by
  intro items out g
  have old : ∀ b ∈ items, b.below start := by
    simp [items, Bit.below, Lit.neg, low]
  obtain ⟨same, sat, eq⟩ := PairXNOR.extend_product fn items start old
  refine ⟨rfl, rfl, same, sat, ?_⟩
  change sign (out.1.eval g) = _ at eq
  generalize out.1.eval g = result at eq ⊢
  simp only [items, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
    Bit.eval, lit_eval_neg] at eq
  generalize l.eval fn = value at eq ⊢
  cases result <;> cases value <;> first | rfl | contradiction

/-- True is represented by an absent operand. A literal evaluating to
false must survive simplification. With two syntactic literals the AND
is emitted even when one is the negation of the other. -/
theorem activation (fn : Assign) (x : Lit) (off : x.eval fn = false)
    (start : ℕ) (low : x.var < start) :
    let mk := pairCrossing (.const true) (.const true) x
    let u := mk none none start
    let l := mk (some x) none start
    let r := mk none (some x) start
    let c := mk (some x) (some x.neg) start
    let p : Pair := ⟨.const false, some c⟩
    let b := EncoderCircuit.extend p.gates fn
    u.andGates = [] ∧ u.term.active fn = true ∧
      l.andGates = [] ∧ r.andGates = [] ∧ l.term.act = some x ∧ r.term.act = some x ∧
      l.term.active fn = false ∧ r.term.active fn = false ∧
      c.andGates.length = 1 ∧ c.term.act = some ⟨start, true⟩ ∧
      b start = false ∧ (EncoderCircuit.clauses p.gates).eval b = true ∧
      (p.emit [] (.const false)).eval b = true := by
  intro mk u l r c p b
  have noHit : c.events fn = [] := by simp [c, mk, pairCrossing, Crossing.events, hit, off]
  have trace : SideTrace false (c.events fn) false := noHit.symm ▸ SideTrace.same false
  obtain ⟨_, _, sat, eq⟩ := extend_pair (deltaF := .const true) (deltaG := .const true)
    (m₁ := some x) (m₂ := some x.neg) (left := .const false) (right := .const false)
    trivial trivial low (by simp [low]) (by simp [Lit.neg, low]) trivial trivial trace
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, off, off, rfl, rfl, ?_, sat, eq⟩
  change EncoderCircuit.execute ⟨.andGate, x, x.neg, start⟩ fn start = false
  simp [EncoderCircuit.execute, EncoderCircuit.gateValue, off]

def shortCut : Cut theta2610SimpleGraph :=
  ⟨(0 : Edge), (1 : Edge), (2 : Fin 17), (0 : Fin 17), (1 : Fin 17),
    by change (0 : Edge) ≠ 1; decide, .inr rfl, .inl rfl⟩

def owner : ChordInput :=
  ⟨shortCut, 3, by change (3 : Edge) ≠ 0 ∧ (3 : Edge) ≠ 1; decide, by unfold Incident; decide⟩

def guest : ChordInput :=
  ⟨shortCut, 5, by change (5 : Edge) ≠ 0 ∧ (5 : Edge) ≠ 1; decide, by unfold Incident; decide⟩

def issue (s : PairState) (mirror : Bool) :=
  s.step mirror owner 1939 guest 1941 rfl

/-- Two middle rows occupy IDs 1939 through 1942. The initial call
stores both bank lookups and both directions of the membership test. -/
theorem first_issue (mirror : Bool) :
    let o := issue (PairState.initial 1943) mirror
    o.state.first (FirstCall.pair owner 1939 guest 1941) = some 1943 ∧
    o.state.second (SecondCall.pair owner 1939 guest 1941) = some 1944 ∧
    o.state.meets (5,3) = some (.lit ⟨1945, true⟩) ∧
    o.state.meets (3,5) = some (.lit ⟨1946, true⟩) ∧
    o.pair.gates.map EncoderCircuit.Gate.output = [1947, 1948, 1949] ∧
    o.state.next = 1950 := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- On replay, all three caches hit. Only the AND, two XORs and
the signed equation are emitted, with fresh gate outputs. -/
theorem repeated_issue (mirror : Bool) :
    let a := issue (PairState.initial 1943) mirror
    let b := issue a.state mirror
    b.state.first = a.state.first ∧ b.state.second = a.state.second ∧
    b.state.meets = a.state.meets ∧ b.pair.port = a.pair.port ∧ b.other = a.other ∧
    b.pair.gates.head? = some ⟨.andGate, ⟨1945, true⟩, ⟨1946, true⟩, 1950⟩ ∧
    b.pair.gates.map EncoderCircuit.Gate.output = [1950, 1951, 1952] ∧
    b.state.next = 1953 ∧
    b.cnf = EncoderCircuit.clauses b.pair.gates ++ b.pair.emit [] b.other := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Edge 4 shares a vertex with edge 3. The two arc definitions are
still needed, but the membership cache and the sign fold are untouched. -/
theorem adjacent_issue (mirror : Bool) :
    let neighbour : ChordInput :=
      ⟨shortCut, 4, by change (4 : Edge) ≠ 0 ∧ (4 : Edge) ≠ 1; decide, by unfold Incident; decide⟩
    let s := PairState.initial 1943
    let o := s.step mirror owner 1939 neighbour 1941 rfl
    o.pair.crossing = none ∧ o.pair.gates = [] ∧ o.state.meets = s.meets ∧
    o.state.next = 1945 ∧ o.pair.port = .lit ⟨1943, true⟩ ∧ o.other = .lit ⟨1944, true⟩ ∧
    o.cnf = (s.arcs mirror owner 1939 neighbour 1941).cnf ++ direct [] [] o.pair.port o.other := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

#print axioms fork
#print axioms exterior_tripod
#print axioms exterior_orientation
#print axioms signed_difference
#print axioms repeated_xnor
#print axioms activation
#print axioms first_issue
#print axioms repeated_issue
#print axioms adjacent_issue

end Db666.CheckD2PairGeometry

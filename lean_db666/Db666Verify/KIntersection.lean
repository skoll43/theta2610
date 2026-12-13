import Db666Verify.D2Chord
import Db666Verify.D2Pair
import Db666Verify.KGroupedSum

/-!
# K-04. Signed intersections at two distinct vertices of a slit disk

`TKEncoder._encode_k2_pair` in `tk_db666_proto.py` considers four pairs of
legs. Their order in the SAT encoding can differ from their order of encounter
when travelling from Q₁ to Q₂. We use the local side changes of the latter
traversal to derive the integer equation for the former.

Geometric inputs are ranks along the stored edges, signed transverse crossings,
ports in positive boundary order and the local change of side at each crossing.
These are finite data for an adapted cut. The existence of the cut in a
continuous drawing is a separate topological obligation.
-/

namespace Db666.KIntersection

open Db666.KSignedSum
open Db666.EncoderCircuit (Gate Valid clauses)
open Db666.D2Pair (SideTrace sign Crossing Defined hit)

/-- A leg is attached to the head or the tail of its parent edge. The
removed closed interval contains the encounter with the slit. -/
structure Leg where
  atHead : Bool
  last : Nat
  removed : D2Chord.Encounter
  bound : removed.hi ≤ last
  exterior : if atHead then removed.hi < last else 0 < removed.lo

/-- A terminal encounter is at the endpoint opposite the attachment vertex. -/
def Leg.adjacent (l : Leg) : Bool :=
  if l.atHead then decide (l.removed.pos = 0) else decide (l.removed.pos = l.last)

/-- The part of the edge between the removed interval and the attachment. -/
def Leg.contains (l : Leg) (p : Nat) : Bool :=
  if l.atHead then decide (l.removed.hi < p) else decide (p < l.removed.lo)

/-- `ord` reads the crossing before the cut in the stored direction.
The head branch uses the reverse order. An absent literal is constant true. -/
def Leg.meets (l : Leg) (ord : Lit) : Option Lit :=
  if l.adjacent then none else some (if l.atHead then ord.neg else ord)

/-- An independent residual crossing is proper and avoids the entire closed
neighbourhood. For adjacent edges the encoder never queries an order literal. -/
structure Leg.Reading (l : Leg) (p : Nat) (ord : Lit) (a : Assign) (first : Nat) : Prop where
  proper : 0 < p ∧ p < l.last
  outside : p < l.removed.lo ∨ l.removed.hi < p
  order : l.adjacent = false →
    ord.var < first ∧ ord.eval a = decide (p < l.removed.pos)

theorem Leg.meets_correct {l : Leg} {p : Nat} {ord : Lit} {a b : Assign} {first : Nat}
    (hr : l.Reading p ord a first) (keep : Agrees first a b) :
    hit b (l.meets ord) = l.contains p := by
  have hp := hr.proper
  have hx := hr.outside
  have hlo := l.removed.left
  have hhi := l.removed.right
  cases ha : l.adjacent with
  | true =>
    simp only [meets, ha, ↓reduceIte, hit]
    unfold adjacent at ha
    cases hh : l.atHead <;> simp [contains, hh] at ha ⊢ <;> omega
  | false =>
    obtain ⟨hb, hv⟩ := hr.order ha
    have ho : ord.eval b = decide (p < l.removed.pos) := by
      rw [← hv, Lit.eval, Lit.eval, keep _ hb]
    apply Bool.eq_iff_iff.mpr
    cases hh : l.atHead <;> simp [meets, ha, hh, hit, lit_eval_neg, ho, contains] <;> omega

/-- The first leg runs towards the vertex, the second runs away from it. -/
def Leg.agrees (l : Leg) (firstLeg : Bool) : Bool :=
  if firstLeg then l.atHead else !l.atHead

/-- One independent parent-edge pair. `positive` is its sign before either
orientation correction. The two ranks are coordinates of the same crossing. -/
structure Meeting where
  rankE : Nat
  rankF : Nat
  positive : Bool
  ordE : Lit
  ordF : Lit
  sgn : Lit
  andId : Nat

structure Meeting.Reading (m : Meeting) (e f : Leg) (a : Assign) (first : Nat) : Prop where
  onE : e.Reading m.rankE m.ordE a first
  onF : f.Reading m.rankF m.ordF a first
  signLit : m.sgn.var < first ∧ m.sgn.eval a = m.positive

/-- `true` selects the first leg at the corresponding vertex. -/
abbrev Slot := Bool × Bool

def slots : List Slot := [(true,true), (true,false), (false,true), (false,false)]

/-- With two constant orientations there are no auxiliary XOR outputs.
The constant-factor branch of `Crossing.term` negates the sign literal
exactly when one traversal is reversed. -/
def Meeting.crossing (m : Meeting) (e f : Leg) (ij : Slot) : Crossing :=
  { factors := ⟨.const (e.agrees ij.1), .const (f.agrees ij.2), m.sgn, 0, 0⟩
    onChord := e.meets m.ordE
    onOther := f.meets m.ordF
    andId := m.andId }

/-- Geometric contribution, computed from containment and the two orientations.
Its definition is independent of the truth assignment and of all gate outputs. -/
def Meeting.events (m : Meeting) (e f : Leg) (ij : Slot) : List Int :=
  if e.contains m.rankE && f.contains m.rankF then
    [sign (e.agrees ij.1) * sign (f.agrees ij.2) * sign m.positive]
  else []

theorem Meeting.value_eq {m : Meeting} {e f : Leg} {a b : Assign} {first : Nat}
    (ij : Slot) (hr : m.Reading e f a first) (keep : Agrees first a b)
    (hg : Defined b (m.crossing e f ij).andGates) :
    (m.crossing e f ij).term.value b = (m.events e f ij).sum := by
  have hs : m.sgn.eval b = m.positive := by
    rw [← hr.signLit.2, Lit.eval, Lit.eval, keep _ hr.signLit.1]
  rw [Crossing.value_eq]
  · simp only [Crossing.events, crossing, D2Pair.Factors.product, Bit.eval,
      Leg.meets_correct hr.onE keep, Leg.meets_correct hr.onF keep, hs, events]
  · simpa [crossing, D2Pair.Factors.gates] using hg

/-- Each absent entry is a dependent pair, including the two distinct legs
of a shared parent edge. Such pairs emit no term and have no interior crossing. -/
structure Pair where
  atZ : Bool → Leg
  atW : Bool → Leg
  meeting : Slot → Option Meeting

def Pair.Readings (p : Pair) (a : Assign) (first : Nat) : Prop :=
  ∀ ij m, p.meeting ij = some m → m.Reading (p.atZ ij.1) (p.atW ij.2) a first

def Pair.crossings (p : Pair) (ij : Slot) : List Crossing :=
  (p.meeting ij).toList.map fun m => m.crossing (p.atZ ij.1) (p.atW ij.2) ij

def Pair.events (p : Pair) (ij : Slot) : List Int :=
  (p.meeting ij).toList.flatMap fun m => m.events (p.atZ ij.1) (p.atW ij.2) ij

def Pair.gates (p : Pair) : List Gate :=
  (slots.flatMap p.crossings).flatMap Crossing.andGates

def Pair.terms (p : Pair) : List Term :=
  (slots.flatMap p.crossings).map Crossing.term

theorem Pair.at_most_four (p : Pair) : p.terms.length ≤ 4 := by
  have len (ij : Slot) : (p.crossings ij).length ≤ 1 := by
    unfold crossings
    cases p.meeting ij <;> simp
  simp only [terms, slots, List.length_map, List.flatMap_cons, List.flatMap_nil,
    List.length_append, List.length_nil]
  have := len (true, true)
  have := len (true, false)
  have := len (false, true)
  have := len (false, false)
  omega

private theorem sum_events {p : Pair} {a b : Assign} {first : Nat}
    (hr : p.Readings a first) (keep : Agrees first a b) (order : List Slot)
    (hg : Defined b ((order.flatMap p.crossings).flatMap Crossing.andGates)) :
    total b ((order.flatMap p.crossings).map Crossing.term) =
      (order.flatMap p.events).sum := by
  induction order with
  | nil => rfl
  | cons ij rest ih =>
    simp only [List.flatMap_cons, List.flatMap_append] at hg
    have head : Defined b ((p.crossings ij).flatMap Crossing.andGates) :=
      fun g h => hg g (List.mem_append_left _ h)
    have tail := ih (fun g h => hg g (List.mem_append_right _ h))
    unfold total at tail ⊢
    simp only [List.flatMap_cons, List.map_append, List.sum_append, tail]
    apply congrArg (· + _)
    unfold Pair.crossings Pair.events
    cases h : p.meeting ij with
    | none => rfl
    | some m =>
      simp only [Option.toList_some, List.map_cons, List.map_nil, List.sum_cons,
        List.sum_nil, Int.add_zero, List.flatMap_cons, List.flatMap_nil, List.append_nil]
      apply Meeting.value_eq ij (hr ij m h) keep
      simpa [Pair.crossings, h] using head

/-- Four boundary slots in positive order coordinates, with the refined
corner positions of K-01. -/
structure Boundary where
  length : Nat
  p1 : Fin length
  p2 : Fin length
  q1 : Fin length
  q2 : Fin length
  distinct : [p1, p2, q1, q2].Nodup

def Boundary.side (d : Boundary) (q : Fin d.length) : Bool :=
  cwStrictBetween d.length d.p1.val q.val d.p2.val

/-- `order` lists the four candidates in traversal order along Q₁ → w → Q₂.
Inactive slots can be inserted anywhere. Each actual crossing locally flips
the side in the direction determined by its corrected sign. -/
structure Traversal (p : Pair) (d : Boundary) (order : List Slot) : Prop where
  complete : order.Perm slots
  localChanges : SideTrace (d.side d.q1) (order.flatMap p.events) (d.side d.q2)

theorem integer_intersection {p : Pair} {d : Boundary} {order : List Slot}
    {a b : Assign} {first : Nat} (walk : Traversal p d order)
    (hr : p.Readings a first) (keep : Agrees first a b) (hg : Defined b p.gates) :
    total b p.terms = ((d.side d.q1).toNat : Int) - (d.side d.q2).toNat := by
  rw [Pair.terms, sum_events hr keep slots hg, ← walk.localChanges.telescope]
  have perm := walk.complete.symm.flatMap_right p.events
  exact perm.foldr_eq' (f := Int.add) (fun _ _ _ _ _ => Int.add_left_comm ..) 0

/-- K-04 to K-05. Start from an arbitrary previously satisfied prefix.
Compute the activation gates and extend again for the grouped sum. The two
arc readings can be supplied by K-02 and may be constants. No satisfaction
assumption on any part of the K2 block is needed. -/
theorem k2_extension {p : Pair} {d : Boundary} {order : List Slot}
    (walk : Traversal p d order) (a : Assign) (first groupStart : Nat)
    (hr : p.Readings a first) (b₁ b₂ : Bit)
    (h₁ : b₁.below first) (h₂ : b₂.below first)
    (arc₁ : b₁.eval a = d.side d.q1) (arc₂ : b₂.eval a = d.side d.q2)
    (base : CNF) (old : ∀ c ∈ base, ∀ l ∈ c, l.var < first) (sat : base.eval a = true)
    (valid : Valid first p.gates) (fresh : first ≤ groupStart)
    (gatesBelow : ∀ c ∈ clauses p.gates, ∀ l ∈ c, l.var < groupStart)
    (termsBelow : ∀ t ∈ p.terms, t.below groupStart) :
    ∃ b, Agrees first a b ∧
      (base ++ clauses p.gates ++ encode groupStart p.terms b₁ b₂).eval b = true := by
  let u := EncoderCircuit.extend p.gates a
  have keep : Agrees first a u := EncoderCircuit.extend_preserves_below _ _ _ valid
  have hg := (D2Pair.defined_iff u p.gates).mpr (EncoderCircuit.extend_satisfies _ _ a valid)
  have count : total u p.terms = diff u b₁ b₂ := by
    rw [integer_intersection walk hr keep hg, diff, Bit.congr keep h₁, Bit.congr keep h₂,
      arc₁, arc₂]
  have prefixSat := EncoderCircuit.extend_models_prefix p.gates first a valid base old sat
  have prior : ∀ c ∈ base ++ clauses p.gates, ∀ l ∈ c, l.var < groupStart := by
    intro c hc l hl
    rcases List.mem_append.mp hc with hb | hg'
    · exact Nat.lt_of_lt_of_le (old c hb l hl) fresh
    · exact gatesBelow c hg' l hl
  have mono (x : Bit) (hx : x.below first) : x.below groupStart := by
    cases x with
    | const => trivial
    | lit => exact Nat.lt_of_lt_of_le hx fresh
  obtain ⟨b, hkeep, hsat⟩ := (extension_iff u groupStart p.terms b₁ b₂ termsBelow
    (mono b₁ h₁) (mono b₂ h₂) _ prior prefixSat).mpr count
  exact ⟨b, fun i hi => (hkeep i (Nat.lt_of_lt_of_le hi fresh)).trans (keep i hi), hsat⟩

end Db666.KIntersection

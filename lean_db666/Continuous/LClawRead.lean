import LClawOps
import LClawId

/-!
# Certified primary lookup for the local three-spoke checks

Only the primary-key lookup changes. The lemmas identifying the
specialized readers are function equalities, so every combination of
indices, including out-of-bounds indices, has the same result.
-/

namespace Db666.ThetaT.LBatch

open K13 Theta2610Encoder

namespace ClawLookup

private def fastPositive (key : PrimaryKey) : Lit := ⟨fastId key, true⟩

private theorem fastPositive_eq : fastPositive = Theta2610Encoder.positive := by
  funext k
  simp only [fastPositive, positive, fastId_eq]

private def fastOrderLiteral (e f g : Edge) : Lit :=
  if f.val < g.val then fastPositive (.order e f g) else (fastPositive (.order e g f)).neg

private theorem fastOrderLiteral_eq : fastOrderLiteral = Theta2610Encoder.orderLiteral := by
  unfold fastOrderLiteral
  rw [fastPositive_eq]
  rfl

private def fastSignLiteral (e f : Edge) : Lit :=
  if e.val < f.val then fastPositive (.sign e f) else (fastPositive (.sign f e)).neg

private theorem fastSignLiteral_eq : fastSignLiteral = Theta2610Encoder.signLiteral := by
  unfold fastSignLiteral
  rw [fastPositive_eq]
  rfl

private def fastSgnAlong (f e : Edge) (sig : Bool) : Lit :=
  if sig then fastSignLiteral f e else (fastSignLiteral f e).neg

private theorem fastSgnAlong_eq : fastSgnAlong = D2Orientation.sgnAlong := by
  unfold fastSgnAlong
  rw [fastSignLiteral_eq]
  rfl

private def fastOrd (f g h : Edge) : E := .input (fastOrderLiteral f g h)

private theorem fastOrd_eq : fastOrd = K13.ord := by
  unfold fastOrd
  rw [fastOrderLiteral_eq]
  rfl

private def fastSgn (f g : Edge) : E := .input (fastSignLiteral f g)

private theorem fastSgn_eq : fastSgn = K13.sgn := by
  unfold fastSgn
  rw [fastSignLiteral_eq]
  rfl

private def fastAlong (p : Bool) (f : Edge) (k : Arm) : E :=
  .input (fastSgnAlong f (spoke p k) (outward p))

private theorem fastAlong_eq : fastAlong = K13.along := by
  unfold fastAlong
  rw [fastSgnAlong_eq]
  rfl

private def fastChordMeets (c : Chord) (g : Edge) : E :=
  match c.spec with
  | .between i j => .xor (fastOrd c.f i g) (fastOrd c.f j g)
  | .before i => fastOrd c.f g i
  | .after i => fastOrd c.f i g

private theorem fastChordMeets_eq : fastChordMeets = K13.Chord.meets := by
  unfold fastChordMeets
  rw [fastOrd_eq]
  rfl

private def fastLegMeets (l : Leg) (p : Bool) (f : Edge) : E :=
  if l.eps then fastOrd l.q.f (spoke p l.q.k) f else fastOrd l.q.f f (spoke p l.q.k)

private theorem fastLegMeets_eq : fastLegMeets = K13.Leg.meets := by
  unfold fastLegMeets
  rw [fastOrd_eq]
  rfl

private def fastBankChord (p : Bool) (f : Edge) (a b : Arm) (active : B) : Chord :=
  let o := fastOrd f (spoke p a) (spoke p b)
  { x := ⟨a, f, some (.xor o (fastAlong p f a))⟩
    y := ⟨b, f, some (.neg (.xor o (fastAlong p f b)))⟩
    active := active
    delta := .wire o
    spec := .between (spoke p a) (spoke p b) }

private theorem fastBankChord_eq : fastBankChord = K13.bankChord := by
  unfold fastBankChord
  rw [fastOrd_eq, fastAlong_eq]
  rfl

private def fastTipChord (p : Bool) (f : Edge) (a b : Arm) (tail : Bool) (active : B) : Chord :=
  let corner : Port := ⟨a, f, none⟩
  let s := fastAlong p f b
  let bank : Port := ⟨b, f, some (if tail then s else .neg s)⟩
  { x := if a < b then corner else bank
    y := if a < b then bank else corner
    active := active
    delta := .const (if tail then decide (a < b) else decide (b < a))
    spec := if tail then .before (spoke p b) else .after (spoke p b) }

private theorem fastTipChord_eq : fastTipChord = K13.tipChord := by
  unfold fastTipChord
  rw [fastAlong_eq]
  rfl

private def fastOneTipChords (p : Bool) (f : Edge) (a : Arm) (tail : Bool) : List Chord :=
  let b := (others a).1
  let c := (others a).2
  let o := fastOrd f (spoke p b) (spoke p c)
  [fastBankChord p f b c (.const true),
    fastTipChord p f a b tail (.wire (if tail then o else o.neg)),
    fastTipChord p f a c tail (.wire (if tail then o.neg else o))]

private theorem fastOneTipChords_eq : fastOneTipChords = K13.oneTipChords := by
  unfold fastOneTipChords
  rw [fastOrd_eq, fastBankChord_eq, fastTipChord_eq]
  rfl

private def fastOutsideGuard (p : Bool) (f : Edge) (a b c : Arm) : B :=
  .wire (.neg (.xor (fastOrd f (spoke p a) (spoke p c)) (fastOrd f (spoke p b) (spoke p c))))

private theorem fastOutsideGuard_eq : fastOutsideGuard = K13.outsideGuard := by
  unfold fastOutsideGuard
  rw [fastOrd_eq]
  rfl

private def fastChordsFor (p : Bool) (f : Edge) : List Chord :=
  if isSpoke p f then []
  else
    match tipOf p (theta2610SimpleGraph.endpoints f).1,
          tipOf p (theta2610SimpleGraph.endpoints f).2 with
    | some a, some b =>
      [fastTipChord p f a (third a b) true (.const true),
       fastTipChord p f b (third a b) false (.const true)]
    | some a, none => fastOneTipChords p f a true
    | none, some b => fastOneTipChords p f b false
    | none, none =>
      [fastBankChord p f 0 1 (fastOutsideGuard p f 0 1 2),
       fastBankChord p f 0 2 (fastOutsideGuard p f 0 2 1),
       fastBankChord p f 1 2 (fastOutsideGuard p f 1 2 0)]

private theorem fastChordsFor_eq : fastChordsFor = K13.chordsFor := by
  unfold fastChordsFor
  rw [fastBankChord_eq, fastTipChord_eq, fastOneTipChords_eq, fastOutsideGuard_eq]
  rfl

private def fastChords (p : Bool) : List Chord :=
  (List.finRange 18).flatMap (fastChordsFor p)

private theorem fastChords_eq : fastChords = K13.chords := by
  unfold fastChords
  rw [fastChordsFor_eq]
  rfl

private def fastLegGuard (p : Bool) (g : Edge) (eps : Bool) (k : Arm) : List E :=
  match legTip p g with
  | some i =>
    let (b, c) := others i
    let o := fastOrd g (spoke p b) (spoke p c)
    [if k = (if eps then c else b) then o.neg else o]
  | none =>
    let (a, b) := others k
    let o := fun j => if eps then fastOrd g (spoke p j) (spoke p k)
      else fastOrd g (spoke p k) (spoke p j)
    [(o a).neg, (o b).neg]

private theorem fastLegGuard_eq : fastLegGuard = K13.legGuard := by
  unfold fastLegGuard
  rw [fastOrd_eq]
  rfl

private def fastLegAt (p : Bool) (g : Edge) (eps : Bool) (k : Arm) : Leg :=
  let bank := fastAlong p g k
  ⟨⟨k, g, some (if eps then bank.neg else bank)⟩, fastLegGuard p g eps k, eps⟩

private theorem fastLegAt_eq : fastLegAt = K13.legAt := by
  unfold fastLegAt
  rw [fastAlong_eq, fastLegGuard_eq]
  rfl

private def fastLegs (p : Bool) (z : Vertex) (g : Edge) : List Leg :=
  let eps := KCompare.head g == z
  (legOrder p g eps).map (fastLegAt p g eps)

private theorem fastLegs_eq : fastLegs = K13.legs := by
  unfold fastLegs
  rw [fastLegAt_eq]
  rfl

private def fastOrdAlong (p : Bool) (k : Arm) (f g : Edge) : E :=
  if outward p then fastOrd (spoke p k) f g else fastOrd (spoke p k) g f

private theorem fastOrdAlong_eq : fastOrdAlong = K13.ordAlong := by
  unfold fastOrdAlong
  rw [fastOrd_eq]
  rfl

private def fastPrec (p : Bool) (x y : Port) : B :=
  match x.bank, y.bank with
  | none, none => .const false
  | none, some b => .wire b.neg
  | some a, none => .wire a
  | some a, some b =>
    if x.f = y.f then .wire a else .wire (.bank a b (fastOrdAlong p x.k x.f y.f))

private theorem fastPrec_eq : fastPrec = K13.prec := by
  unfold fastPrec
  rw [fastOrdAlong_eq]
  rfl

private def fastArc (p : Bool) (c : Chord) (q : Port) : B :=
  if q.k < c.x.k ∨ c.y.k < q.k then .const false
  else if c.x.k < q.k ∧ q.k < c.y.k then .const true
  else if q.k = c.x.k then fastPrec p c.x q else fastPrec p q c.y

private theorem fastArc_eq : fastArc = K13.arc := by
  unfold fastArc
  rw [fastPrec_eq]
  rfl

private def fastPairOps (p : Bool) (c d : Chord) : List Op :=
  let x := fastArc p c d.x
  let y := fastArc p c d.y
  let guard := c.guard ++ d.guard
  let queries := (x.inputs ++ y.inputs).map Op.get
  queries ++
    if theta2610SimpleGraph.mustCross c.f d.f then
      let m := fastChordMeets c d.f
      let n := fastChordMeets d c.f
      let act := E.conj m n
      let pos := factors c.delta d.delta (fastSgn c.f d.f)
      [.get m, .get n, .fresh act] ++ pos.1.map Op.fresh ++
        [.check ⟨guard, x, y, some (act, pos.2)⟩]
    else [.check ⟨guard, x, y, none⟩]

private theorem fastPairOps_eq : fastPairOps = K13.pairOps := by
  unfold fastPairOps
  rw [fastSgn_eq, fastChordMeets_eq, fastArc_eq]
  rfl

private def fastLegOps (p : Bool) (c : Chord) (z : Vertex) (l : Leg) : List Op :=
  let x := fastArc p c l.q
  let y := B.wire (c.side p z)
  let guard := c.guard ++ l.guard
  x.inputs.map Op.get ++
    if theta2610SimpleGraph.mustCross c.f l.q.f then
      let act := E.conj (fastChordMeets c l.q.f) (fastLegMeets l p c.f)
      let pos := factors c.delta (.const l.eps) (fastSgn c.f l.q.f)
      [.fresh act, .check ⟨guard, x, y, some (act, pos.2)⟩]
    else [.check ⟨guard, x, y, none⟩]

private theorem fastLegOps_eq : fastLegOps = K13.legOps := by
  unfold fastLegOps
  rw [fastSgn_eq, fastChordMeets_eq, fastLegMeets_eq, fastArc_eq]
  rfl

end ClawLookup

open ClawLookup

private def checkedEquation : Op → Option Equation
  | .check q => some q
  | _ => none

def Source.fastRead : Source → Option Equation
  | .pair p i j => do
    let c ← (fastChords p)[i]?
    let d ← (fastChords p)[j]?
    if c.f < d.f then (fastPairOps p c d).findSome? checkedEquation else none
  | .leg p i z g k => do
    let c ← (fastChords p)[i]?
    if (vertices p).contains z && (D2ThetaRotation.incident z).contains g then
      let l ← (fastLegs p z g)[k]?
      (fastLegOps p c z l).findSome? checkedEquation
    else none

theorem Source.fastRead_eq (u : Source) : u.fastRead = u.read := by
  cases u <;>
    simp only [Source.fastRead, fastChords_eq, fastLegs_eq, fastPairOps_eq, fastLegOps_eq] <;> rfl

end Db666.ThetaT.LBatch

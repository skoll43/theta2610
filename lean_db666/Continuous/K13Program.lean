import K13Ops
import K13Chords
import K13Legs
import K13Ports

/-!
# K₁,₃. Three-spoke requests and signed checks

Generate the potential chords in edge order, then check all chord pairs
before allocating the sides at the interior vertices. Each side belongs to
one chord and one vertex. Its sign tests are shared by all the candidate
legs of a fixed incident edge.
-/

namespace Db666.K13

open Theta2610Encoder D2Pair

def Chord.guard (c : Chord) : List E := c.active.inputs.map E.neg

def Chord.side (c : Chord) (p : Bool) (z : Vertex) : E :=
  .side p c.f c.x.k c.y.k z

/-- The third-spoke test, when present, precedes the two bank XORs.
Input literals and their complements require no allocation. -/
def prepare (c : Chord) : List Op :=
  (c.active.inputs ++ c.x.bank.toList ++ c.y.bank.toList).map Op.fresh

def pairOps (p : Bool) (c d : Chord) : List Op :=
  let x := arc p c d.x
  let y := arc p c d.y
  let guard := c.guard ++ d.guard
  let queries := (x.inputs ++ y.inputs).map Op.get
  queries ++
    if theta2610SimpleGraph.mustCross c.f d.f then
      let m := c.meets d.f
      let n := d.meets c.f
      let act := E.conj m n
      let pos := factors c.delta d.delta (sgn c.f d.f)
      [.get m, .get n, .fresh act] ++ pos.1.map Op.fresh ++
        [.check ⟨guard, x, y, some (act, pos.2)⟩]
    else [.check ⟨guard, x, y, none⟩]

def legOps (p : Bool) (c : Chord) (z : Vertex) (l : Leg) : List Op :=
  let x := arc p c l.q
  let y := B.wire (c.side p z)
  let guard := c.guard ++ l.guard
  x.inputs.map Op.get ++
    if theta2610SimpleGraph.mustCross c.f l.q.f then
      let act := E.conj (c.meets l.q.f) (l.meets p c.f)
      let pos := factors c.delta (.const l.eps) (sgn c.f l.q.f)
      [.fresh act, .check ⟨guard, x, y, some (act, pos.2)⟩]
    else [.check ⟨guard, x, y, none⟩]

/-- One sign fold per independent edge, then a cached meeting request.
The per-leg ANDs come after their respective arc queries. -/
def incidentOps (p : Bool) (c : Chord) (z : Vertex) (g : Edge) : List Op :=
  let start :=
    if theta2610SimpleGraph.mustCross c.f g then
      let pos := factors c.delta (.const (KCompare.head g == z)) (sgn c.f g)
      pos.1.map Op.fresh ++ [Op.get (c.meets g)]
    else []
  start ++ (legs p z g).flatMap (legOps p c z)

def sideOps (p : Bool) (c : Chord) (z : Vertex) : List Op :=
  Op.fresh (c.side p z) :: (D2ThetaRotation.incident z).flatMap (incidentOps p c z)

/-- All chords of one edge occur consecutively, in increasing edge order.
The strict comparison skips both the diagonal and the earlier edges. -/
def program (p : Bool) : List Op :=
  let cs := chords p
  cs.flatMap prepare ++
    (cs.flatMap fun c => cs.flatMap fun d => if c.f < d.f then pairOps p c d else []) ++
    (cs.flatMap fun c => (vertices p).flatMap (sideOps p c))

def pairValue (a : Assign) (s : Sides) (c d : Chord) : Int :=
  if theta2610SimpleGraph.mustCross c.f d.f && (c.meets d.f).eval a s &&
      (d.meets c.f).eval a s then
    sign (c.delta.eval a s) * sign (d.delta.eval a s) * sign ((sgn c.f d.f).eval a s)
  else 0

def legValue (p : Bool) (a : Assign) (s : Sides) (c : Chord) (l : Leg) : Int :=
  if theta2610SimpleGraph.mustCross c.f l.q.f && (c.meets l.q.f).eval a s &&
      (l.meets p c.f).eval a s then
    sign (c.delta.eval a s) * sign l.eps * sign ((sgn c.f l.q.f).eval a s)
  else 0

def PairLaw (p : Bool) (a : Assign) (s : Sides) : Prop :=
  ∀ c ∈ chords p, ∀ d ∈ chords p, c.f < d.f →
    c.active.eval a s = true → d.active.eval a s = true →
    pairValue a s c d =
      (((arc p c d.x).eval a s).toNat : Int) - ((arc p c d.y).eval a s).toNat

def LegLaw (p : Bool) (a : Assign) (s : Sides) : Prop :=
  ∀ c ∈ chords p, ∀ z ∈ vertices p, ∀ g ∈ D2ThetaRotation.incident z,
    ∀ l ∈ legs p z g, c.active.eval a s = true → (∀ e ∈ l.guard, e.eval a s = false) →
    legValue p a s c l =
      (((arc p c l.q).eval a s).toNat : Int) - (s p c.f c.x.k c.y.k z).toNat

variable {p : Bool} {a : Assign} {s : Sides} {c d : Chord}

theorem Chord.guard_iff (hc : c ∈ chords p) :
    (∀ e ∈ c.guard, e.eval a s = false) ↔ c.active.eval a s = true := by
  have check : ∀ v : Bool, ∀ f : Edge,
      ((chordsFor v f).all fun t => t.active != .const false) = true := by decide
  have ok : c.active ≠ .const false :=
    bne_iff_ne.mp (List.all_eq_true.mp (check p c.f) c (chord_mem hc))
  unfold guard
  rcases he : c.active with ⟨_ | _⟩ | x
  · exact (ok he).elim
  · simp [B.inputs, B.eval]
  · simp [B.inputs, B.eval, E.eval]

theorem pairOps_iff (hc : c ∈ chords p) (hd : d ∈ chords p) :
    (∀ op ∈ pairOps p c d, op.Holds a s) ↔
      (c.active.eval a s = true → d.active.eval a s = true →
        pairValue a s c d =
          (((arc p c d.x).eval a s).toNat : Int) - ((arc p c d.y).eval a s).toNat) := by
  unfold pairOps
  dsimp only
  cases cross : theta2610SimpleGraph.mustCross c.f d.f <;>
    simp only [Bool.false_eq_true, ↓reduceIte, List.forall_mem_append, List.forall_mem_cons,
      List.forall_mem_map, List.not_mem_nil, false_implies, implies_true, Op.Holds, true_and,
      and_true, Equation.Holds, Equation.value, E.eval, factors_sign, Chord.guard_iff hc,
      Chord.guard_iff hd, pairValue, cross, Bool.false_and, Bool.true_and, and_imp]

theorem legOps_iff (hc : c ∈ chords p) (z : Vertex) (l : Leg) :
    (∀ op ∈ legOps p c z l, op.Holds a s) ↔
      (c.active.eval a s = true → (∀ e ∈ l.guard, e.eval a s = false) →
        legValue p a s c l =
          (((arc p c l.q).eval a s).toNat : Int) - (s p c.f c.x.k c.y.k z).toNat) := by
  unfold legOps
  dsimp only
  cases cross : theta2610SimpleGraph.mustCross c.f l.q.f <;>
    simp only [Bool.false_eq_true, ↓reduceIte, List.forall_mem_append, List.forall_mem_cons,
      List.forall_mem_map, List.not_mem_nil, false_implies, implies_true, Op.Holds, true_and,
      and_true, Equation.Holds, Equation.value, E.eval, B.eval, Chord.side, factors_sign,
      Chord.guard_iff hc, legValue, cross, Bool.false_and, Bool.true_and, and_imp]

private theorem get_holds (e : E) : (Op.get e).Holds a s := trivial
private theorem fresh_holds (e : E) : (Op.fresh e).Holds a s := trivial

private theorem incidentOps_iff (hc : c ∈ chords p) (z : Vertex) (g : Edge) :
    (∀ op ∈ incidentOps p c z g, op.Holds a s) ↔
      (∀ l ∈ legs p z g, c.active.eval a s = true → (∀ e ∈ l.guard, e.eval a s = false) →
        legValue p a s c l =
          (((arc p c l.q).eval a s).toNat : Int) - (s p c.f c.x.k c.y.k z).toNat) := by
  unfold incidentOps
  dsimp only
  split <;>
    simp only [List.forall_mem_append, List.forall_mem_flatMap, List.forall_mem_map,
      List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, get_holds,
      fresh_holds, true_and, legOps_iff hc]

/-- The two local signed laws are precisely the checks in the full program. -/
theorem laws_iff : (∀ op ∈ program p, op.Holds a s) ↔ PairLaw p a s ∧ LegLaw p a s := by
  simp only [program, prepare, List.forall_mem_append, List.forall_mem_flatMap,
    List.forall_mem_map, implies_true, fresh_holds, true_and]
  apply and_congr
  · unfold PairLaw
    refine forall_congr' fun c => imp_congr_right fun hc => forall_congr' fun d =>
      imp_congr_right fun hd => ?_
    split
    · rename_i lt
      rw [pairOps_iff hc hd, iff_true_intro lt, true_implies]
    · rename_i ge
      simp [ge]
  · unfold LegLaw
    refine forall_congr' fun c => imp_congr_right fun hc => forall_congr' fun z =>
      imp_congr_right fun _ => ?_
    simp only [sideOps, List.forall_mem_cons, fresh_holds, true_and, List.forall_mem_flatMap]
    exact forall_congr' fun g => imp_congr_right fun _ => incidentOps_iff hc z g

theorem laws (cc : PairLaw p a s) (cl : LegLaw p a s) :
    ∀ op ∈ program p, op.Holds a s :=
  laws_iff.mpr ⟨cc, cl⟩

end Db666.K13

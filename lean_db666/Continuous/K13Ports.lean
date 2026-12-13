import K13Base
import K13Positions

/-!
# K₁,₃. Symbolic port comparisons and the open cyclic arc

On an arm the three consecutive stretches are the outward bank, a
single corner germ, and the inward bank. The same-edge shortcut is used
only on distinct bank ports, which must belong to opposite banks.
-/

namespace Db666.K13

open Theta2610Encoder KSignedSum

def ordAlong (p : Bool) (k : Arm) (f g : Edge) : E :=
  if outward p then ord (spoke p k) f g else ord (spoke p k) g f

/-- Same-arm comparison. At a degree-two tip both corner operands
would denote the unique corner germ, so strict precedence is false. -/
def prec (p : Bool) (x y : Port) : B :=
  match x.bank, y.bank with
  | none, none => .const false
  | none, some b => .wire b.neg
  | some a, none => .wire a
  | some a, some b =>
    if x.f = y.f then .wire a else .wire (.bank a b (ordAlong p x.k x.f y.f))

def arc (p : Bool) (c : Chord) (q : Port) : B :=
  if q.k < c.x.k ∨ c.y.k < q.k then .const false
  else if c.x.k < q.k ∧ q.k < c.y.k then .const true
  else if q.k = c.x.k then prec p c.x q else prec p q c.y

/-- Reading the given pole rotation clockwise recovers the three arm
labels, starting from the first edge in the rotation. -/
theorem spoke_order (p : Bool) :
    D2Corners.cornerListCW (D2ThetaRotation.rotation false (hub p)) (spoke p 0) =
      [spoke p 1,spoke p 2] := by
  cases p <;> decide

theorem spoke_directed (p : Bool) (k : Arm) :
    D2Orientation.directed (α := Vertex) (theta2610SimpleGraph.endpoints (spoke p k))
      (outward p) = (hub p, tip p k) := by
  revert p k
  decide

theorem bank_length (p : Bool) (k : Arm) : (independentEdges (spoke p k)).length = 14 := by
  revert p k
  decide

def corner (p : Bool) (k : Arm) : List Edge :=
  D2Corners.cornerListCW (D2ThetaRotation.rotation false (tip p k)) (spoke p k)

theorem corner_length (p : Bool) (k : Arm) : (corner p k).length = 1 := by
  revert p k
  decide

theorem corner_iff (p : Bool) (k : Arm) (f : Edge) : f ∈ corner p k ↔
    D2Incidence.Incident theta2610SimpleGraph f (tip p k) ∧ f ≠ spoke p k := by
  have mem : spoke p k ∈ D2ThetaRotation.rotation false (tip p k) := by
    revert p k
    decide
  rw [corner, D2Corners.mem_corner_iff (D2ThetaRotation.rotation_nodup ..) mem,
    D2ThetaRotation.mem_rotation_iff]

theorem corner_unique {p : Bool} {k : Arm} {f g : Edge} (hf : f ∈ corner p k)
    (hg : g ∈ corner p k) : f = g := by
  obtain ⟨i, hi⟩ := List.length_eq_one_iff.mp (corner_length p k)
  rw [hi] at hf hg
  exact (List.eq_of_mem_singleton hf).trans (List.eq_of_mem_singleton hg).symm

def portRank (p : Bool) (pat : Pattern) (k : Arm) (f : Edge)
    (hc : theta2610SimpleGraph.mustCross (spoke p k) f = true) : Fin 14 :=
  let i := D2Orientation.rank pat (spoke p k) f hc
  Fin.cast (bank_length p k) (if outward p then i else i.rev)

theorem portRank_val (p : Bool) (pat : Pattern) (k : Arm) (f : Edge)
    (hc : theta2610SimpleGraph.mustCross (spoke p k) f = true) :
    (portRank p pat k f hc).val =
      (D2Orientation.rankAlong pat (spoke p k) (outward p) f hc).val := rfl

def Port.Valid (p : Bool) (x : Port) : Prop :=
  match x.bank with
  | none => x.f ∈ corner p x.k
  | some _ => theta2610SimpleGraph.mustCross (spoke p x.k) x.f = true

/-- The total fallback for a bank on a noncrossing edge is never used
for a valid port. -/
def Port.spot (p : Bool) (pat : Pattern) (a : Assign) (s : Sides) (x : Port) : Spot :=
  ⟨x.k, match x.bank with
  | none => .corner
  | some b => if hc : theta2610SimpleGraph.mustCross (spoke p x.k) x.f = true then
      .bank (portRank p pat x.k x.f hc) (b.eval a s)
    else .corner⟩

variable {p : Bool} {pat : Pattern} {k : Arm} {f g : Edge} {a : Assign} {s : Sides}
variable {x y q : Port} {c : Chord}

theorem portRank_ne (pat : Pattern)
    (hf : theta2610SimpleGraph.mustCross (spoke p k) f = true)
    (hg : theta2610SimpleGraph.mustCross (spoke p k) g = true) (fg : f ≠ g) :
    portRank p pat k f hf ≠ portRank p pat k g hg :=
  fun eq => D2Orientation.rankAlong_ne pat (outward p) hf hg fg (Fin.ext (congrArg (@Fin.val 14) eq))

theorem ordAlong_eval (keep : Agrees 1939 (primaryAssign pat) a) (s : Sides)
    (hf : theta2610SimpleGraph.mustCross (spoke p k) f = true)
    (hg : theta2610SimpleGraph.mustCross (spoke p k) g = true) (fg : f ≠ g) :
    (ordAlong p k f g).eval a s =
      decide ((portRank p pat k f hf).val < (portRank p pat k g hg).val) := by
  rw [portRank_val,portRank_val,← D2Orientation.ordAlong_rank keep (outward p) hf hg fg]
  unfold ordAlong D2Orientation.ordAlong
  split <;> rfl

theorem Port.spot_bank (pat : Pattern) (a : Assign) (s : Sides) (b : E)
    (hf : theta2610SimpleGraph.mustCross (spoke p k) f = true) :
    (Port.mk k f (some b)).spot p pat a s =
      ⟨k, .bank (portRank p pat k f hf) (b.eval a s)⟩ := by
  simp only [spot, hf, ↓reduceDIte]

theorem Port.spot_corner (p : Bool) (pat : Pattern) (a : Assign) (s : Sides) (k : Arm) (f : Edge) :
    (Port.mk k f none).spot p pat a s = ⟨k, .corner⟩ := rfl

theorem Port.spot_ne (pat : Pattern) (a : Assign) (s : Sides)
    (hx : x.Valid p) (hy : y.Valid p) (fg : x.f ≠ y.f) :
    x.spot p pat a s ≠ y.spot p pat a s := by
  intro eq
  have same : x.k = y.k := congrArg Spot.k eq
  rcases x with ⟨k,f,u⟩
  rcases y with ⟨l,g,w⟩
  change k = l at same
  subst l
  cases u <;> cases w <;> simp only [Valid] at hx hy
  · exact fg (corner_unique hx hy)
  · rw [spot_corner, spot_bank _ _ _ _ hy] at eq
    cases eq
  · rw [spot_bank _ _ _ _ hx, spot_corner] at eq
    cases eq
  · rw [spot_bank _ _ _ _ hx, spot_bank _ _ _ _ hy] at eq
    exact portRank_ne pat hx hy fg (Mark.bank.inj (congrArg Spot.mark eq)).1

private theorem same_crossing (i : Fin 14) (a b : Bool) (ne : a ≠ b) :
    a = decide ((Mark.bank i a).index.val < (Mark.bank i b).index.val) := by
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_eq]
  cases a <;> cases b <;> simp [Mark.index] at ne ⊢ <;> omega

/-- A bank expression need not be a primary literal. Only its evaluated
side is used for the precedence test. -/
theorem prec_eval (keep : Agrees 1939 (primaryAssign pat) a)
    (hx : x.Valid p) (hy : y.Valid p) (same : x.k = y.k)
    (ne : x.spot p pat a s ≠ y.spot p pat a s) :
    (prec p x y).eval a s =
      decide ((x.spot p pat a s).slot.val < (y.spot p pat a s).slot.val) := by
  have localOrder := Spot.same_arm (s := x.spot p pat a s) (t := y.spot p pat a s) same
  simp only [localOrder]
  rcases x with ⟨k,f,u⟩
  rcases y with ⟨l,g,w⟩
  change k = l at same
  subst l
  cases u <;> cases w <;> simp only [Port.Valid] at hx hy
  · simp [prec, B.eval, Port.spot_corner]
  · rename_i b
    rw [Port.spot_corner, Port.spot_bank _ _ _ _ hy]
    change (!b.eval a s) = decide (Mark.corner.index.val < (Mark.bank _ (b.eval a s)).index.val)
    apply Bool.eq_iff_iff.mpr
    rw [decide_eq_true_eq]
    cases b.eval a s <;> simp [Mark.index]
    omega
  · rename_i u
    rw [Port.spot_bank _ _ _ _ hx, Port.spot_corner]
    change u.eval a s = decide ((Mark.bank _ (u.eval a s)).index.val < Mark.corner.index.val)
    apply Bool.eq_iff_iff.mpr
    rw [decide_eq_true_eq]
    cases u.eval a s <;> simp [Mark.index]
    omega
  · rename_i u b
    rw [Port.spot_bank _ _ _ _ hx, Port.spot_bank _ _ _ _ hy] at ne ⊢
    by_cases fg : f = g
    · subst g
      simp only [prec, ↓reduceIte, B.eval]
      apply same_crossing
      intro eq
      exact ne (by rw [eq])
    · simp only [prec, fg, ↓reduceIte, B.eval, E.eval, ordAlong_eval keep s hx hy fg]
      exact Mark.bank_order _ _ (portRank_ne pat hx hy fg) _ _

/-- An increasing pair of arm indices puts the whole open cyclic arc
inside the linearized nine-stretch boundary. The same-edge shortcut is
sound even for a leg on the chord's own edge if the ports differ. -/
theorem arc_eval (keep : Agrees 1939 (primaryAssign pat) a)
    (lt : c.x.k < c.y.k) (hx : c.x.Valid p) (hy : c.y.Valid p) (hq : q.Valid p)
    (xq : c.x.spot p pat a s ≠ q.spot p pat a s)
    (qy : q.spot p pat a s ≠ c.y.spot p pat a s) :
    (arc p c q).eval a s = inArc (c.x.spot p pat a s) (c.y.spot p pat a s)
      (q.spot p pat a s) := by
  let X := c.x.spot p pat a s
  let Y := c.y.spot p pat a s
  let Q := q.spot p pat a s
  rw [inArc_eq _ _ _ lt, arc]
  split
  · rename_i outside
    rcases outside with left | right
    · have back := Spot.arm_lt (s := Q) (t := X) left
      exact (decide_eq_false fun h => (back.not_ge h.1.le)).symm
    · have back := Spot.arm_lt (s := Y) (t := Q) right
      exact (decide_eq_false fun h => (back.not_ge h.2.le)).symm
  · split
    · rename_i mid
      exact (decide_eq_true ⟨Spot.arm_lt (s := X) (t := Q) mid.1,
        Spot.arm_lt (s := Q) (t := Y) mid.2⟩).symm
    · split
      · rename_i eq
        have right := Spot.arm_lt (s := Q) (t := Y) (show q.k < c.y.k from eq.symm ▸ lt)
        rw [prec_eval keep hx hq eq.symm xq]
        exact decide_eq_decide.mpr (and_iff_left right).symm
      · have eq : q.k = c.y.k := by grind
        have left := Spot.arm_lt (s := X) (t := Q) (show c.x.k < q.k from eq.symm ▸ lt)
        rw [prec_eval keep hq hy eq qy]
        exact decide_eq_decide.mpr (and_iff_right left).symm

theorem arc_eval_ne (keep : Agrees 1939 (primaryAssign pat) a) (s : Sides)
    (lt : c.x.k < c.y.k) (hx : c.x.Valid p) (hy : c.y.Valid p) (hq : q.Valid p)
    (xq : c.x.f ≠ q.f) (qy : q.f ≠ c.y.f) :
    (arc p c q).eval a s = inArc (c.x.spot p pat a s) (c.y.spot p pat a s)
      (q.spot p pat a s) :=
  arc_eval keep lt hx hy hq (Port.spot_ne pat a s hx hq xq) (Port.spot_ne pat a s hq hy qy)

/-- Spot equality can be checked without computing the crossing ranks.
In particular, when a query comes from the same edge on the same arm,
it suffices to compare the evaluated bank choices. -/
theorem Port.spot_eq_iff (pat : Pattern) (a : Assign) (s : Sides)
    (hx : x.Valid p) (hy : y.Valid p) :
    x.spot p pat a s = y.spot p pat a s ↔
      x.k = y.k ∧ x.f = y.f ∧ x.bank.map (E.eval a s) = y.bank.map (E.eval a s) := by
  have iff : x.spot p pat a s = y.spot p pat a s →
      x.k = y.k ∧ x.f = y.f := fun eq =>
    ⟨congrArg Spot.k eq, Classical.byContradiction fun ne => Port.spot_ne pat a s hx hy ne eq⟩
  by_cases same : x.k = y.k ∧ x.f = y.f
  · rcases x with ⟨i,f,u⟩
    rcases y with ⟨j,g,w⟩
    change i = j ∧ f = g at same
    obtain ⟨rfl, rfl⟩ := same
    cases u <;> cases w <;> simp only [Valid] at hx hy <;>
      simp [spot, hx, hy]
  · exact ⟨fun eq => (same (iff eq)).elim, fun eq => (same ⟨eq.1,eq.2.1⟩).elim⟩

end Db666.K13

import D2BandBanks
import D2BandTripod
import D2SpineChords

/-!
# D2-01. The crossing case for actual ports of a metric band

The contact on the spine determines the arm and the residual edge.
Distinct ports at the same crossing depart in opposite directions.
For different crossings on one arm we compare their contact times in
the direction of the cut, including reversal of the stored parameters.
-/

open Set
open scoped unitInterval

namespace Db666.D2Geometry

open D2Incidence D2Plane ContinuousCrossingOrder D2Orientation Theta2610Encoder KSignedSum

variable {S : S2JordanSchoenfliesModel} [TopologicalSpace S.Point]
variable {T : TopologicalS2Thrackle S theta2610SimpleGraph} {P : ParameterizedEdges T}
variable {D : PlanarDrawing P} {c : Cut theta2610SimpleGraph} {r : ℝ}

namespace BandPortAt

structure Cross (x : BandPortAt D c r) (e : Edge) (out : Bool) : Prop where
  arm : e = c.e1 ∨ e = c.e2
  hc : theta2610SimpleGraph.mustCross x.f e = true
  time : x.t = P.crossingParameter x.f e hc
  port : if out then x.t < x.z else x.z < x.t

namespace Cross

variable {x y : BandPortAt D c r} {e e' : Edge} {out out' : Bool}
variable (X : x.Cross e out)

def event : BandCrossing c e := ⟨x.f, x.fiber.residual, X.arm, X.hc⟩

noncomputable def ray (_ : x.Cross e out) (C : CrossBlocks D) : Plane :=
  if out then C.frames.ray x.f e else -C.frames.ray x.f e

def side (fn : Assign) : Bool := X.event.left fn out

theorem center (exactArcs : ExactArcs T) : x.i = X.event.spineTime P := by
  apply D.spine_injective exactArcs c
  rw [x.hit, X.time]
  exact X.event.center D

theorem endpoint : X.event.Endpoint D r out x.z := by
  obtain ⟨a, b, piece, mem⟩ := x.fiber.piece
  have timeEq : x.t = X.event.time P := X.time
  refine ⟨a, b, timeEq ▸ piece, ?_⟩
  have h := X.port
  rcases (piece.ports x.z mem).mp x.fiber.level with ⟨eq, _⟩ | ⟨eq, _⟩
  · split
    · rw [ite_eq_left ‹out = true›, eq] at h
      exact (h.not_ge piece.before).elim
    · exact eq
  · split
    · exact eq
    · rw [ite_eq_right ‹¬out = true›, eq] at h
      exact (h.not_ge piece.after).elim

private theorem half_location (c : Cut theta2610SimpleGraph)
    {e : Fin theta2610SimpleGraph.numEdges} (arm : e = c.e1 ∨ e = c.e2)
    {t : I} (ht : 0 < (t : ℝ) ∧ (t : ℝ) < 1) :
    (e = c.e1 ∧ 0 < bandTime c e t ∧ bandTime c e t < hubTime) ∨
    (e = c.e2 ∧ hubTime < bandTime c e t ∧ bandTime c e t < 1) := by
  let u := if bandForward c e then t else unitInterval.symm t
  have hu : 0 < (u : ℝ) ∧ (u : ℝ) < 1 := by
    unfold u
    split
    · exact ht
    · rw [unitInterval.coe_symm_eq]
      constructor <;> linarith [ht.1, ht.2]
  let k : I := if e = c.e1 then 0 else 1
  have value : (bandTime c e t : ℝ) = ((u : ℝ) + k) / 2 := rfl
  rcases arm with first | second
  · refine .inl ⟨first, ?_⟩
    change 0 < (bandTime c e t : ℝ) ∧ (bandTime c e t : ℝ) < 1 / 2
    rw [value, show k = 0 from ite_eq_left first]
    change 0 < ((u : ℝ) + 0) / 2 ∧ ((u : ℝ) + 0) / 2 < 1 / 2
    constructor <;> linarith [hu.1, hu.2]
  · refine .inr ⟨second, ?_⟩
    have ne : e ≠ c.e1 := fun eq => c.distinct (eq.symm.trans second)
    change 1 / 2 < (bandTime c e t : ℝ) ∧ (bandTime c e t : ℝ) < 1
    rw [value, show k = 1 from ite_eq_right ne]
    change 1 / 2 < ((u : ℝ) + 1) / 2 ∧ ((u : ℝ) + 1) / 2 < 1
    constructor <;> linarith [hu.1, hu.2]

include X

theorem location (exactArcs : ExactArcs T) :
    (e = c.e1 ∧ 0 < x.i ∧ x.i < hubTime) ∨
    (e = c.e2 ∧ hubTime < x.i ∧ x.i < 1) := by
  rw [X.center exactArcs]
  exact half_location c X.arm (P.crossingParameter_interior e x.f X.event.reverse)

theorem backward (exactArcs : ExactArcs T) (C : CrossBlocks D) {j : I} (h : j < x.i) :
    StartsToward (D.spine c) x.i j (-X.event.tangent C) := by
  rw [X.center exactArcs] at h ⊢
  exact X.event.spine_left C h

theorem forward (exactArcs : ExactArcs T) (C : CrossBlocks D) {j : I} (h : x.i < j) :
    StartsToward (D.spine c) x.i j (X.event.tangent C) := by
  rw [X.center exactArcs] at h ⊢
  exact X.event.spine_right C h

theorem depart (C : CrossBlocks D) : StartsToward (D.path x.f) x.t x.z (X.ray C) := by
  have timeEq : x.t = X.event.time P := X.time
  have h := X.port
  rw [timeEq] at h ⊢
  unfold ray
  split
  · rw [ite_eq_left ‹out = true›] at h
    exact X.event.residual_right C h
  · rw [ite_eq_right ‹¬out = true›] at h
    exact X.event.residual_left C h

theorem cycle_iff (C : CrossBlocks D) {fn : Assign} (keep : Agrees 1939 C.bandPrimary fn) :
    CycleCW (-X.event.tangent C) (X.ray C) (X.event.tangent C) ↔ X.side fn = true :=
  X.event.cycle_iff C keep out

theorem arm_eq (Y : y.Cross e' out') (exactArcs : ExactArcs T) (h : x.i = y.i) : e = e' := by
  have left := X.location exactArcs
  have right := Y.location exactArcs
  rw [h] at left
  rcases left with ⟨a, _, l⟩ | ⟨a, l, _⟩ <;> rcases right with ⟨b, _, m⟩ | ⟨b, m, _⟩
  · exact a.trans b.symm
  · exact (l.not_gt m).elim
  · exact (l.not_gt m).elim
  · exact a.trans b.symm

omit X in
private theorem event_ext {A B : BandCrossing c e} (h : A.f = B.f) : A = B := by
  cases A
  cases B
  congr

theorem same (Y : y.Cross e' out') (exactArcs : ExactArcs T)
    (h : x.i = y.i) (ne : x.point ≠ y.point) (C : CrossBlocks D) (fn : Assign) :
    e = e' ∧ x.f = y.f ∧ out = !out' ∧ X.side fn = !(Y.side fn) ∧
    X.ray C = -(Y.ray C) ∧ X.event.tangent C = Y.event.tangent C := by
  obtain rfl := X.arm_eq Y exactArcs h
  have times := (X.center exactArcs).symm.trans (h.trans (Y.center exactArcs))
  have edge : x.f = y.f := P.crossingParameter_injective e x.f y.f
    X.event.reverse Y.event.reverse (bandTime_injective c e times)
  have eq : X.event = Y.event := event_ext edge
  have opp : out = !out' := by
    apply Bool.eq_not_of_ne
    intro sameOut
    subst out'
    have endpointY := Y.endpoint
    rw [← eq] at endpointY
    have z := X.event.endpoint_unique X.endpoint endpointY
    apply ne
    unfold point
    rw [edge, z]
  refine ⟨rfl, edge, opp, ?_, ?_, congrArg (fun Z => Z.tangent C) eq⟩
  · unfold side
    rw [eq, opp]
    cases out' <;> simp [BandCrossing.left, D2Intervals.queryBank]
  · unfold ray
    rw [edge, opp]
    cases out' <;> simp

omit X in
private theorem time_lt (c : Cut theta2610SimpleGraph)
    (e : Fin theta2610SimpleGraph.numEdges) (a b : I) :
    bandTime c e a < bandTime c e b ↔ if bandForward c e then a < b else b < a := by
  let k : I := if e = c.e1 then 0 else 1
  let u (i : I) := if bandForward c e then i else unitInterval.symm i
  change ((u a : ℝ) + k) / 2 < ((u b : ℝ) + k) / 2 ↔ _
  rw [div_lt_div_iff_of_pos_right zero_lt_two, add_lt_add_iff_right]
  change u a < u b ↔ _
  cases h : bandForward c e <;> simp [u, h]

theorem ordinal (Y : y.Cross e out') (exactArcs : ExactArcs T) (ne : x.i ≠ y.i)
    {C : CrossBlocks D} {fn : Assign} (keep : Agrees 1939 C.bandPrimary fn) :
    x.i < y.i ↔ (ordAlong e (bandForward c e) x.f y.f).eval fn = true := by
  have diff : x.f ≠ y.f := by
    intro eq
    have ev : X.event = Y.event := event_ext eq
    apply ne
    rw [X.center exactArcs, Y.center exactArcs, ev]
  rw [X.center exactArcs, Y.center exactArcs]
  unfold BandCrossing.spineTime
  erw [time_lt c e]
  cases h : bandForward c e
  · simp only [Bool.false_eq_true, ite_false, ordAlong]
    erw [order_eval keep Y.event.reverse X.event.reverse diff.symm]
    change _ ↔ decide (P.crossingTime e y.f < P.crossingTime e x.f) = true
    erw [decide_eq_true_eq, P.crossingTime_eq_parameter e y.f Y.event.reverse,
      P.crossingTime_eq_parameter e x.f X.event.reverse]
    rfl
  · simp only [ite_true, ordAlong]
    erw [order_eval keep X.event.reverse Y.event.reverse diff]
    change _ ↔ decide (P.crossingTime e x.f < P.crossingTime e y.f) = true
    erw [decide_eq_true_eq, P.crossingTime_eq_parameter e x.f X.event.reverse,
      P.crossingTime_eq_parameter e y.f Y.event.reverse]
    rfl

end Cross
end BandPortAt
end Db666.D2Geometry

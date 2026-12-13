import D2PortCode

/-!
# D2-01. Reading crossing keys from the encoder literals

Two distinct ports on the same bank come from distinct residual edges.
The upper bank follows the cut direction. The lower bank uses the
reversed order literal. In either case the comparison agrees with the
finite position used by the interval clauses.
-/

namespace Db666.D2Geometry

open D2Incidence ContinuousCrossingOrder D2Orientation Theta2610Encoder KSignedSum

variable {S : S2JordanSchoenfliesModel} [TopologicalSpace S.Point]
variable {T : TopologicalS2Thrackle S theta2610SimpleGraph} {P : ParameterizedEdges T}
variable {D : PlanarDrawing P} {c : Cut theta2610SimpleGraph} {r : ℝ}
variable {x y : BandPortAt D c r} {C : CrossBlocks D} {fn : Assign}

namespace BandPortAt

private theorem key_eq_of_upper {a b : PortKey} (time : a.time = b.time)
    (upper : a.upper = b.upper) (rank : a.rank = b.rank) : a = b := by
  cases a
  cases b
  congr

variable {e e' : Edge} {b b' : Bool}

theorem Cross.key_eq_primary (X : x.Cross e b) (exactArcs : ExactArcs T)
    (keep : Agrees 1939 C.bandPrimary fn) : x.key fn = x.key C.bandPrimary := by
  refine key_eq_of_upper (a := x.key fn) (b := x.key C.bandPrimary) rfl ?_ rfl
  rw [X.key_side exactArcs, X.key_side exactArcs]
  have agree : Agrees 1939 C.bandPrimary C.bandPrimary := fun _ _ => rfl
  exact Bool.eq_iff_iff.mpr ((X.cycle_iff C keep).symm.trans (X.cycle_iff C agree))

/-- Terminal keys are independent of the assignment. At a crossing, the
primary assignment determines the bank and every extension preserves it. -/
theorem key_eq_primary (x : BandPortAt D c r) (exactArcs : ExactArcs T)
    (keep : Agrees 1939 C.bandPrimary fn) : x.key fn = x.key C.bandPrimary := by
  rcases x.cases_at exactArcs with X | X | X | ⟨_, _, X⟩
  · simp [key, X.first exactArcs]
  · simp [key, X.last exactArcs]
  · simp [key, X.hub exactArcs, hubTime_pos.ne', hubTime_lt_one.ne]
  · exact X.key_eq_primary exactArcs keep

private theorem bank_arm {e e' : Fin theta2610SimpleGraph.numEdges}
    (first : e = c.e1 ∨ e = c.e2) (second : e' = c.e1 ∨ e' = c.e2) {s : Bool}
    (h : armBank c e s = armBank c e' s) : e = e' := by
  rcases first with rfl | rfl <;> rcases second with rfl | rfl
  · rfl
  · cases s <;> simp [armBank, c.distinct.symm] at h
  · cases s <;> simp [armBank, c.distinct.symm] at h
  · rfl

private theorem event_eq {u v : BandCrossing c e} (same : u.f = v.f) : u = v := by
  cases u
  cases v
  congr

theorem Cross.same_bank (X : x.Cross e b) (Y : y.Cross e' b')
    (exactArcs : ExactArcs T) (keep : Agrees 1939 C.bandPrimary fn)
    (slot : (x.key fn).slot = (y.key fn).slot) (ne : x.point ≠ y.point) :
    e = e' ∧ x.f ≠ y.f ∧ X.side fn = Y.side fn ∧
      ((x.key fn).lt (y.key fn) ↔
        if X.side fn then (ordAlong e (bandForward c e) x.f y.f).eval fn = true
        else (ordAlong e (bandForward c e) y.f x.f).eval fn = true) := by
  have side : X.side fn = Y.side fn := by
    rw [← X.key_side exactArcs, ← Y.key_side exactArcs, Bool.eq_iff_iff,
      PortKey.upper_iff_slot (x.key_valid fn), PortKey.upper_iff_slot (y.key_valid fn), slot]
  have arm : e = e' := by
    have equal := slot
    rw [X.key_slot exactArcs, Y.key_slot exactArcs, side] at equal
    exact bank_arm X.arm Y.arm equal
  subst e'
  have times : x.i ≠ y.i := by
    intro h
    have opp := (X.same Y exactArcs h ne C fn).2.2.2.1
    rw [side] at opp
    simp at opp
  refine ⟨rfl, ?_, side, ?_⟩
  · intro eq
    have ev : X.event = Y.event := event_eq eq
    apply times
    rw [X.center exactArcs, Y.center exactArcs, ev]
  · rw [PortKey.lt_iff_slot (x.key_valid fn) (y.key_valid fn), X.key_side exactArcs,
      key_time, key_time]
    simp only [slot, lt_self_iff_false, false_or, true_and, times, false_and, or_false]
    split
    · exact X.ordinal Y exactArcs times keep
    · exact Y.ordinal X exactArcs times.symm keep

private theorem position_iff (s : D2Intervals.Side) (left : Bool) (i j : Fin 18) :
    D2Intervals.position s ⟨some left, i⟩ < D2Intervals.position s ⟨some left, j⟩ ↔
      if left then i.val < j.val else j.val < i.val := by
  cases s <;> cases left <;> simp [D2Intervals.position] <;> omega

/-- The encoder positions start at bank 6. This change of origin leaves
the strict comparison inside a single bank unchanged. -/
theorem Cross.key_lt_iff_position (X : x.Cross e b) (Y : y.Cross e' b')
    (exactArcs : ExactArcs T) (keep : Agrees 1939 C.bandPrimary fn)
    (slot : (x.key fn).slot = (y.key fn).slot) (ne : x.point ≠ y.point) :
    (x.key fn).lt (y.key fn) ↔
      X.event.position C fn b < Y.event.position C fn b' := by
  obtain ⟨rfl, diff, side, order⟩ := X.same_bank Y exactArcs keep slot ne
  change X.event.left fn b = Y.event.left fn b' at side
  rw [order]
  unfold BandCrossing.position
  rw [← side, position_iff]
  unfold Cross.side
  split
  · erw [ordAlong_rank keep _ X.event.reverse Y.event.reverse diff, decide_eq_true_eq]
    rfl
  · erw [ordAlong_rank keep _ Y.event.reverse X.event.reverse diff.symm, decide_eq_true_eq]
    rfl

end BandPortAt
end Db666.D2Geometry

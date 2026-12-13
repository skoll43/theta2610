import D2SystemTurns
import D2GermPoles
import D2TripodGerm

/-!
# Pole turns of a marked system of continuous arcs

At each pole the test uses three outgoing half-gaps of the original
system. A polygonal replacement with the same turns passes the local
chord tests with the same choice of reflection at both poles.
-/

open Set Filter Topology
open scoped unitInterval

namespace Db666.D2Geometry.ArcSystem

open D2Plane

variable (A : ArcSystem (Fin 18))

private theorem terminal_arm_exists (v : Fin 17) (e : Fin 18) :
    ∃ i : A.Arm, i.gap.e = e ∧ i.start = terminalTime theta2610SimpleGraph v e := by
  rcases terminalTime_end theta2610SimpleGraph v e with first | last
  · obtain ⟨g, edge, atZero⟩ := A.cover e 0
    exact ⟨⟨g, false⟩, edge.symm, (le_antisymm atZero.1 unitInterval.nonneg').trans first.symm⟩
  · obtain ⟨g, edge, atOne⟩ := A.cover e 1
    exact ⟨⟨g, true⟩, edge.symm, (le_antisymm unitInterval.le_one' atOne.2).trans last.symm⟩

noncomputable def terminalArm (v : Fin 17) (e : Fin 18) : A.Arm :=
  (A.terminal_arm_exists v e).choose

theorem terminalArm_edge (v : Fin 17) (e : Fin 18) : (A.terminalArm v e).gap.e = e :=
  (A.terminal_arm_exists v e).choose_spec.1

theorem terminalArm_start (v : Fin 17) (e : Fin 18) :
    (A.terminalArm v e).start = terminalTime theta2610SimpleGraph v e :=
  (A.terminal_arm_exists v e).choose_spec.2

theorem terminalArm_root (v : Fin 17) (e : Fin 18) :
    (A.terminalArm v e).path A.f 0 = A.f e (terminalTime theta2610SimpleGraph v e) := by
  rw [Arm.path_zero, A.terminalArm_edge, A.terminalArm_start]

/-- Distinct incident edges at the same root already give a tripod.
The sign of its turn remains to be tested. -/
theorem terminal_tripod (v : Fin 17) (e d g : Fin 18)
    (ed : e ≠ d) (dg : d ≠ g) (ge : g ≠ e)
    (first : A.f e (terminalTime theta2610SimpleGraph v e) =
      A.f d (terminalTime theta2610SimpleGraph v d))
    (second : A.f d (terminalTime theta2610SimpleGraph v d) =
      A.f g (terminalTime theta2610SimpleGraph v g)) :
    Tripod ((A.terminalArm v e).path A.f) ((A.terminalArm v d).path A.f)
      ((A.terminalArm v g).path A.f) := by
  have inj : Function.Injective (A.terminalArm v) :=
    Function.LeftInverse.injective (g := fun i : A.Arm => i.gap.e) (A.terminalArm_edge v)
  refine Arm.tripod _ _ _ (inj.ne ed) (inj.ne dg) (inj.ne ge) ?_ ?_
  · rw [A.terminalArm_root, A.terminalArm_root, first]
  · rw [A.terminalArm_root, A.terminalArm_root, second]

/-- The order of the last two arms follows the convention of PoleOrder. -/
def PoleTurn (mirror : Bool) (v : Fin 17) (e d g : Fin 18) : Prop :=
  ∃ a : Tripod ((A.terminalArm v e).path A.f)
      ((A.terminalArm v (if mirror then d else g)).path A.f)
      ((A.terminalArm v (if mirror then g else d)).path A.f), 0 < a.turn

def TurnPoles (mirror : Bool) : Prop :=
  A.PoleTurn mirror 0 0 2 8 ∧ A.PoleTurn mirror 1 1 17 7

private theorem near_neighbour {f : I → Plane} {t w : I} (hw : Neighbour f t w) :
    ∀ᶠ z in 𝓝 t, z ≠ t → Neighbour f t z := by
  rcases hw with ⟨rfl, pos, p, v, line⟩ | ⟨rfl, lt, p, v, line⟩
  · filter_upwards [Iio_mem_nhds pos] with z hz ne
    exact .inl ⟨rfl, unitInterval.nonneg'.lt_of_ne ne.symm, p, v,
      fun x hx => line x ⟨hx.1, hx.2.trans hz.le⟩⟩
  · filter_upwards [Ioi_mem_nhds lt] with z hz ne
    exact .inr ⟨rfl, unitInterval.le_one'.lt_of_ne ne, p, v,
      fun x hx => line x ⟨hz.le.trans hx.1, hx.2⟩⟩

variable {f : Fin 18 → I → Plane}

/-- A single nonzero direction serves both the retimed half-gap and
the short chords in the original parameter of its edge. -/
theorem terminal_direction (v : Fin 17) (e : Fin 18)
    (poly : Nonempty (Polyline (f e))) (inj : Function.Injective (f e)) :
    ∃ p : Plane, p ≠ 0 ∧ StartsToward ((A.terminalArm v e).path f) 0 1 p ∧
      ∀ᶠ t in 𝓝[>] (0 : I), ∃ s : ℝ, 0 < s ∧ shortChord f v e t = s • p := by
  let u := terminalTime theta2610SimpleGraph v e
  obtain ⟨poly⟩ := poly
  obtain ⟨w, hw⟩ := poly.neighbour (terminalTime_end theta2610SimpleGraph v e)
  have ne : w ≠ u := by
    rcases hw with ⟨start, pos, _⟩ | ⟨stop, lt, _⟩
    · exact pos.ne'.trans_eq start.symm
    · exact lt.ne.trans_eq stop.symm
  have germ : ∀ᶠ z in 𝓝 u, z ≠ u →
      ∃ s : ℝ, 0 < s ∧ f e z - f e u = s • (f e w - f e u) := by
    filter_upwards [near_neighbour hw] with z hz away using hw.parallel (hz away)
  refine ⟨_, sub_ne_zero.mpr (inj.ne ne), ?_, ?_⟩
  · apply Arm.toward
    rw [A.terminalArm_edge, A.terminalArm_start]
    filter_upwards [germ] with t ht _ away using ht away
  · rcases terminalTime_end theta2610SimpleGraph v e with first | last
    · have start : u = 0 := first
      rw [start] at germ
      filter_upwards [eventually_nhdsWithin_of_eventually_nhds germ, self_mem_nhdsWithin]
        with t ht pos
      rw [shortChord, first, ite_eq_left rfl, start]
      exact ht (show (0 : I) < t from pos).ne'
    · have stop : u = 1 := last
      rw [stop] at germ
      have rev : Tendsto unitInterval.symm (𝓝[>] (0 : I)) (𝓝 (1 : I)) := by
        rw [← unitInterval.symm_zero]
        exact tendsto_nhdsWithin_of_tendsto_nhds (unitInterval.continuous_symm.tendsto _)
      filter_upwards [rev.eventually germ, self_mem_nhdsWithin] with t ht pos
      rw [shortChord, last, ite_eq_right one_ne_zero, stop]
      have less : unitInterval.symm t < 1 := by
        simpa using unitInterval.symm_lt_symm.mpr (show (0 : I) < t from pos)
      exact ht less.ne

private theorem order_of_turn {mirror : Bool} {v : Fin 17} {e d g : Fin 18}
    (h : A.PoleTurn mirror v e d g) (same : A.SameTurns f)
    (poly : ∀ i, Nonempty (Polyline (f i))) (inj : ∀ i, Function.Injective (f i)) :
    ∀ᶠ t in 𝓝[>] (0 : I), PoleOrder mirror (shortChord f v e t)
      (shortChord f v d t) (shortChord f v g t) := by
  obtain ⟨p, _, dp, sp⟩ := A.terminal_direction v e (poly e) (inj e)
  obtain ⟨q, _, dq, sq⟩ := A.terminal_direction v d (poly d) (inj d)
  obtain ⟨w, _, dw, sw⟩ := A.terminal_direction v g (poly g) (inj g)
  have order : PoleOrder mirror p q w := by
    obtain ⟨a, pos⟩ := h
    obtain ⟨b, eq⟩ := same _ _ _ a
    have positive : 0 < b.turn := pos.trans_eq eq.symm
    cases mirror
    · exact (b.germ_turn dp dw dq).mp positive
    · exact (b.germ_turn dp dq dw).mp positive
  filter_upwards [sp, sq, sw] with t hp hq hw
  obtain ⟨_, ap, ep⟩ := hp
  obtain ⟨_, aq, eq⟩ := hq
  obtain ⟨_, aw, ew⟩ := hw
  rw [ep, eq, ew]
  exact order.scale ap aq aw

theorem poles_of_turns (A : ArcSystem (Fin 18)) {mirror : Bool} (h : A.TurnPoles mirror)
    {f : Fin 18 → I → Plane} (same : A.SameTurns f)
    (poly : ∀ e, Nonempty (Polyline (f e))) (inj : ∀ e, Function.Injective (f e)) :
    LocalPoles mirror f :=
  (A.order_of_turn h.1 same poly inj).and (A.order_of_turn h.2 same poly inj)

end Db666.D2Geometry.ArcSystem

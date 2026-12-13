import D2ConcreteTheta
import SphereMirror

/-!
# Choosing the orientation of a plane chart at a pole of Θ

Changing charts by reflection preserves the parameter mesh. At an
endpoint there is exactly one outgoing gap on each incident edge.
Consequently reflection carries each selected half-gap to the corresponding
half-gap, even though the choice of arm is noncomputable.
-/

open Set
open scoped unitInterval

namespace Db666.D2Geometry

open D2Plane D2Incidence ContinuousCrossingOrder

private theorem unique_stop {s : Finset I} {t u w : I} (ht : t = 0 ∨ t = 1)
    (h : Consecutive s t u ∨ Consecutive s u t)
    (k : Consecutive s t w ∨ Consecutive s w t) : u = w := by
  have impossible {x y : I} (hx : x < t) (hy : t < y) : False :=
    ht.elim (fun eq => hx.not_ge (eq.trans_le unitInterval.nonneg'))
      (fun eq => hy.not_ge (unitInterval.le_one'.trans_eq eq.symm))
  rcases h with a | a <;> rcases k with b | b
  · exact le_antisymm
      (le_of_not_gt fun h => a.2.2.2 _ b.2.1 ⟨b.2.2.1, h⟩)
      (le_of_not_gt fun h => b.2.2.2 _ a.2.1 ⟨a.2.2.1, h⟩)
  · exact (impossible b.2.2.1 a.2.2.1).elim
  · exact (impossible a.2.2.1 b.2.2.1).elim
  · exact le_antisymm
      (le_of_not_gt fun h => b.2.2.2 _ a.1 ⟨h, a.2.2.1⟩)
      (le_of_not_gt fun h => a.2.2.2 _ b.1 ⟨h, b.2.2.1⟩)

namespace ArcSystem

variable (A B : ArcSystem (Fin 18))

private theorem terminal_seq (v : Fin 17) (e : Fin 18) :
    let t := terminalTime theta2610SimpleGraph v e
    let z := (A.terminalArm v e).stop
    Consecutive (A.mesh e) t z ∨ Consecutive (A.mesh e) z t := by
  dsimp only
  rw [← A.terminalArm_start]
  have seq := (A.terminalArm v e).gap.seq
  rw [A.terminalArm_edge] at seq
  unfold Arm.start Arm.stop
  split
  · exact .inr seq
  · exact .inl seq

theorem terminal_time_eq (same : A.mesh = B.mesh) (v : Fin 17) (e : Fin 18) :
    (A.terminalArm v e).time = (B.terminalArm v e).time := by
  have first := A.terminal_seq v e
  rw [same] at first
  have stop := unique_stop (terminalTime_end theta2610SimpleGraph v e) first (B.terminal_seq v e)
  funext t
  apply Subtype.ext
  simp only [Arm.time, A.terminalArm_start, B.terminalArm_start, stop]

end ArcSystem

namespace PlaneFamily

variable {S : S2JordanSchoenfliesModel} [TopologicalSpace S.Point]
variable {T : TopologicalS2Thrackle S theta2610SimpleGraph} {P : ParameterizedEdges T}
variable (A : PlaneFamily P) (h : ExactArcs T)

noncomputable def reflect : PlaneFamily P where
  ψ := A.ψ.trans (Homeomorph.onePointCongr M)
  path e := M ∘ A.path e
  realize e t := by
    rw [Homeomorph.trans_apply, A.realize, Homeomorph.onePointCongr_apply, OnePoint.map_some]
    rfl

theorem reflect_terminal (v : Fin 17) (e : Fin 18) :
    ((A.reflect.system h).terminalArm v e).path (A.reflect.system h).f =
      M ∘ ((A.system h).terminalArm v e).path (A.system h).f := by
  funext t
  erw [Function.comp_apply, ArcSystem.Arm.path, ArcSystem.Arm.path,
    ArcSystem.terminalArm_edge, ArcSystem.terminalArm_edge,
    ArcSystem.terminal_time_eq (A.reflect.system h) (A.system h) rfl]
  rfl

private theorem swap {f g k : I → Plane} (a : Tripod f g k) : Tripod f k g := by
  have rev {u w : I → Plane} (h : Fork u w) : Fork w u :=
    ⟨h.1.symm, fun t z eq => (h.2 z t eq.symm).symm⟩
  exact ⟨a.first, a.third, a.second, rev a.hf, rev a.gh, rev a.fg⟩

theorem reflect_poleTurn {m : Bool} {v : Fin 17} {e d g : Fin 18}
    (turn : (A.system h).PoleTurn m v e d g) :
    (A.reflect.system h).PoleTurn (!m) v e d g := by
  obtain ⟨a, pos⟩ := turn
  have good : 0 < (swap a.mirror).turn := by
    rw [a.mirror.swap_turn, a.mirror_turn, neg_neg]
    exact pos
  unfold ArcSystem.PoleTurn
  rw [A.reflect_terminal h, A.reflect_terminal h, A.reflect_terminal h]
  cases m <;> exact ⟨_, good⟩

theorem reflect_turnPoles {m : Bool} (poles : (A.system h).TurnPoles m) :
    (A.reflect.system h).TurnPoles (!m) :=
  ⟨A.reflect_poleTurn h poles.1, A.reflect_poleTurn h poles.2⟩

private theorem root_eq {v : Fin 17} {e d : Fin 18}
    (he : Incident theta2610SimpleGraph e v) (hd : Incident theta2610SimpleGraph d v) :
    (A.system h).f e (terminalTime theta2610SimpleGraph v e) =
      (A.system h).f d (terminalTime theta2610SimpleGraph v d) :=
  A.path_eq.mpr ((terminal_pos P he).trans (terminal_pos P hd).symm)

theorem poleTurn_unique {m n : Bool} {v : Fin 17} {e d g : Fin 18}
    (u : (A.system h).PoleTurn m v e d g)
    (w : (A.system h).PoleTurn n v e d g) : m = n := by
  have no {f j k : I → Plane} (a : Tripod f j k) (b : Tripod f k j)
      (ha : 0 < a.turn) (hb : 0 < b.turn) : False :=
    (neg_neg_of_pos ha).not_ge (hb.le.trans_eq (a.swap_turn b))
  obtain ⟨a, ha⟩ := u
  obtain ⟨b, hb⟩ := w
  cases m <;> cases n <;> first | rfl | exact (no a b ha hb).elim

/-- A genuine tripod has exactly one positive order. -/
theorem poleTurn_exists {v : Fin 17} {e d g : Fin 18}
    (ed : e ≠ d) (dg : d ≠ g) (ge : g ≠ e)
    (he : Incident theta2610SimpleGraph e v) (hd : Incident theta2610SimpleGraph d v)
    (hg : Incident theta2610SimpleGraph g v) :
    ∃ m, (A.system h).PoleTurn m v e d g := by
  have a := (A.system h).terminal_tripod v e d g ed dg ge
    (A.root_eq h he hd) (A.root_eq h hd hg)
  rcases lt_or_gt_of_ne a.turn_ne_zero with neg | pos
  · have positive : 0 < (swap a).turn := by rw [a.swap_turn]; exact neg_pos.mpr neg
    exact ⟨false, _, positive⟩
  · exact ⟨true, a, pos⟩

theorem pole_dichotomy : ∃ m, (A.system h).PoleTurn m 0 0 2 8 :=
  A.poleTurn_exists h (by decide) (by decide) (by decide) (.inl rfl) (.inl rfl) (.inl rfl)

theorem second_pole_dichotomy : ∃ m, (A.system h).PoleTurn m 1 1 17 7 :=
  A.poleTurn_exists h (by decide) (by decide) (by decide) (.inr rfl) (.inr rfl) (.inr rfl)

theorem choose_pole :
    ∃ B : PlaneFamily P, (B = A ∨ B = A.reflect) ∧ (B.system h).PoleTurn false 0 0 2 8 := by
  obtain ⟨m, turn⟩ := A.pole_dichotomy h
  cases m
  · exact ⟨A, .inl rfl, turn⟩
  · exact ⟨A.reflect, .inr rfl, A.reflect_poleTurn h turn⟩

/-- If the two pole tests agree, one choice normalizes both. -/
theorem choose_poles {m : Bool} (poles : (A.system h).TurnPoles m) :
    ∃ B : PlaneFamily P, (B = A ∨ B = A.reflect) ∧ (B.system h).TurnPoles false := by
  cases m
  · exact ⟨A, .inl rfl, poles⟩
  · exact ⟨A.reflect, .inr rfl, A.reflect_turnPoles h poles⟩

end PlaneFamily
end Db666.D2Geometry

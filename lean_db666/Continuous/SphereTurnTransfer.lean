import SphereCut
import SpherePoleChoice

/-!
# Reading continuous pole turns from a polygonal representative

The chosen terminal arm travels along the germ of the terminal affine
block. Its direction is therefore the terminal chord. The representative
preserves the tripod turn, so the chord order determines the original
turn whenever the incident arms form a tripod.
-/

namespace Db666.D2Geometry.PlaneFamily

open ContinuousCrossingOrder D2Plane

variable {S : S2JordanSchoenfliesModel} [TopologicalSpace S.Point]
variable {T : TopologicalS2Thrackle S theta2610SimpleGraph} {P : ParameterizedEdges T}
variable (A : PlaneFamily P) (h : ExactArcs T)
variable {ε : ℝ} {R : Redraw P} {D : PlanarDrawing R.edges}

private theorem terminal_chord (paths : D.path = R.F) (v : Fin 17) (e : Fin 18) :
    StartsToward (((A.system h).terminalArm v e).path R.F) 0 1 (D.thetaChord v e) := by
  apply ArcSystem.Arm.toward
  erw [ArcSystem.terminalArm_edge, ArcSystem.terminalArm_start, ← paths]
  exact D.starts_terminal v e _

theorem order_of_turn (rep : A.Represents h R ε) (paths : D.path = R.F)
    {m : Bool} {v : Fin 17} {e d g : Fin 18}
    (pole : (A.system h).PoleTurn m v e d g) :
    PoleOrder m (D.thetaChord v e) (D.thetaChord v d) (D.thetaChord v g) := by
  obtain ⟨a, pos⟩ := pole
  obtain ⟨b, turn⟩ := rep.turns _ _ _ a
  have positive : 0 < b.turn := pos.trans_eq turn.symm
  have dir := A.terminal_chord h paths v
  cases m
  · exact (b.germ_turn (dir e) (dir g) (dir d)).mp positive
  · exact (b.germ_turn (dir e) (dir d) (dir g)).mp positive

theorem first_of_turn (rep : A.Represents h R ε) (paths : D.path = R.F)
    (pole : (A.system h).PoleTurn (extractTheta2610PoleBits T).1 0 0 2 8) :
    D.FirstPole :=
  A.order_of_turn h rep paths pole

private theorem same_order {m n : Bool} {p q w : Plane}
    (h : PoleOrder m p q w) (k : PoleOrder n p q w) : m = n := by
  cases m <;> cases n
  · rfl
  · exact (CycleCW.asymm (show CycleCW p w q from h) k).elim
  · exact (CycleCW.asymm (show CycleCW p q w from h) k).elim
  · rfl

theorem turns_of_poles (rep : A.Represents h R ε) (paths : D.path = R.F) (poles : D.Poles) :
    (A.system h).TurnPoles (extractTheta2610PoleBits T).1 := by
  obtain ⟨m, first⟩ := A.pole_dichotomy h
  obtain ⟨n, last⟩ := A.second_pole_dichotomy h
  have fm : m = (extractTheta2610PoleBits T).1 :=
    same_order (A.order_of_turn h rep paths first) poles.1
  have ln : n = (extractTheta2610PoleBits T).1 :=
    same_order (A.order_of_turn h rep paths last) poles.2
  exact ⟨fm ▸ first, ln ▸ last⟩

end Db666.D2Geometry.PlaneFamily

import Db666Verify.ThetaLpsParity
import Db666Verify.D2Corners
import Db666Verify.D2Incidence

/-!
For Θ(2,6,10) in rotation class rot1, the two poles have opposite
cyclic orientations. A single reflection bit therefore recovers the
rotation at every vertex. The list successor is compared with the
extracted permutation on all 36 original darts.
-/

namespace Db666.D2ThetaRotation

open D2Incidence D2Corners

def incident (u : Fin 17) : List (Fin 18) :=
  (List.finRange 18).filter fun e =>
    let (t, h) := theta2610SimpleGraph.endpoints e
    t == u || h == u

def rotation (mirrored : Bool) (u : Fin 17) : List (Fin 18) :=
  let rot := if u == 1 then [1, 17, 7] else incident u
  if mirrored then rot.reverse else rot

theorem rotation_nodup (mirrored : Bool) (u : Fin 17) : (rotation mirrored u).Nodup := by
  revert mirrored u
  decide

theorem rotation_length (mirrored : Bool) (u : Fin 17) :
    (rotation mirrored u).length = if u = 0 ∨ u = 1 then 3 else 2 := by
  revert mirrored u
  decide

theorem mem_incident_iff (u : Fin 17) (e : Fin 18) :
    e ∈ incident u ↔ Incident theta2610SimpleGraph e u := by
  rw [incident, List.mem_filter, and_iff_right (List.mem_finRange e)]
  simp only [Incident, Bool.or_eq_true]
  exact or_congr (beq_iff_eq.trans eq_comm) (beq_iff_eq.trans eq_comm)

theorem mem_rotation_iff (mirrored : Bool) (u : Fin 17) (e : Fin 18) :
    e ∈ rotation mirrored u ↔ Incident theta2610SimpleGraph e u := by
  rw [← mem_incident_iff]
  have perm : (rotation mirrored u).Perm (incident u) := by
    have pole : ([1, 17, 7] : List (Fin 18)).Perm (incident 1) := by
      rw [show incident 1 = [1, 7, 17] by decide]
      exact (List.Perm.swap ..).cons 1
    unfold rotation
    by_cases h : u = 1
    · subst u
      cases mirrored
      · exact pole
      · exact (List.reverse_perm _).trans pole
    · cases mirrored <;> simp [h, List.reverse_perm]
  exact perm.mem_iff

private theorem two_le_length (mirrored : Bool) (u : Fin 17) :
    2 ≤ (rotation mirrored u).length := by
  rw [rotation_length]
  split <;> decide

/-- The counterclockwise step at the incident edge e. -/
def nextEdge (mirrored : Bool) (u : Fin 17) (e : Fin 18) : Fin 18 :=
  let rot := rotation mirrored u
  rot[(rot.idxOf e + 1) % rot.length]'(Nat.mod_lt _
    (Nat.lt_of_lt_of_le (by decide : 0 < 2) (two_le_length mirrored u)))

/-- The final step of a clockwise scan excluding its starting edge is
the counterclockwise successor of that edge. -/
theorem corner_last (mirrored : Bool) (u : Fin 17) (e : Fin 18)
    (he : Incident theta2610SimpleGraph e u) :
    (cornerListCW (rotation mirrored u) e).getLast? = some (nextEdge mirrored u e) := by
  have ha := (mem_rotation_iff mirrored u e).mpr he
  have len := two_le_length mirrored u
  have hj : (cornerListCW (rotation mirrored u) e).length - 1 <
      (cornerListCW (rotation mirrored u) e).length := by
    rw [corner_length ha]
    omega
  rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem hj, corner_get ha hj]
  unfold nextEdge
  congr 2
  rw [corner_length ha]
  congr 1
  omega

/-- Repack the successor edge at the same endpoint vertex. -/
def nextDart (mirrored : Bool) (d : Fin 36) : Fin 36 :=
  let u := origDartVert theta2610SimpleGraph d
  let e := nextEdge mirrored u (unpackOrigDart (m := 18) d).1
  packOrigDart (e, decide ((theta2610SimpleGraph.endpoints e).2 = u))

private theorem nextDart_table (mirrored : Bool) (d : Fin 36) :
    (nextDart mirrored d).val = (thetaPoleRotation mirrored (!mirrored))[d.val]! := by
  cases mirrored <;> revert d <;> decide

variable {S : S2JordanSchoenfliesModel} (T : TopologicalS2Thrackle S theta2610SimpleGraph)

theorem origSigmaFin_rotation (hrot : theta2610RotOf T = .rot1) (d : Fin 36) :
    T.origSigmaFin d = nextDart (extractTheta2610PoleBits T).1 d := by
  have opp : (extractTheta2610PoleBits T).2 = !(extractTheta2610PoleBits T).1 := by
    unfold theta2610RotOf at hrot
    cases h : extractTheta2610PoleBits T with
    | mk a b => cases a <;> cases b <;> simp [h] at hrot ⊢
  apply Fin.ext
  rw [extractTheta2610_matches_poleRotation, opp, nextDart_table]

theorem origSigmaFin_rotation_iff (hrot : theta2610RotOf T = .rot1) (mirrored : Bool) :
    (∀ d : Fin 36, T.origSigmaFin d = nextDart mirrored d) ↔
      mirrored = (extractTheta2610PoleBits T).1 := by
  constructor
  · intro h
    have unique : ∀ a b : Bool, nextDart a 0 = nextDart b 0 → a = b := by decide
    exact unique _ _ ((h 0).symm.trans (origSigmaFin_rotation T hrot 0))
  · rintro rfl
    exact origSigmaFin_rotation T hrot

theorem origSigmaFin_edge (hrot : theta2610RotOf T = .rot1) (d : Fin 36) :
    (unpackOrigDart (m := 18) (T.origSigmaFin d)).1 =
      nextEdge (extractTheta2610PoleBits T).1 (origDartVert theta2610SimpleGraph d)
        (unpackOrigDart (m := 18) d).1 := by
  rw [origSigmaFin_rotation T hrot, nextDart, unpack_packOrigDart]

/-- The clockwise corner list used by the cut test ends at the edge of
the actual successor dart in the drawing. -/
theorem origSigmaFin_corner (hrot : theta2610RotOf T = .rot1) (d : Fin 36) :
    (cornerListCW
      (rotation (extractTheta2610PoleBits T).1 (origDartVert theta2610SimpleGraph d))
      (unpackOrigDart (m := 18) d).1).getLast? =
      some (unpackOrigDart (m := 18) (T.origSigmaFin d)).1 := by
  rw [origSigmaFin_edge T hrot]
  apply corner_last
  unfold origDartVert Incident
  dsimp only
  split
  · exact .inr rfl
  · exact .inl rfl

end Db666.D2ThetaRotation

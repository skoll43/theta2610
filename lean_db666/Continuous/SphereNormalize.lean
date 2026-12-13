import SphereReverse
import SphereEuler

/-!
# Reversal without an Euler or pole-class hypothesis

The inverse rotation has the same Euler characteristic. On Θ(2,6,10)
reading the two reference darts in the inverse pole permutation complements
each pole bit independently.
-/

namespace Db666.D2Geometry

variable {S : S2JordanSchoenfliesModel} {G : SimpleGraphFin}

def reversed (T : TopologicalS2Thrackle S G) : TopologicalS2Thrackle S G :=
  reverseRotation T ((euler_inverse T.sigma T.sigmaInv T.sigma_left_inv T.sigma_right_inv).trans
    T.combMap_euler_chi)

theorem reversed_origSigmaFin (T : TopologicalS2Thrackle S G) (d : Fin (2 * G.numEdges)) :
    (reversed T).origSigmaFin (T.origSigmaFin d) = d :=
  reverseRotation_origSigmaFin T _ d

private theorem inverse_pole_table (u v : Bool × Bool)
    (first : (thetaPoleRotation v.1 v.2)[(thetaPoleRotation u.1 u.2)[0]!]! = 0)
    (second : (thetaPoleRotation v.1 v.2)[(thetaPoleRotation u.1 u.2)[3]!]! = 3) :
    v = (!u.1, !u.2) := by
  revert u v
  decide

variable (T : TopologicalS2Thrackle S theta2610SimpleGraph)

theorem reversed_bits :
    extractTheta2610PoleBits (reversed T) =
      (!(extractTheta2610PoleBits T).1, !(extractTheta2610PoleBits T).2) := by
  have table (d : Fin 36) :
      let u := extractTheta2610PoleBits T
      let v := extractTheta2610PoleBits (reversed T)
      (thetaPoleRotation v.1 v.2)[(thetaPoleRotation u.1 u.2)[d.val]!]! = d.val := by
    have undo := congrArg Fin.val (reversed_origSigmaFin T d)
    erw [extractTheta2610_matches_poleRotation (reversed T),
      extractTheta2610_matches_poleRotation T] at undo
    exact undo
  exact inverse_pole_table _ _ (table 0) (table 3)

theorem reversed_first :
    (extractTheta2610PoleBits (reversed T)).1 = !(extractTheta2610PoleBits T).1 :=
  congrArg Prod.fst (reversed_bits T)

theorem reversed_second :
    (extractTheta2610PoleBits (reversed T)).2 = !(extractTheta2610PoleBits T).2 :=
  congrArg Prod.snd (reversed_bits T)

theorem reversed_rot : theta2610RotOf (reversed T) = theta2610RotOf T := by
  unfold theta2610RotOf
  rw [reversed_bits]
  cases extractTheta2610PoleBits T with
  | mk a b => cases a <;> cases b <;> rfl

end Db666.D2Geometry

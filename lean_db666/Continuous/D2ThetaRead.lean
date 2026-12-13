import D2Rotations
import D2Reflection
import Db666Verify.D2ThetaRotation

/-!
# Θ(2,6,10). One primary assignment for all cut readings

The bit choosing the rotation is extracted from the drawing. The sign
table is computed in common local frames. The order of each crossing
comes from the stored edge parametrization. This file accounts for the
order CNF and the primary literals. Auxiliary clauses are separate.
-/

open Set
open scoped unitInterval

namespace Db666.D2Geometry

open D2Incidence D2Plane ContinuousCrossingOrder D2Orientation
open Theta2610Encoder KSignedSum D2ThetaRotation

variable {S : S2JordanSchoenfliesModel} [TopologicalSpace S.Point]
variable {T : TopologicalS2Thrackle S theta2610SimpleGraph}
variable {P : ParameterizedEdges T} {c : Cut theta2610SimpleGraph}
variable {A : Straight P c} {r : ℝ}

def thetaRotations (T : TopologicalS2Thrackle S theta2610SimpleGraph) :
    Rotations theta2610SimpleGraph where
  star := rotation (extractTheta2610PoleBits T).1
  nodup := rotation_nodup _
  incident := mem_rotation_iff _

/-- The sign selects a unique entry stretch and its opposite exit stretch.
Within a bank block compare the horizontal positions before reversing the
lower bank for the clockwise traversal. -/
structure LiteralReadings (A : Straight P c) (r : ℝ) (fn : Assign) : Prop where
  signs : ∀ i : BankContact A,
    ∃ a b, Piece (height ∘ A.edge i.e) r i.t a b ∧
      ∀ k, (A.edge i.e a ∈ stretch r k ↔
            k = bankIndex i.x ((sgnAlong i.e i.arm i.forward).eval fn)) ∧
           (A.edge i.e b ∈ stretch r k ↔
            k = bankIndex i.x (!((sgnAlong i.e i.arm i.forward).eval fn)))
  orders : ∀ i j : BankContact A, i.e ≠ j.e → i.arm = j.arm →
    ∀ a b l d z w, Piece (height ∘ A.edge i.e) r i.t a b →
      Piece (height ∘ A.edge j.e) r j.t l d →
      z ∈ Icc a b → height (A.edge i.e z) = r →
      w ∈ Icc l d → height (A.edge j.e w) = r →
      ∃ q₁ q₂, BankPort i.x r q₁ (A.edge i.e z) ∧ BankPort j.x r q₂ (A.edge j.e w) ∧
        q₁ ≠ q₂ ∧ ((ordAlong i.arm i.forward i.e j.e).eval fn = true ↔ q₁ < q₂)

theorem SignedCut.literals {F : Frames theta2610SimpleGraph} (d : SignedCut A r F.sign)
    (exactArcs : ExactArcs T) {fn : Assign}
    (keep : Agrees 1939 (primaryAssign (P.toCrossingPattern F.sign F.antisymm)) fn) :
    LiteralReadings A r fn := by
  refine ⟨d.sgnAlong exactArcs keep, ?_⟩
  intro i j hne same a b l u z w pi pj hz ez hw ew
  obtain ⟨q₁,q₂,h₁,h₂,ne,_,left,right⟩ :=
    d.regular.ordered.ordAlong i j exactArcs keep hne pi pj hz ez hw ew
  refine ⟨q₁,q₂,h₁,h₂,ne,?_⟩
  unfold BankContact.arm at same ⊢
  unfold BankContact.forward
  rcases i.interior with hi | hi <;> rcases j.interior with hj | hj
  · simpa only [ite_eq_left hi.2, sig1] using left hi.2 hj.2
  · rw [ite_eq_left hi.2, ite_eq_right hj.1.not_gt] at same
    exact (c.distinct same).elim
  · rw [ite_eq_right hi.1.not_gt, ite_eq_left hj.2] at same
    exact (c.distinct same.symm).elim
  · simpa only [ite_eq_right hi.1.not_gt, sig2] using right hi.1 hj.1

/-- Conditional bridge to the fixed graph. A single pair of positive
constants works for all cuts and all extensions of the primary assignment. -/
theorem theta_oriented (hrot : theta2610RotOf T = .rot1) (exactArcs : ExactArcs T)
    (F : Frames theta2610SimpleGraph) (charts : ∀ c, Straight P c)
    (frames : ∀ c, Compatible F (charts c))
    (stars : ∀ c, StarDirections (thetaRotations T) (charts c)) :
    let primary := primaryAssign (P.toCrossingPattern F.sign F.antisymm)
    (∀ d : Fin 36, T.origSigmaFin d = nextDart (extractTheta2610PoleBits T).1 d) ∧
    orderCNF.eval primary = true ∧
    ∃ (M : ℝ) (hm : 0 < M) (δ : ℝ), 0 < δ ∧
      ∀ r, 0 < r → r ≤ δ → ∀ c,
        OrientedCut (thetaRotations T) ((charts c).scale M hm) r F.sign ∧
        ∀ fn, Agrees 1939 primary fn → LiteralReadings ((charts c).scale M hm) r fn := by
  obtain ⟨M,hm,δ,hd,all⟩ :=
    simultaneous_oriented exactArcs (thetaRotations T) F charts frames stars
  refine ⟨origSigmaFin_rotation T hrot, primaryAssign_satisfies_orderCNF _, M,hm,δ,hd,?_⟩
  intro r hr hr' c
  have cut := all r hr hr' c
  exact ⟨cut,fun _ keep => cut.signed.literals (F := F) exactArcs keep⟩

end Db666.D2Geometry

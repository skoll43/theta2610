import WModel
import WFrontier
import WProof
import QAfter

/-! The chart that supplies the 172-leaf reduction also excludes leaf 23.
No comparison of a file with the generated clause array is required. -/

namespace Db666.ThetaT.LBatch.W

open D2Geometry SphereReduction KSignedSum Theta2610Encoder

theorem excludes {U : Drawing} {B : R3.Chart U} (ready : ThetaSym.Ready B)
    (parity : SatisfiesAllTris (primaryAssign (R3.read B)) graphs) {a : Assign}
    (keep : Agrees 1939 (primaryAssign (R3.read B)) a) :
    ¬ cubeSat a item.2 = true := by
  obtain ⟨b,hb,hs⟩ := assignment ready parity
  intro h
  exact contradicts hs (keep_cube (fun i hi => (hb i hi).trans (keep i hi).symm) h)

theorem survivor {U : Drawing} {B : R3.Chart U} (ready : ThetaSym.Ready B)
    (parity : SatisfiesAllTris (primaryAssign (R3.read B)) graphs) {a : Assign}
    (keep : Agrees 1939 (primaryAssign (R3.read B)) a)
    (sat : ThetaSym.fullPrefix.eval a = true) :
    ∃ p ∈ remaining, cubeSat a p.2 = true :=
  narrow (Q.survivor ready parity keep sat) (excludes ready parity keep)

end Db666.ThetaT.LBatch.W

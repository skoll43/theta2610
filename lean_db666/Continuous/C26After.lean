import C26Targets
import C26Proof
import C26Model

/-! One geometric refutation discharges block 26 and both of its leaves.
The next geometric model also satisfies the resulting five-literal cut. -/

namespace Db666.ThetaT.LBatch.C26

open D2Geometry SphereReduction KSignedSum Theta2610Encoder

theorem certified : Reuse.Excluded unitCube :=
  Reuse.of_table (table := table) signs.2.1 assignment contradicts

theorem excludes :
    Reuse.Excluded B.pair ∧ Reuse.Excluded B.left97.2 ∧ Reuse.Excluded B.right117.2 :=
  targets certified

theorem survivor {U : Drawing} {chart : R3.Chart U} (ready : ThetaSym.Ready chart)
    (parity : SatisfiesAllTris (primaryAssign (R3.read chart)) graphs) {a : Assign}
    (keep : Agrees 1939 (primaryAssign (R3.read chart)) a)
    (sat : ThetaSym.fullPrefix.eval a = true) :
    cut.eval a = true ∧ (∃ p ∈ remaining, cubeSat a p.2 = true) ∧ B.Covers blocks a :=
  restrict certified ready parity keep sat

end Db666.ThetaT.LBatch.C26

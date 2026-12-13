import LTheorem

/-! These signatures must continue to hold without an input-table hypothesis. -/

namespace Db666
open D2Geometry SphereReduction ThetaT.LBatch

example (U : TopologicalS2Thrackle Concrete.model theta2610SimpleGraph) :
    ∃ p ∈ pending, ∃ a : Assign, ThetaT.Model a ∧ cubeSat a p.2 = true :=
  Concrete.theta_reduced U

example (U : Drawing) {ws : List TCutWitness} (cuts : verifyAllTCuts ThetaT.graphs ws = true) :
    ∃ p ∈ pending, ∃ a, fastDbEval a (appendCubeUnitsFast (ThetaT.generated ws) p.2) :=
  Concrete.theta_pending U cuts

example (rest : ∀ p ∈ pending, ∃ ws : List TCutWitness,
    verifyAllTCuts ThetaT.graphs ws = true ∧
      ∀ a, ¬ fastDbEval a (appendCubeUnitsFast (ThetaT.generated ws) p.2)) :
    ¬ Nonempty Drawing := of_batches rest

#check D2Geometry.Concrete.theta_reduced
#check D2Geometry.Concrete.theta_pending
#check ThetaT.LBatch.of_batches
#check ThetaT.LBatch.of_pending_files
#check ThetaT.LBatch.partition
#check ThetaT.LBatch.direct_count
#check ThetaT.LBatch.references
#check ThetaT.LBatch.source_sizes
#check ThetaT.LBatch.source_unique
#check ThetaT.LBatch.reference_count
#check ThetaT.LBatch.verified_prefix
#check ThetaT.LBatch.claw_sat
#check ThetaT.LBatch.ready_sources
#check ThetaT.LBatch.inputsOK_of_claw_layout

end Db666

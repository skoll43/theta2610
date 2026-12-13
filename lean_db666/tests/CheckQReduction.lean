import QTheorem

/-! The only input to the concrete reduction is the spherical drawing. -/
namespace Db666

open D2Geometry ThetaT.LBatch

example (U : TopologicalS2Thrackle Concrete.model theta2610SimpleGraph) :
    ∃ p ∈ Q.remaining, ∃ a, ThetaT.Model a ∧ cubeSat a p.2 = true :=
  Concrete.theta_after_277 U

example : Q.remaining.length = 172 := Q.partition.2.2.2.1
example : 277 ∉ Q.remaining.map Prod.fst := Q.partition.2.2.2.2.2.1

#check D2Geometry.Concrete.theta_after_277
#check ThetaT.LBatch.Q.of_batches
#check ThetaT.LBatch.Q.of_files
#check ThetaT.LBatch.Q.partition
#check ThetaT.LBatch.Q.counts
#check ThetaT.LBatch.Q.assignment
#check ThetaT.LBatch.Q.contradicts
#check ThetaT.LBatch.Q.excludes
#check ThetaT.LRup.segment_sound

end Db666

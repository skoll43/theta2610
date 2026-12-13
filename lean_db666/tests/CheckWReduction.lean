import WTheorem

/-! The only input to the concrete reduction is the spherical drawing. -/
namespace Db666

open D2Geometry ThetaT.LBatch

example (U : TopologicalS2Thrackle Concrete.model theta2610SimpleGraph) :
    ∃ p ∈ W.remaining, ∃ a, ThetaT.Model a ∧ cubeSat a p.2 = true :=
  Concrete.theta_after_23 U

example : W.remaining.length = 171 := W.partition.2.2.2.1
example : 23 ∉ W.remaining.map Prod.fst := W.partition.2.2.2.2.2.1

#check D2Geometry.Concrete.theta_after_23
#check ThetaT.LBatch.W.of_batches
#check ThetaT.LBatch.W.of_files
#check ThetaT.LBatch.W.partition
#check ThetaT.LBatch.W.counts
#check ThetaT.LBatch.W.assignment
#check ThetaT.LBatch.W.contradicts
#check ThetaT.LBatch.W.excludes
#check ThetaT.LBatch.W.both_removed
#check ThetaT.LBatch.W.excluded_count
#check ThetaT.LBatch.W.exact_sources
#check ThetaT.LBatch.W.extend

end Db666

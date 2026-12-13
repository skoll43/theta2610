import BTheorem

namespace Db666

open D2Geometry ThetaT.LBatch

example (U : TopologicalS2Thrackle Concrete.model theta2610SimpleGraph) :
    ∃ c ∈ B.blocks, ∃ a, ThetaT.Model a ∧ cubeSat a c = true :=
  Concrete.theta_blocks64 U

example : B.blocks.length = 64 := B.optimal.2.1

example {cs} (h : B.Exact cs) : 64 ≤ cs.length := B.minimum h

example (a : Assign) (h : cubeSat a B.left97.2 = true ∨ cubeSat a B.right117.2 = true) :
    cubeSat a B.shared = true :=
  B.share ((B.pair_iff a).mpr h)

#check D2Geometry.Concrete.theta_blocks64
#check ThetaT.LBatch.B.of_cover
#check ThetaT.LBatch.B.of_batches
#check ThetaT.LBatch.B.of_files
#check ThetaT.LBatch.B.optimal
#check ThetaT.LBatch.B.forward
#check ThetaT.LBatch.B.backward
#check ThetaT.LBatch.B.certificate_bound
#check ThetaT.LBatch.B.pair_location
#check ThetaT.LBatch.B.pair_iff
#check ThetaT.LBatch.B.share
#check ThetaT.LBatch.B.after_pair

end Db666

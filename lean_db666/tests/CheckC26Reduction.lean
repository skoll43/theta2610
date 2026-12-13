import C26Theorem

namespace Db666

open D2Geometry ThetaT.LBatch

example (U : TopologicalS2Thrackle Concrete.model theta2610SimpleGraph) :
    ∃ a : Assign, ThetaT.Model a ∧ C26.cut.eval a = true ∧
    (∃ p ∈ C26.remaining, cubeSat a p.2 = true) ∧ B.Covers C26.blocks a :=
  Concrete.theta_after_block26 U

example (U : TopologicalS2Thrackle Concrete.model theta2610SimpleGraph) :
    ∃ c ∈ C26.blocks, ∃ a, ThetaT.Model a ∧ cubeSat a c = true :=
  Concrete.theta_blocks63 U

example : Reuse.Excluded B.left97.2 := C26.excludes.2.1
example : Reuse.Excluded B.right117.2 := C26.excludes.2.2
example : Reuse.Excluded B.pair := C26.excludes.1
example : C26.remaining.length = 169 := C26.partition.1
example : C26.blocks.length = 63 := C26.optimal.2.1

#check D2Geometry.Concrete.theta_after_block26
#check D2Geometry.Concrete.theta_blocks63
#check ThetaT.LBatch.C26.of_cover
#check ThetaT.LBatch.C26.of_batches
#check ThetaT.LBatch.C26.of_files
#check ThetaT.LBatch.C26.optimal
#check ThetaT.LBatch.C26.partition
#check ThetaT.LBatch.C26.excluded_count
#check ThetaT.LBatch.C26.catalogue
#check ThetaT.LBatch.C26.matched
#check ThetaT.LBatch.C26.contradicts
#check ThetaT.LBatch.C26.counts
#check ThetaT.LBatch.C26.assignment
#check ThetaT.LBatch.C26.excludes
#check ThetaT.LBatch.C26.survivor
#check ThetaT.LBatch.C26.redundant
#check ThetaT.LBatch.Reuse.of_table
#check ThetaT.LBatch.Reuse.cover
#check ThetaT.LBatch.Reuse.add_row

end Db666

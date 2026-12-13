import BTheorem
import C26Database
import C26After

/-! The normalized model of a sphere drawing must lie in one of 169 leaves
and in one of 63 blocks. Both conclusions use the very same assignment. -/

namespace Db666.ThetaT.LBatch.C26

open D2Geometry SphereReduction

theorem reduced (U : Drawing) :
    ∃ a : Assign, Model a ∧ cut.eval a = true ∧
    (∃ p ∈ remaining, cubeSat a p.2 = true) ∧ B.Covers blocks a := by
  obtain ⟨_,chart,ready⟩ := ThetaSym.ready_of_move R3.local_move U
  obtain ⟨a,keep,h⟩ := model_of_ready ready
  exact ⟨a,h,survivor ready (chart_parity chart) keep h.1⟩

/-- This allows larger refutation cubes as well as exact covers. -/
theorem of_cover {cs : List Clause} (enough : ∀ a, B.Covers blocks a → B.Covers cs a)
    (rest : Refuted cs) : ¬ Nonempty Drawing := by
  rintro ⟨U⟩
  obtain ⟨a,h,learned,_,covered⟩ := reduced U
  obtain ⟨c,mem,sat⟩ := enough a covered
  obtain ⟨learn,ws,ok,bad⟩ := rest c mem
  have db := base_sat (generated_of_eval (h.2.2 ws ok)) learned learn
  exact bad a (fastDbEval_appendCubeUnitsFast _ _ db sat)

theorem of_batches (rest : Refuted blocks) : ¬ Nonempty Drawing :=
  of_cover (fun _ h => h) rest

theorem of_files {learn : Bool} {ws : List TCutWitness} {files : Files}
    (ok : accepted learn ws files = true) : ¬ Nonempty Drawing :=
  of_batches (refuted_of_files ok)

end Db666.ThetaT.LBatch.C26

namespace Db666.D2Geometry

open ThetaT.LBatch

theorem Concrete.theta_after_block26 (U : TopologicalS2Thrackle Concrete.model theta2610SimpleGraph) :
    ∃ a : Assign, ThetaT.Model a ∧ C26.cut.eval a = true ∧
    (∃ p ∈ C26.remaining, cubeSat a p.2 = true) ∧ B.Covers C26.blocks a :=
  C26.reduced U

theorem Concrete.theta_blocks63 (U : TopologicalS2Thrackle Concrete.model theta2610SimpleGraph) :
    ∃ c ∈ C26.blocks, ∃ a : Assign, ThetaT.Model a ∧ cubeSat a c = true := by
  obtain ⟨a,h,_,_,c,mem,sat⟩ := Concrete.theta_after_block26 U
  exact ⟨c,mem,a,h,sat⟩

theorem SphereRealization.excluded_after_block26 {S : S2JordanSchoenfliesModel}
    (R : SphereRealization S) {learn : Bool} {ws : List TCutWitness} {files : ThetaT.Files}
    (ok : C26.accepted learn ws files = true) :
    ¬ Nonempty (TopologicalS2Thrackle S theta2610SimpleGraph) :=
  fun ⟨U⟩ => C26.of_files ok ⟨R.drawing U⟩

end Db666.D2Geometry

#print axioms Db666.ThetaT.LBatch.C26.reduced
#print axioms Db666.ThetaT.LBatch.C26.of_cover
#print axioms Db666.ThetaT.LBatch.C26.of_batches
#print axioms Db666.ThetaT.LBatch.C26.of_files
#print axioms Db666.D2Geometry.Concrete.theta_after_block26
#print axioms Db666.D2Geometry.Concrete.theta_blocks63
#print axioms Db666.D2Geometry.SphereRealization.excluded_after_block26

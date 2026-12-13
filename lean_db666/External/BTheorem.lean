import WTheorem
import BPair

/-! Any sphere drawing must give a model within the 64 cubes.
For refutation, any cover containing these assignments suffices. -/

namespace Db666.ThetaT.LBatch.B

open D2Geometry SphereReduction

theorem reduced (U : Drawing) :
    ∃ c ∈ blocks, ∃ a : Assign, Model a ∧ cubeSat a c = true := by
  obtain ⟨p,mem,a,h,hc⟩ := W.reduced U
  obtain ⟨c,inside,yes⟩ := forward (a := a) ⟨p,mem,hc⟩
  exact ⟨c,inside,a,h,yes⟩

theorem of_cover {cs : List Clause} (enough : ∀ a, Covers blocks a → Covers cs a)
    (rest : ∀ c ∈ cs, ∃ ws : List TCutWitness,
      verifyAllTCuts graphs ws = true ∧
        ∀ a, ¬ fastDbEval a (appendCubeUnitsFast (generated ws) c)) :
    ¬ Nonempty Drawing := by
  rintro ⟨U⟩
  obtain ⟨b,mem,a,h,hb⟩ := reduced U
  obtain ⟨c,inside,hc⟩ := enough a ⟨b,mem,hb⟩
  obtain ⟨ws,ok,bad⟩ := rest c inside
  exact bad a (fastDbEval_appendCubeUnitsFast _ _ (generated_of_eval (h.2.2 ws ok)) hc)

theorem of_batches
    (rest : ∀ c ∈ blocks, ∃ ws : List TCutWitness,
      verifyAllTCuts graphs ws = true ∧
        ∀ a, ¬ fastDbEval a (appendCubeUnitsFast (generated ws) c)) :
    ¬ Nonempty Drawing :=
  of_cover (fun _ h => h) rest

/-- Files are numbered from 1 in the order of the catalogue. -/
def accepted (ws : List TCutWitness) (files : Files) : Bool :=
  verifyAllTCuts graphs ws &&
    blocks.all (fun c => leafOK (generated ws) c (files (blocks.idxOf c + 1)))

theorem of_files {ws : List TCutWitness} {files : Files}
    (ok : accepted ws files = true) : ¬ Nonempty Drawing := by
  obtain ⟨cuts,rest⟩ := Bool.and_eq_true_iff.mp ok
  exact of_batches fun c hc => ⟨ws,cuts,leafOK_sound (List.all_eq_true.mp rest c hc)⟩

end Db666.ThetaT.LBatch.B

namespace Db666.D2Geometry

theorem Concrete.theta_blocks64 (U : TopologicalS2Thrackle Concrete.model theta2610SimpleGraph) :
    ∃ c ∈ ThetaT.LBatch.B.blocks, ∃ a : Assign, ThetaT.Model a ∧ cubeSat a c = true :=
  ThetaT.LBatch.B.reduced U

theorem SphereRealization.excluded_of_blocks {S : S2JordanSchoenfliesModel}
    (R : SphereRealization S) {ws : List TCutWitness} {files : ThetaT.Files}
    (ok : ThetaT.LBatch.B.accepted ws files = true) :
    ¬ Nonempty (TopologicalS2Thrackle S theta2610SimpleGraph) :=
  fun ⟨U⟩ => ThetaT.LBatch.B.of_files ok ⟨R.drawing U⟩

end Db666.D2Geometry

#print axioms Db666.ThetaT.LBatch.B.reduced
#print axioms Db666.ThetaT.LBatch.B.of_cover
#print axioms Db666.ThetaT.LBatch.B.of_batches
#print axioms Db666.ThetaT.LBatch.B.of_files
#print axioms Db666.D2Geometry.Concrete.theta_blocks64
#print axioms Db666.D2Geometry.SphereRealization.excluded_of_blocks

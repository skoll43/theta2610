import LTheorem
import QAfter

/-! Reduction to 172 leaves and sufficient conditions for the remaining ones. -/

namespace Db666.ThetaT.LBatch.Q

open D2Geometry SphereReduction

theorem reduced (U : Drawing) :
    ∃ p ∈ remaining, ∃ a : Assign, Model a ∧ cubeSat a p.2 = true := by
  obtain ⟨_,B,ready⟩ := ThetaSym.ready_of_move R3.local_move U
  obtain ⟨a,keep,h⟩ := model_of_ready ready
  obtain ⟨p,mem,hc⟩ := survivor ready (chart_parity B) keep h.1
  exact ⟨p,mem,a,h,hc⟩

theorem of_batches
    (rest : ∀ p ∈ remaining, ∃ ws : List TCutWitness,
      verifyAllTCuts graphs ws = true ∧
        ∀ a, ¬ fastDbEval a (appendCubeUnitsFast (generated ws) p.2)) :
    ¬ Nonempty Drawing := by
  rintro ⟨U⟩
  obtain ⟨p,mem,a,h,hc⟩ := reduced U
  obtain ⟨ws,ok,bad⟩ := rest p mem
  exact bad a (fastDbEval_appendCubeUnitsFast _ _ (generated_of_eval (h.2.2 ws ok)) hc)

theorem of_files {ws : List TCutWitness} {files : Files}
    (ok : accepted ws files = true) : ¬ Nonempty Drawing := by
  obtain ⟨cuts,rest⟩ := Bool.and_eq_true_iff.mp ok
  exact of_batches fun p hp => ⟨ws,cuts,leafOK_sound (List.all_eq_true.mp rest p hp)⟩

end Db666.ThetaT.LBatch.Q

namespace Db666.D2Geometry

theorem Concrete.theta_after_277 (U : TopologicalS2Thrackle Concrete.model theta2610SimpleGraph) :
    ∃ p ∈ ThetaT.LBatch.Q.remaining, ∃ a : Assign, ThetaT.Model a ∧ cubeSat a p.2 = true :=
  ThetaT.LBatch.Q.reduced U

theorem SphereRealization.excluded_after_277 {S : S2JordanSchoenfliesModel}
    (R : SphereRealization S) {ws : List TCutWitness} {files : ThetaT.Files}
    (ok : ThetaT.LBatch.Q.accepted ws files = true) :
    ¬ Nonempty (TopologicalS2Thrackle S theta2610SimpleGraph) :=
  fun ⟨U⟩ => ThetaT.LBatch.Q.of_files ok ⟨R.drawing U⟩

end Db666.D2Geometry

#print axioms Db666.ThetaT.LBatch.Q.reduced
#print axioms Db666.ThetaT.LBatch.Q.of_batches
#print axioms Db666.ThetaT.LBatch.Q.of_files
#print axioms Db666.D2Geometry.Concrete.theta_after_277
#print axioms Db666.D2Geometry.SphereRealization.excluded_after_277

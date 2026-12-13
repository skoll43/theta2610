import TTheorem
import LBridge

/-!
# From a spherical drawing to one of 173 remaining leaves

The same chart supplies the full model and the local refutation model.
A batch of verified T cuts for a remaining leaf can be chosen independently
of the six cuts used in the first 39 local certificates.
-/

namespace Db666.ThetaT.LBatch

open D2Geometry SphereReduction

theorem direct (U : Drawing) :
    ∃ p ∈ liveTree, ∃ a : Assign, Model a ∧ cubeSat a p.2 = true := by
  obtain ⟨a,h⟩ := ThetaT.sat U
  obtain ⟨p,mem,hc⟩ := direct_cover h.1
  exact ⟨p,mem,a,h,hc⟩

theorem reduced (U : Drawing) :
    ∃ item ∈ pending, ∃ a : Assign, Model a ∧ cubeSat a item.2 = true := by
  obtain ⟨_,B,ready⟩ := ThetaSym.ready_of_move R3.local_move U
  obtain ⟨a,keep,h⟩ := model_of_ready ready
  obtain ⟨p,mem,hc⟩ := survivor_of_ready ready (chart_parity B) keep h.1
  exact ⟨p,mem,a,h,hc⟩

/-- Each outstanding leaf may use its own verified cuts and refutation. -/
theorem of_batches
    (rest : ∀ item ∈ pending, ∃ ws : List TCutWitness,
      verifyAllTCuts graphs ws = true ∧
        ∀ a, ¬ fastDbEval a (appendCubeUnitsFast (generated ws) item.2)) :
    ¬ Nonempty Drawing := by
  rintro ⟨U⟩
  obtain ⟨p,mem,a,h,hc⟩ := reduced U
  obtain ⟨ws,valid,bad⟩ := rest p mem
  exact bad a (fastDbEval_appendCubeUnitsFast _ _ (generated_of_eval (h.2.2 ws valid)) hc)

theorem necessary (U : Drawing) {ws : List TCutWitness}
    (cuts : verifyAllTCuts graphs ws = true) :
    ∃ item ∈ pending, ∃ a, fastDbEval a (appendCubeUnitsFast (generated ws) item.2) := by
  obtain ⟨p,hp,a,h,hc⟩ := reduced U
  exact ⟨p,hp,a,fastDbEval_appendCubeUnitsFast _ _ (generated_of_eval (h.2.2 ws cuts)) hc⟩

theorem of_pending {ws : List TCutWitness}
    (cuts : verifyAllTCuts graphs ws = true)
    (rest : ∀ item ∈ pending, ∀ a, ¬ fastDbEval a (appendCubeUnitsFast (generated ws) item.2)) :
    ¬ Nonempty Drawing := by
  rintro ⟨U⟩
  obtain ⟨item,mem,a,h⟩ := necessary U cuts
  exact rest item mem a h

theorem of_pending_files {ws : List TCutWitness} {files : Files}
    (ok : pendingFiles ws files = true) : ¬ Nonempty Drawing := by
  obtain ⟨cuts,rest⟩ := Bool.and_eq_true_iff.mp ok
  exact of_pending cuts fun item h => leafOK_sound (List.all_eq_true.mp rest item h)

theorem of_files {ws : List TCutWitness} {files : Files}
    (ok : accepted ws files = true) : ¬ Nonempty Drawing := by
  rintro ⟨U⟩
  obtain ⟨cuts,bad⟩ := accepted_unsat ok
  obtain ⟨a,h⟩ := generated_sat U cuts
  exact bad a h

end Db666.ThetaT.LBatch

namespace Db666.D2Geometry

theorem Concrete.theta_live_tree (U : TopologicalS2Thrackle Concrete.model theta2610SimpleGraph) :
    ∃ p ∈ ThetaT.LBatch.liveTree, ∃ a : Assign, ThetaT.Model a ∧ cubeSat a p.2 = true :=
  ThetaT.LBatch.direct U

theorem Concrete.theta_reduced (U : TopologicalS2Thrackle Concrete.model theta2610SimpleGraph) :
    ∃ p ∈ ThetaT.LBatch.pending, ∃ a : Assign, ThetaT.Model a ∧ cubeSat a p.2 = true :=
  ThetaT.LBatch.reduced U

theorem Concrete.theta_pending (U : TopologicalS2Thrackle Concrete.model theta2610SimpleGraph)
    {ws : List TCutWitness} (cuts : verifyAllTCuts ThetaT.graphs ws = true) :
    ∃ p ∈ ThetaT.LBatch.pending, ∃ a, fastDbEval a (appendCubeUnitsFast (ThetaT.generated ws) p.2) :=
  ThetaT.LBatch.necessary U cuts

theorem SphereRealization.excluded_of_pending_files {S : S2JordanSchoenfliesModel}
    (R : SphereRealization S) {ws : List TCutWitness} {files : ThetaT.Files}
    (ok : ThetaT.LBatch.pendingFiles ws files = true) :
    ¬ Nonempty (TopologicalS2Thrackle S theta2610SimpleGraph) :=
  fun ⟨U⟩ => ThetaT.LBatch.of_pending_files ok ⟨R.drawing U⟩

theorem SphereRealization.excluded_of_batch {S : S2JordanSchoenfliesModel} (R : SphereRealization S)
    {ws : List TCutWitness} {files : ThetaT.Files} (ok : ThetaT.LBatch.accepted ws files = true) :
    ¬ Nonempty (TopologicalS2Thrackle S theta2610SimpleGraph) :=
  fun ⟨U⟩ => ThetaT.LBatch.of_files ok ⟨R.drawing U⟩

end Db666.D2Geometry

#print axioms Db666.ThetaT.LBatch.direct
#print axioms Db666.ThetaT.LBatch.reduced
#print axioms Db666.ThetaT.LBatch.of_batches
#print axioms Db666.D2Geometry.Concrete.theta_reduced
#print axioms Db666.ThetaT.LBatch.necessary
#print axioms Db666.ThetaT.LBatch.of_pending
#print axioms Db666.ThetaT.LBatch.of_pending_files
#print axioms Db666.D2Geometry.SphereRealization.excluded_of_pending_files
#print axioms Db666.ThetaT.LBatch.of_files
#print axioms Db666.D2Geometry.Concrete.theta_live_tree
#print axioms Db666.D2Geometry.Concrete.theta_pending
#print axioms Db666.D2Geometry.SphereRealization.excluded_of_batch

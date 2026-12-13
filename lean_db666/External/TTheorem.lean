import TCore
import SymTheorem

/-!
# Triangle parity and arbitrary verified T cuts for Θ(2,6,10)

There is a single assignment satisfying the full base and every
certified batch of T cuts. Its construction does not use the batch.
Only the exclusion results below take refutation certificates.
-/

namespace Db666.ThetaT

open D2Geometry SphereReduction Theta2610Encoder KSignedSum

theorem geometric_rows : ThetaSym.GeometricRows graphs :=
  fun _ A _ => rows_of_schoenflies A R3.relative_schoenflies

theorem chart_parity {U : Drawing} (A : R3.Chart U) :
    SatisfiesAllTris (primaryAssign (R3.read A)) graphs :=
  all_of_schoenflies A R3.relative_schoenflies

theorem parity : ThetaSym.Parity graphs :=
  ThetaSym.geometric_parity geometric_rows

theorem sound {ws : List TCutWitness} (ok : verifyAllTCuts graphs ws = true) :
    ThetaSym.SoundCuts (ws.map TCutWitness.clause) :=
  fun _ A _ _ keep _ => certified_extension R3.relative_schoenflies A keep ok

def Model (a : Assign) : Prop :=
  ThetaSym.fullPrefix.eval a = true ∧ SatisfiesAllTris a graphs ∧
    ∀ ws : List TCutWitness, verifyAllTCuts graphs ws = true → (combined ws).eval a = true

theorem model_of_ready {V : Drawing} {B : R3.Chart V} (h : ThetaSym.Ready B) :
    ∃ a, Agrees 1939 (primaryAssign (R3.read B)) a ∧ Model a := by
  obtain ⟨a,keep,base⟩ := h.model.2.2
  have all := stable_triangles keep (chart_parity B)
  exact ⟨a,keep,base,all,fun _ ok =>
    (append_iff ..).mpr ⟨base,verifyAllTCuts_cnf_sound ok a all⟩⟩

theorem representative {U : Drawing} {A : R3.Chart U} (pole : R3.Oriented A) :
    ∃ V : Drawing, ∃ B : R3.Chart V, ThetaSym.Reaches A B ∧ ThetaSym.Ready B ∧
      ∃ a, Agrees 1939 (primaryAssign (R3.read B)) a ∧ Model a := by
  obtain ⟨V,B,reach,h⟩ := ThetaSym.representative_of_move R3.local_move pole
  exact ⟨V,B,reach,h,model_of_ready h⟩

theorem sat (U : Drawing) : ∃ a, Model a := by
  obtain ⟨_,_,h⟩ := ThetaSym.ready_of_move R3.local_move U
  obtain ⟨a,_,sat⟩ := model_of_ready h
  exact ⟨a,sat⟩

theorem sat_batch (U : Drawing) {ws : List TCutWitness} (verified : verifyAllTCuts graphs ws = true) :
    ∃ a, (combined ws).eval a = true := by
  obtain ⟨a,_,_,all⟩ := sat U
  exact ⟨a,all ws verified⟩

theorem generated_sat (U : Drawing) {ws : List TCutWitness}
    (verified : verifyAllTCuts graphs ws = true) : ∃ a, fastDbEval a (generated ws) :=
  ThetaSym.db_of_move R3.local_move U (generated_layout ws) (sound verified)

theorem of_refutations {ws : List TCutWitness} (verified : verifyAllTCuts graphs ws = true)
    (leaves : Leaves (generated ws)) : ¬ Nonempty Drawing :=
  ThetaSym.checked (generated_layout ws) (sound verified) leaves

theorem of_pending {ws : List TCutWitness} {steps : Nat → List LratStep}
    (verified : verifyAllTCuts graphs ws = true)
    (rest : ∀ item ∈ pending (generated ws) steps,
      ∀ a, ¬ fastDbEval a (appendCubeUnitsFast (generated ws) item.2)) : ¬ Nonempty Drawing :=
  of_refutations verified (pending_suffices rest)

/-- The kernel reduces the list of remaining obligations to 210 entries.
The 75 archived clauses must be found at their recorded positions. -/
theorem of_core {ws : List TCutWitness} (verified : verifyAllTCuts graphs ws = true)
    (present : Core.present (generated ws) = true)
    (rest : ∀ item ∈ Core.left, ∀ a, ¬ fastDbEval a (appendCubeUnitsFast (generated ws) item.2)) :
    ¬ Nonempty Drawing := by
  rintro ⟨U⟩
  obtain ⟨a,h⟩ := generated_sat U verified
  exact Core.suffices_left present rest a h

def coreAccepted (ws : List TCutWitness) (files : Files) : Bool :=
  verifyAllTCuts graphs ws &&
    let db := generated ws
    Core.present db && Core.left.all (fun item => leafOK db item.2 (files item.1))

theorem of_core_files {ws : List TCutWitness} {files : Files}
    (ok : coreAccepted ws files = true) : ¬ Nonempty Drawing := by
  obtain ⟨cuts,tail⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨found,filesOK⟩ := Bool.and_eq_true_iff.mp tail
  exact of_core cuts found fun item h => leafOK_sound (List.all_eq_true.mp filesOK item h)

theorem of_remaining {ws : List TCutWitness} (verified : verifyAllTCuts graphs ws = true)
    (pair : ThetaSym.pairPresent (generated ws) = true)
    (rest : ThetaSym.Remaining (generated ws)) : ¬ Nonempty Drawing := by
  rintro ⟨U⟩
  obtain ⟨a,h⟩ := generated_sat U verified
  exact ThetaSym.unsat_of_remaining pair rest a h

theorem of_accepted {ws : List TCutWitness} {files : Files}
    (ok : accepted ws files = true) : ¬ Nonempty Drawing := by
  rintro ⟨U⟩
  obtain ⟨verified,unsat⟩ := accepted_unsat ok
  obtain ⟨a,h⟩ := generated_sat U verified
  exact unsat a h

end Db666.ThetaT

namespace Db666.D2Geometry

theorem Concrete.theta_sat_T (U : TopologicalS2Thrackle Concrete.model theta2610SimpleGraph) :
    ∃ a : Assign, ThetaSym.fullPrefix.eval a = true ∧ SatisfiesAllTris a ThetaT.graphs ∧
      ∀ ws : List TCutWitness, verifyAllTCuts ThetaT.graphs ws = true →
        (ThetaT.combined ws).eval a = true := ThetaT.sat U

theorem SphereRealization.theta_sat_T {S : S2JordanSchoenfliesModel} (R : SphereRealization S)
    (U : TopologicalS2Thrackle S theta2610SimpleGraph) : ∃ a, ThetaT.Model a :=
  ThetaT.sat (R.drawing U)

theorem SphereRealization.excluded_of_accepted {S : S2JordanSchoenfliesModel} (R : SphereRealization S)
    {ws : List TCutWitness} {files : ThetaT.Files} (ok : ThetaT.accepted ws files = true) :
    ¬ Nonempty (TopologicalS2Thrackle S theta2610SimpleGraph) :=
  fun ⟨U⟩ => ThetaT.of_accepted ok ⟨R.drawing U⟩

end Db666.D2Geometry

#print axioms Db666.ThetaT.geometric_rows
#print axioms Db666.ThetaT.chart_parity
#print axioms Db666.ThetaT.parity
#print axioms Db666.ThetaT.sound
#print axioms Db666.ThetaT.model_of_ready
#print axioms Db666.ThetaT.representative
#print axioms Db666.ThetaT.sat
#print axioms Db666.ThetaT.sat_batch
#print axioms Db666.ThetaT.generated_sat
#print axioms Db666.ThetaT.of_refutations
#print axioms Db666.ThetaT.of_pending
#print axioms Db666.ThetaT.of_core
#print axioms Db666.ThetaT.of_core_files
#print axioms Db666.ThetaT.of_remaining
#print axioms Db666.ThetaT.of_accepted
#print axioms Db666.D2Geometry.Concrete.theta_sat_T
#print axioms Db666.D2Geometry.SphereRealization.theta_sat_T
#print axioms Db666.D2Geometry.SphereRealization.excluded_of_accepted

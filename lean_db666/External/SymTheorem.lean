import R3Theorem
import SymPair
import TIntervals

/-!
# Complete rot1 base for Θ(2,6,10)

The representative and the base model use the proved geometric move.
Only the final exclusion theorems take additional cuts and refutations.
-/

namespace Db666.ThetaSym

open D2Geometry SphereReduction Theta2610Encoder KSignedSum

theorem representative {U : Drawing} {A : R3.Chart U} (pole : R3.Oriented A) :
    ∃ V : Drawing, ∃ B : R3.Chart V, Reaches A B ∧ Ready B ∧
      ∃ g : Assign, Agrees 1939 (primaryAssign (R3.read B)) g ∧ fullPrefix.eval g = true := by
  obtain ⟨V,B,steps,h⟩ := representative_of_move R3.local_move pole
  exact ⟨V,B,steps,h,h.model.2.2⟩

theorem sat (U : Drawing) : ∃ a, fullPrefix.eval a = true :=
  sat_of_move R3.local_move U

theorem fast_sat (U : Drawing) {db : FastClauseDB} (ok : layout db [] = true) :
    ∃ a, fastDbEval a db :=
  base_of_move R3.local_move U ok

theorem checked {db : FastClauseDB} {cuts : CNF} (ok : database db cuts = true)
    (sound : SoundCuts cuts) (leaves : Leaves db) : ¬ Nonempty Drawing :=
  checked_of_move R3.local_move ok sound leaves

theorem checked_steps {db : FastClauseDB} {cuts : CNF} (ok : database db cuts = true)
    (sound : SoundCuts cuts) (certs : Certificates db) : ¬ Nonempty Drawing :=
  checked ok sound certs.leaves

theorem checked_bytes {db : FastClauseDB} {cuts : CNF} (ok : database db cuts = true)
    (sound : SoundCuts cuts) (certs : VerifiedBytes db) : ¬ Nonempty Drawing :=
  checked ok sound certs.leaves

/-- The primary layout allows proving the cuts on the geometric orders.
Two leaves are excluded by the base alone. -/
theorem checked_remaining {db : FastClauseDB} {cuts : CNF} (ok : primaryLayout db cuts = true)
    (pair : pairPresent db = true)
    (valid : ∀ (V : Drawing) (B : R3.Chart V), Ready B →
      cuts.eval (primaryAssign (R3.read B)) = true)
    (rest : Remaining db) : ¬ Nonempty Drawing := by
  rintro ⟨U⟩
  obtain ⟨eq,low⟩ := (primaryLayout_iff ..).mp ok
  obtain ⟨a,sat⟩ := db_of_move R3.local_move U eq (.of_primary low valid)
  exact unsat_of_remaining pair rest a sat

/-- Remaining geometric obligation for the parity graphs. The potential
may be chosen separately for each triangle of the final drawing. -/
def Parity (tris : List TriGraph) : Prop :=
  ∀ (V : Drawing) (B : R3.Chart V), Ready B →
    SatisfiesAllTris (primaryAssign (R3.read B)) tris

theorem triangle_cuts {tris : List TriGraph} {ws : List TCutWitness}
    (verified : verifyAllTCuts tris ws = true) (geom : Parity tris)
    (V : Drawing) (B : R3.Chart V) (h : Ready B) :
    CNF.eval (primaryAssign (R3.read B)) (ws.map TCutWitness.clause) = true :=
  verifyAllTCuts_cnf_sound verified _ (geom V B h)

theorem sat_with_cuts {tris : List TriGraph} {ws : List TCutWitness}
    (low : K13.Below 1939 (ws.map TCutWitness.clause))
    (verified : verifyAllTCuts tris ws = true) (geom : Parity tris) (U : Drawing) :
    ∃ a, CNF.eval a (fullPrefix ++ ws.map TCutWitness.clause) = true := by
  obtain ⟨V,B,h⟩ := ready_of_move R3.local_move U
  obtain ⟨a,keep,base⟩ := h.model.2.2
  have tail := (low.stable keep).trans (triangle_cuts verified geom V B h)
  exact ⟨a,(append_iff ..).mpr ⟨base,tail⟩⟩

theorem checked_triangles {db : FastClauseDB} {tris : List TriGraph} {ws : List TCutWitness}
    (ok : primaryLayout db (ws.map TCutWitness.clause) = true)
    (pair : pairPresent db = true) (verified : verifyAllTCuts tris ws = true)
    (geom : Parity tris) (rest : Remaining db) : ¬ Nonempty Drawing :=
  checked_remaining ok pair (triangle_cuts verified geom) rest

/-- One color per node, shared by every geometric row of its triangle.
Each row is measured by times of crossings along the actual arcs. -/
def GeometricRows (tris : List TriGraph) : Prop :=
  ∀ (V : Drawing) (B : R3.Chart V), Ready B → ∀ tri ∈ tris,
    ∃ color, ∀ edge ∈ tri, ThetaT.Row V color edge

theorem geometric_parity {tris : List TriGraph} (h : GeometricRows tris) : Parity tris := by
  intro V B ready tri mem
  obtain ⟨color,rows⟩ := h V B ready tri mem
  exact ThetaT.color_rows B rows

theorem checked_rows {db : FastClauseDB} {tris : List TriGraph} {ws : List TCutWitness}
    (ok : primaryLayout db (ws.map TCutWitness.clause) = true)
    (pair : pairPresent db = true) (verified : verifyAllTCuts tris ws = true)
    (geom : GeometricRows tris) (rest : Remaining db) : ¬ Nonempty Drawing :=
  checked_triangles ok pair verified (geometric_parity geom) rest

end Db666.ThetaSym

namespace Db666.D2Geometry

theorem Concrete.theta_sat_rot1 (U : TopologicalS2Thrackle Concrete.model theta2610SimpleGraph) :
    ∃ a : Assign, ThetaSym.fullPrefix.eval a = true :=
  ThetaSym.sat U

theorem SphereRealization.theta_sat_rot1 {S : S2JordanSchoenfliesModel} (R : SphereRealization S)
    (U : TopologicalS2Thrackle S theta2610SimpleGraph) :
    ∃ a : Assign, ThetaSym.fullPrefix.eval a = true :=
  ThetaSym.sat (R.drawing U)

end Db666.D2Geometry

#print axioms Db666.ThetaSym.representative
#print axioms Db666.ThetaSym.sat
#print axioms Db666.ThetaSym.fast_sat
#print axioms Db666.ThetaSym.checked
#print axioms Db666.ThetaSym.checked_steps
#print axioms Db666.ThetaSym.checked_bytes
#print axioms Db666.ThetaSym.checked_remaining
#print axioms Db666.verifyTCut_sound
#print axioms Db666.verifyAllTCuts_cnf_sound
#print axioms Db666.ThetaSym.triangle_cuts
#print axioms Db666.ThetaSym.sat_with_cuts
#print axioms Db666.ThetaSym.checked_triangles
#print axioms Db666.ThetaSym.geometric_parity
#print axioms Db666.ThetaSym.checked_rows
#print axioms Db666.D2Geometry.Concrete.theta_sat_rot1
#print axioms Db666.D2Geometry.SphereRealization.theta_sat_rot1

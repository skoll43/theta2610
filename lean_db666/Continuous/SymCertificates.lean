import SymRepresentative

/-!
# Interface to cuts and refutations of the indexed leaves

The base is generated in Lean. The suffix and the actual proofs remain
inputs. A certificate must refer to the same database extended by the
units of the corresponding cube.
-/

namespace Db666.ThetaSym

open D2Geometry SphereReduction Theta2610Encoder KSignedSum

def SoundCuts (cuts : CNF) : Prop :=
  ∀ (V : Drawing) (B : R3.Chart V), Ready B →
    ∀ g, Agrees 1939 (primaryAssign (R3.read B)) g →
      fullPrefix.eval g = true → cuts.eval g = true

theorem SoundCuts.of_primary {cuts : CNF} (low : K13.Below 1939 cuts)
    (valid : ∀ (V : Drawing) (B : R3.Chart V), Ready B →
      cuts.eval (primaryAssign (R3.read B)) = true) : SoundCuts cuts := by
  intro V B h g keep _
  exact (low.stable keep).trans (valid V B h)

/-- Equality alone suffices when the cuts hold of the actual extension,
even if they share auxiliary variables with earlier clauses. -/
def database (db : FastClauseDB) (cuts : CNF) : Bool :=
  db.toList == none :: (fullPrefix ++ cuts).map some

theorem database_of_layout {db : FastClauseDB} {cuts : CNF} (ok : layout db cuts = true) :
    database db cuts = true :=
  beq_iff_eq.mpr ((SphereReduction.layout_iff ..).mp ok).1

theorem db_of_move (move : R3.LocalMove) (U : Drawing) {db : FastClauseDB} {cuts : CNF}
    (ok : database db cuts = true) (sound : SoundCuts cuts) : ∃ a, fastDbEval a db := by
  obtain ⟨V,B,h⟩ := ready_of_move move U
  obtain ⟨_,_,g,keep,sat⟩ := h.model
  have all := (append_iff g fullPrefix cuts).mpr ⟨sat,sound V B h g keep sat⟩
  refine ⟨g,fun i c hi => clause_eval_of_mem all ?_⟩
  have mem : some c ∈ db.toList := by simpa using Array.mem_of_getElem? hi
  rw [show db.toList = none :: (fullPrefix ++ cuts).map some from beq_iff_eq.mp ok] at mem
  simpa using mem

def Certificates (db : FastClauseDB) : Prop :=
  ∀ item ∈ theta2610IndexedLeaves293, ∃ steps : List LratStep,
    checkLratFast (appendCubeUnitsFast db item.2) theta2610BaseCnfVars steps = true

theorem Certificates.leaves {db : FastClauseDB} (h : Certificates db) : Leaves db := by
  intro c hc
  rw [← theta2610_indexed_leaves_map_snd] at hc
  obtain ⟨item,mem,rfl⟩ := List.mem_map.mp hc
  obtain ⟨steps,ok⟩ := h item mem
  exact checkLratFast_sound _ _ _ ok

def VerifiedBytes (db : FastClauseDB) : Prop :=
  ∀ item ∈ theta2610IndexedLeaves293,
    ∃ (cnf proof : ByteArray) (st : FastState) (maxVar clauses adds dels : Nat),
      parseDimacsCnfFast cnf = .ok (appendCubeUnitsFast db item.2, maxVar, clauses) ∧
      verifyLratBytesFast proof (initFastState (appendCubeUnitsFast db item.2) maxVar) =
        .ok (st, adds, dels) ∧ st.unsat = true

theorem VerifiedBytes.leaves {db : FastClauseDB} (h : VerifiedBytes db) : Leaves db := by
  intro c hc
  rw [← theta2610_indexed_leaves_map_snd] at hc
  obtain ⟨item,mem,rfl⟩ := List.mem_map.mp hc
  obtain ⟨cnf,proof,st,v,n,a,d,parse,run,unsat⟩ := h item mem
  exact verifyLratBytesFast_sound cnf proof _ v n st a d parse run unsat

theorem checked_of_move (move : R3.LocalMove) {db : FastClauseDB} {cuts : CNF}
    (ok : database db cuts = true) (sound : SoundCuts cuts) (leaves : Leaves db) :
    ¬ Nonempty Drawing := by
  rintro ⟨U⟩
  obtain ⟨a,sat⟩ := db_of_move move U ok sound
  exact theta2610_293_cubes_global_unsat_fast db leaves a sat

end Db666.ThetaSym

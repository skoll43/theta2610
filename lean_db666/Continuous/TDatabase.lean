import TStability
import SymPair

/-!
# Exact input for the final SAT certificates

The base includes the symmetry block. Append exactly the clauses of the
checked witnesses and use the original one-based indexing. A proof file
is tested on a leaf only if its CNF parses to that very database with
the units of the corresponding cube appended.
-/

namespace Db666.ThetaT

open D2Geometry SphereReduction Theta2610Encoder KSignedSum

def combined (ws : List TCutWitness) : CNF :=
  ThetaSym.fullPrefix ++ ws.map TCutWitness.clause

def generated (ws : List TCutWitness) : FastClauseDB :=
  (none :: (combined ws).map some).toArray

theorem generated_layout (ws : List TCutWitness) :
    ThetaSym.database (generated ws) (ws.map TCutWitness.clause) = true := by
  unfold ThetaSym.database generated combined
  rw [List.toList_toArray]
  exact beq_iff_eq.mpr rfl

def leafOK (db : FastClauseDB) (c : List Lit) (files : ByteArray × ByteArray) : Bool :=
  match parseDimacsCnfFast files.1 with
  | .error _ => false
  | .ok (parsed,v,_) =>
    (parsed == appendCubeUnitsFast db c) &&
      match verifyLratBytesFast files.2 (initFastState parsed v) with
      | .error _ => false
      | .ok (st,_,_) => st.unsat

theorem leafOK_sound {db : FastClauseDB} {c : List Lit} {files : ByteArray × ByteArray}
    (ok : leafOK db c files = true) : ∀ a, ¬ fastDbEval a (appendCubeUnitsFast db c) := by
  unfold leafOK at ok
  cases hp : parseDimacsCnfFast files.1 with
  | error _ => rw [hp] at ok; contradiction
  | ok result =>
    obtain ⟨parsed,v,n⟩ := result
    rw [hp] at ok
    obtain ⟨same,rest⟩ := Bool.and_eq_true_iff.mp ok
    have eq : parsed = appendCubeUnitsFast db c := beq_iff_eq.mp same
    subst parsed
    cases hr : verifyLratBytesFast files.2 (initFastState (appendCubeUnitsFast db c) v) with
    | error _ => rw [hr] at rest; contradiction
    | ok out =>
      obtain ⟨st,k,d⟩ := out
      rw [hr] at rest
      exact verifyLratBytesFast_sound _ _ _ v n st k d hp hr rest

abbrev Files := Nat → ByteArray × ByteArray

def remainingOK (db : FastClauseDB) (files : Files) : Bool :=
  theta2610IndexedLeaves293.all fun item =>
    ThetaSym.blocked item.2 || leafOK db item.2 (files item.1)

theorem remainingOK_sound {db : FastClauseDB} {files : Files}
    (ok : remainingOK db files = true) : ThetaSym.Remaining db := by
  intro item hi live
  have h := List.all_eq_true.mp ok item hi
  simp only [live,Bool.false_or] at h
  exact leafOK_sound h

/-- The first two leaves use a direct contradiction. The remaining
leaf files are addressed by their original index, including the offset. -/
def accepted (ws : List TCutWitness) (files : Files) : Bool :=
  verifyAllTCuts graphs ws &&
    let db := generated ws
    ThetaSym.pairPresent db && remainingOK db files

theorem accepted_unsat {ws : List TCutWitness} {files : Files}
    (ok : accepted ws files = true) :
    verifyAllTCuts graphs ws = true ∧ ∀ a, ¬ fastDbEval a (generated ws) := by
  obtain ⟨cuts,tail⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨pair,lrats⟩ := Bool.and_eq_true_iff.mp tail
  exact ⟨cuts,ThetaSym.unsat_of_remaining pair (remainingOK_sound lrats)⟩

/-- Retain every index without a successful refutation, including missing
proofs. This works with a partial collection of LRAT proofs. -/
def pending (db : FastClauseDB) (steps : Nat → List LratStep) : List (Nat × List Lit) :=
  theta2610IndexedLeaves293.filter fun item =>
    !checkLratFast (appendCubeUnitsFast db item.2) theta2610BaseCnfVars (steps item.1)

theorem pending_suffices {db : FastClauseDB} {steps : Nat → List LratStep}
    (rest : ∀ item ∈ pending db steps, ∀ a, ¬ fastDbEval a (appendCubeUnitsFast db item.2)) :
    Leaves db := by
  intro c hc
  rw [← theta2610_indexed_leaves_map_snd] at hc
  obtain ⟨item,mem,rfl⟩ := List.mem_map.mp hc
  cases ok : checkLratFast (appendCubeUnitsFast db item.2) theta2610BaseCnfVars (steps item.1) with
  | true => exact checkLratFast_sound _ _ _ ok
  | false => exact rest item (List.mem_filter.mpr ⟨mem, by simp [ok]⟩)

end Db666.ThetaT

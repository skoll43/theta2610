import SymClauses

/-!
# Exact projection and composition of the entire archived rot1 base

The symmetry suffix allocates nine fresh variables. Its other inputs
are signs, so its witnesses can extend the already computed R-III model.
-/

namespace Db666.ThetaSym

open Theta2610Encoder KSignedSum D2Geometry KCompare

def afterSym : Nat := R3.afterR3 + 9

def added : CNF := block R3.afterR3

def fullPrefix : CNF := R3.fullPrefix ++ added

theorem full_length : fullPrefix.length = R3.fullPrefix.length + 28 := by
  rw [fullPrefix,List.length_append,added,block_length]

theorem full_counts : afterSym = K13.afterK13 + 19357 ∧
    fullPrefix.length = K13.fullPrefix.length + 39232 := by
  rw [afterSym,R3.added_counts.1,full_length,R3.fullPrefix,List.length_append,
    R3.added_counts.2]
  exact ⟨rfl,rfl⟩

def Model (a : Assign) : Prop :=
  1939 ≤ afterSym ∧ K13.Below afterSym fullPrefix ∧
    ∃ g, Agrees 1939 a g ∧ fullPrefix.eval g = true

variable {a g : Assign} {P : Pattern}

theorem extend (m : R3.Model a) (good : Chosen (R3.bits a)) : Model a := by
  obtain ⟨base,lo,f,keep,sat⟩ := m
  have same : R3.bits f = R3.bits a := funext fun i => keep (i.val + 1) (by omega)
  obtain ⟨b,fix,ok⟩ := (projection R3.afterR3 base f).mpr (same.symm ▸ good)
  have le : R3.afterR3 ≤ afterSym := Nat.le_add_right ..
  refine ⟨base.trans le,?_,b,keep_next keep base fix,
    (append_iff ..).mpr ⟨(lo.stable fix).trans sat,ok⟩⟩
  intro c hc l hl
  rcases List.mem_append.mp hc with h|h
  · exact (lo _ h _ hl).trans_le le
  · exact block_bound _ base _ h _ hl

theorem chosen_of_sat (base : 1939 ≤ R3.afterR3) (keep : Agrees 1939 a g)
    (sat : fullPrefix.eval g = true) : Chosen (R3.bits a) := by
  have same : R3.bits g = R3.bits a := funext fun i => keep _ (show i.val + 1 < 1939 by omega)
  rw [← same]
  exact (projection _ base g).mp ⟨g,fun _ _ => rfl,(append_iff ..).mp sat |>.2⟩

/-- Among primaries realizable through K13, the exact two remaining
conditions are the absence of free inversions and the sign comparison. -/
theorem model_iff (k : K13.Model (primaryAssign P)) :
    Model (primaryAssign P) ↔ R3.Normal P ∧ Chosen (R3.signs P) := by
  constructor
  · rintro ⟨_,_,g,keep,sat⟩
    have base := k.1.trans (show K13.afterK13 ≤ R3.afterR3 by
      rw [R3.added_counts.1]; exact Nat.le_add_right ..)
    exact ⟨R3.normal_of_sat keep ((append_iff ..).mp sat).1,chosen_of_sat base keep sat⟩
  · exact fun h => extend (R3.extend k h.1) h.2

def layout (db : FastClauseDB) (rest : CNF) : Bool :=
  SphereReduction.layout fullPrefix rest afterSym db

theorem join {db : FastClauseDB} {rest : CNF} (ok : layout db rest = true)
    (m : Model a) (same : Agrees 1939 a g) (sat : rest.eval g = true) :
    ∃ b, Agrees 1939 a b ∧ fastDbEval b db := by
  obtain ⟨eq,sep⟩ := (SphereReduction.layout_iff ..).mp ok
  obtain ⟨base,lo,f,fix,done⟩ := m
  let b : Assign := fun i => if i < afterSym then f i else g i
  have keep : Agrees afterSym f b := fun _ hi => ite_eq_left hi
  have tail : rest.eval b = true := by
    refine (EncoderCircuit.cnf_eval_congr b g rest ?_).trans sat
    intro c hc l hl
    unfold b
    split
    · rename_i lt
      have small := (sep c hc l hl).resolve_right (not_le.mpr lt)
      exact (fix _ small).trans (same _ small).symm
    · rfl
  have all := (append_iff b fullPrefix rest).mpr ⟨(lo.stable keep).trans done,tail⟩
  refine ⟨b,keep_next fix base keep,fun i c hi => clause_eval_of_mem all ?_⟩
  have mem : some c ∈ db.toList := by simpa using Array.mem_of_getElem? hi
  rw [eq] at mem
  simpa using mem

end Db666.ThetaSym

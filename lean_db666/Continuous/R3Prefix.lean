import R3Count
import R3Gates

/-!
# Exact existential projection of the oriented R-III clauses

The two implications for a blocker only constrain it when true.
This is sufficient in both directions because a positive disjunction
is its only other occurrence. The earlier auxiliary values are retained.
-/

namespace Db666.R3

open Theta2610Encoder KSignedSum K13 D2Geometry KCompare

private opaque compiled (first : Nat) :
    {b : Nat × CNF // b = compile requests first} := ⟨_,rfl⟩

def block (first : Nat) : Nat × CNF := (compiled first).val

theorem block_eq (first : Nat) : block first = compile requests first :=
  (compiled first).property

def afterR3 : Nat := (R3.block afterK13).1

def added : CNF := (R3.block afterK13).2

def fullPrefix : CNF := K13.fullPrefix ++ R3.added

theorem block_counts (first : Nat) :
    (R3.block first).1 = first + 19348 ∧ (R3.block first).2.length = 39204 := by
  rw [block_eq]
  have h := compile_counts requests first
  simpa only [requests_tests_length, requests_length, Nat.reduceMul, Nat.reduceAdd] using h

theorem added_counts : afterR3 = afterK13 + 19348 ∧ R3.added.length = 39204 :=
  block_counts afterK13

variable {P : Pattern} {a g : Assign}

theorem projection (first : Nat) (base : 1939 ≤ first)
    (keep : Agrees 1939 (primaryAssign P) a) :
    (∃ f, Agrees first a f ∧ (R3.block first).2.eval f = true) ↔ Normal P := by
  rw [block_eq]
  constructor
  · rintro ⟨f,fixed,sat⟩
    exact (requests_iff (keep_next keep base fixed)).mp (compile_sound _ _ f sat)
  · intro h
    exact (compile_extend requests first (primaryAssign P) a base keep requests_small
      ((requests_iff (fun _ _ => rfl)).mpr h)).2.2

def Model (a : Assign) : Prop :=
  1939 ≤ afterR3 ∧ Below afterR3 R3.fullPrefix ∧
    ∃ g, Agrees 1939 a g ∧ R3.fullPrefix.eval g = true

theorem extend (model : K13.Model (primaryAssign P)) (h : Normal P) :
    R3.Model (primaryAssign P) := by
  obtain ⟨base,lo,a,fix,sat⟩ := model
  obtain ⟨g,keep,valid⟩ := (projection afterK13 base fix).mpr h
  have bounds : afterK13 ≤ afterR3 ∧ Below afterR3 R3.added := by
    rw [afterR3, added, block_eq]
    exact compile_bounds requests afterK13 base requests_small
  refine ⟨base.trans bounds.1,?_,g,keep_next fix base keep,
    (append_iff ..).mpr ⟨(lo.stable keep).trans sat,valid⟩⟩
  intro c hc l hl
  rcases List.mem_append.mp hc with h₁|h₂
  · exact (lo c h₁ l hl).trans_le bounds.1
  · exact bounds.2 c h₂ l hl

theorem normal_of_sat (keep : Agrees 1939 (primaryAssign P) a)
    (sat : R3.fullPrefix.eval a = true) : Normal P := by
  have h := ((append_iff a K13.fullPrefix R3.added).mp sat).2
  rw [added, block_eq] at h
  exact (requests_iff keep).mp (compile_sound _ _ _ h)

/-- For a pattern already realizable in the prefix through K13, the
only extra condition on its primaries is the oriented sink condition. -/
theorem model_iff (model : K13.Model (primaryAssign P)) :
    R3.Model (primaryAssign P) ↔ Normal P := by
  refine ⟨?_,extend model⟩
  rintro ⟨_,_,_,keep,sat⟩
  exact normal_of_sat keep sat

def layout (db : FastClauseDB) (rest : CNF) : Bool :=
  SphereReduction.layout R3.fullPrefix rest afterR3 db

theorem join {db : FastClauseDB} {rest : CNF} (ok : R3.layout db rest = true)
    (model : R3.Model a) (same : Agrees 1939 a g) (sat : rest.eval g = true) :
    ∃ b, Agrees 1939 a b ∧ fastDbEval b db := by
  obtain ⟨eq,sep⟩ := (SphereReduction.layout_iff ..).mp ok
  obtain ⟨base,lo,f,fix,done⟩ := model
  let b : Assign := fun i => if i < afterR3 then f i else g i
  have keep : Agrees afterR3 f b := fun _ hi => ite_eq_left hi
  have tail : rest.eval b = true := by
    refine (EncoderCircuit.cnf_eval_congr b g rest ?_).trans sat
    intro c hc l hl
    unfold b
    split
    · rename_i lt
      have small := (sep c hc l hl).resolve_right (not_le.mpr lt)
      exact (fix _ small).trans (same _ small).symm
    · rfl
  have all := (append_iff b R3.fullPrefix rest).mpr ⟨(lo.stable keep).trans done,tail⟩
  refine ⟨b,keep_next fix base keep,fun i c hi => clause_eval_of_mem all ?_⟩
  have mem : some c ∈ db.toList := by simpa using Array.mem_of_getElem? hi
  rw [eq] at mem
  simpa using mem

end Db666.R3

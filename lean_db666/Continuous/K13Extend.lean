import K13Prefix

/-!
# Extending a prefix by both claws

The signed laws suffice for every starting assignment that agrees on
the primary variables. The construction preserves the given values of all
earlier auxiliaries, including those of the first pole at the second pole.
-/

namespace Db666.K13

open KSignedSum EncoderCircuit

open D2Geometry KCompare

def Both (a : Assign) (s : Sides) : Prop := ∀ p, PairLaw p a s ∧ LegLaw p a s

variable {a fn : Assign} {s : Sides} {first : Nat}

theorem block_extend {p : Bool} (h : PairLaw p a s ∧ LegLaw p a s)
    (base : 1939 ≤ first) (old : Agrees 1939 a fn) :
    let out := block p first
    first ≤ out.pool.next ∧ Below out.pool.next out.cnf ∧
      ∃ g, Agrees first fn g ∧ Agrees 1939 a g ∧ out.cnf.eval g = true := by
  rw [block_eq]
  have ok := safe_compile (laws h.1 h.2) (Pool.start first)
  obtain ⟨bounds,g,fixed,v,sat⟩ := ok.run fn (Pool.start_valid base old)
  exact ⟨ok.le,bounds,g,fixed,v.keep,sat⟩

def Ext (a : Assign) (first : Nat) (fn : Assign) (out : Block) : Prop :=
  first ≤ out.pool.next ∧ Below out.pool.next out.cnf ∧
    ∃ g, Agrees first fn g ∧ Agrees 1939 a g ∧ out.cnf.eval g = true

private theorem combine {l r : Block} (h : Ext a first fn l)
    (j : ∀ f, first ≤ l.pool.next → Agrees 1939 a f → Ext a l.pool.next f r) :
    Ext a first fn ⟨r.pool,l.cnf ++ r.cnf⟩ := by
  obtain ⟨inc,lo,t,prev,primary,sat⟩ := h
  obtain ⟨inc',lo',g,keep,agree,done⟩ := j t inc primary
  refine ⟨inc.trans inc',?_,g,keep_next prev inc keep,agree,
    (append_iff ..).mpr ⟨(lo.stable keep).trans sat,done⟩⟩
  intro c hc l hl
  rcases List.mem_append.mp hc with left | right
  · exact (lo c left l hl).trans_le inc'
  · exact lo' c right l hl

theorem claws_extend (h : Both a s) (base : 1939 ≤ first) (old : Agrees 1939 a fn) :
    Ext a first fn (twoPoles first) :=
  combine (l := block false first) (r := block true (block false first).pool.next)
    (block_extend (h false) base old)
    (fun _ inc primary => block_extend (h true) (base.trans inc) primary)

def Model (a : Assign) : Prop :=
  1939 ≤ afterK13 ∧ Below afterK13 fullPrefix ∧
    ∃ g, Agrees 1939 a g ∧ fullPrefix.eval g = true

theorem extend (prefixModel : PrefixModel a) (h : Both a s) : Model a := by
  obtain ⟨fn,old,sat,bound⟩ := prefixModel
  have base : 1939 ≤ SphereReduction.nextVar := le_max_left ..
  have low : Below SphereReduction.nextVar archivedPrefix := bound.mono (le_max_right ..)
  obtain ⟨inc,lo,g,keep,agree,done⟩ := claws_extend h base old
  refine ⟨base.trans inc,?_,g,agree,(append_iff ..).mpr ⟨(low.stable keep).trans sat,done⟩⟩
  intro c hc l hl
  rcases List.mem_append.mp hc with left | right
  · exact (low c left l hl).trans_le inc
  · exact lo c right l hl

def layout (db : FastClauseDB) (rest : CNF) : Bool :=
  SphereReduction.layout fullPrefix rest afterK13 db

/-- Later families may be generated independently once they have been
checked to share only primary variables with the earlier blocks. -/
theorem join {db : FastClauseDB} {rest : CNF} (ok : layout db rest = true)
    (model : Model a) (same : Agrees 1939 a fn) (sat : rest.eval fn = true) :
    ∃ b, Agrees 1939 a b ∧ fastDbEval b db := by
  obtain ⟨eq,sep⟩ := (SphereReduction.layout_iff ..).mp ok
  obtain ⟨base,lo,g,fix,done⟩ := model
  let b : Assign := fun i => if i < afterK13 then g i else fn i
  have keep : Agrees afterK13 g b := fun _ hi => ite_eq_left hi
  have tail : rest.eval b = true := by
    refine (cnf_eval_congr b fn rest ?_).trans sat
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

end Db666.K13

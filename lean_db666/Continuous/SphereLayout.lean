import SphereRepresentative

/-!
# A checkable link to the clause database

The checker requires exact clause order and a single initial empty slot.
The proof of its implication to coverage and disjoint auxiliary ranges
is independent of the parser and the origin of the bytes.
-/

namespace Db666.D2Geometry.SphereReduction

def layout (pre rest : CNF) (first : ℕ) (db : FastClauseDB) : Bool :=
  (db.toList == none :: (pre ++ rest).map some) &&
    rest.all (fun c => c.all fun l => decide (l.var < 1939 ∨ first ≤ l.var))

def check (db : FastClauseDB) (rest : CNF) : Bool := layout archivedPrefix rest nextVar db

theorem layout_iff (pre rest : CNF) (first : ℕ) (db : FastClauseDB) :
    layout pre rest first db = true ↔
      db.toList = none :: (pre ++ rest).map some ∧
      ∀ c ∈ rest, ∀ l ∈ c, l.var < 1939 ∨ first ≤ l.var := by
  simp only [layout, Bool.and_eq_true,beq_iff_eq,List.all_eq_true,decide_eq_true_eq]

theorem check_sound {db : FastClauseDB} {rest : CNF} (ok : check db rest = true) :
    Covers db rest ∧ Separate rest := by
  obtain ⟨eq,sep⟩ := (layout_iff ..).mp ok
  refine ⟨fun i c lookup => ?_,sep⟩
  have mem : some c ∈ db.toList := by simpa using Array.mem_of_getElem? lookup
  rw [eq] at mem
  simpa using mem

theorem checked_reduction (db : FastClauseDB) (rest : CNF) (Q : Assign → Prop)
    (ok : check db rest = true) (leaves : Leaves db) (choose : Selects Q)
    (tail : ∀ a, Q a → ∃ b, KSignedSum.Agrees 1939 a b ∧ rest.eval b = true) :
    ¬ Nonempty Drawing :=
  no_separate db rest Q (check_sound ok).1 leaves choose (check_sound ok).2 tail

end Db666.D2Geometry.SphereReduction

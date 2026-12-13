import LSix
import LBase

/-! Local proofs can refer to T clauses at their old indices, with no
dependencies on the other 119443 cuts. Empty slots are never premises. -/

namespace Db666.ThetaT.LBatch

def addSelected (db : FastClauseDB) : List (Nat × TCutWitness) → FastClauseDB
  | [] => db
  | (i,w) :: rest => addSelected (fastDbSet db i w.clause) rest

def sparse : FastClauseDB := addSelected (generated []) selected

private theorem adds_sat {a : Assign} {db : FastClauseDB} {ws : List (Nat × TCutWitness)}
    (sat : fastDbEval a db) (clauses : ∀ row ∈ ws, row.2.clause.eval a = true) :
    fastDbEval a (addSelected db ws) := by
  induction ws generalizing db with
  | nil => exact sat
  | cons pair rest ih =>
    rcases pair with ⟨i,w⟩
    exact ih (fastDbEval_set sat (clauses (i,w) (by simp)))
      (fun r hr => clauses r (List.mem_cons_of_mem _ hr))

theorem generated_of_eval {a : Assign} {ws : List TCutWitness}
    (sat : (combined ws).eval a = true) : fastDbEval a (generated ws) := by
  intro i cl hi
  have mem : some cl ∈ (generated ws).toList := by simpa using Array.mem_of_getElem? hi
  have hcl : cl ∈ combined ws := by simpa [generated] using mem
  exact List.all_eq_true.mp sat cl hcl

theorem sparse_sat {a : Assign} (base : ThetaSym.fullPrefix.eval a = true)
    (parity : SatisfiesAllTris a graphs) : fastDbEval a sparse := by
  apply adds_sat
  · exact generated_of_eval (by simpa [combined] using base)
  · intro row mem
    exact verifyAllTCuts_sound six_valid a parity row.2 (List.mem_map_of_mem mem)

theorem sparse_cover {a : Assign} {certs : Batch} {keep : List Item}
    (cover : ∀ {b : Assign}, ThetaSym.fullPrefix.eval b = true →
      ∃ item ∈ keep, cubeSat b item.2 = true)
    (ok : certs.all Certificate.valid = true)
    (found : present certs sparse = true) (base : ThetaSym.fullPrefix.eval a = true)
    (parity : SatisfiesAllTris a graphs) :
    ∃ item ∈ remaining keep certs, cubeSat a item.2 = true := by
  obtain ⟨item,mem,hc⟩ := cover base
  have left := unrefuted (item := item) ok found (sparse_sat base parity) hc
  exact ⟨item,List.mem_filter.mpr ⟨mem,by simp [left]⟩,hc⟩

end Db666.ThetaT.LBatch

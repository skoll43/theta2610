import LBatch
import LSpan

/-!
# Reading indexed clauses after inserting six selected cuts

The base uses one-based row numbers. Inserting a clause at another
index preserves every existing clause, even when the array must grow.
All six selected IDs are distinct and larger than the base length.
-/

namespace Db666.ThetaT.LBatch

private theorem padded_read {db : FastClauseDB} {i : Nat} {c : Clause}
    (h : db[i]? = some (some c)) (n : Nat) :
    (pushNones n db)[i]? = some (some c) := by
  induction n generalizing db with
  | zero => exact h
  | succ n ih =>
    obtain ⟨lt,_⟩ := Array.getElem?_eq_some_iff.mp h
    apply ih
    rw [Array.getElem?_push, ite_eq_right lt.ne, h]

private theorem other_read {db : FastClauseDB} {i j : Nat} {c d : Clause}
    (h : db[i]? = some (some c)) (ne : j ≠ i) :
    (fastDbSet db j d)[i]? = some (some c) := by
  obtain ⟨lt,_⟩ := Array.getElem?_eq_some_iff.mp h
  unfold fastDbSet
  split
  · rename_i inRange
    rw [Array.getElem?_set_ne inRange ne]
    exact h
  split
  · rw [Array.getElem?_push, ite_eq_right lt.ne, h]
  · rw [Array.getElem?_push, ite_eq_right (by rw [pushNones_size]; omega)]
    exact padded_read h _

theorem addSelected_preserves {db : FastClauseDB} {i : Nat} {c : Clause}
    {ws : List (Nat × TCutWitness)} (h : db[i]? = some (some c))
    (miss : i ∉ ws.map Prod.fst) : (addSelected db ws)[i]? = some (some c) := by
  induction ws generalizing db with
  | nil => exact h
  | cons pair ws ih =>
    rcases pair with ⟨j,w⟩
    rw [List.map_cons, List.mem_cons, not_or] at miss
    exact ih (other_read h (Ne.symm miss.1)) miss.2

theorem addSelected_read (db : FastClauseDB) {ws : List (Nat × TCutWitness)}
    (unique : (ws.map Prod.fst).Nodup) {p : Nat × TCutWitness} (mem : p ∈ ws) :
    (addSelected db ws)[p.1]? = some (some p.2.clause) := by
  induction ws generalizing db with
  | nil => simp at mem
  | cons pair ws ih =>
    rcases pair with ⟨j,w⟩
    rw [List.map_cons,List.nodup_cons] at unique
    rw [addSelected]
    rcases List.mem_cons.mp mem with rfl | later
    · exact addSelected_preserves (fastDbSet_getElem?_self db j w.clause) unique.1
    · exact ih _ unique.2 later

theorem Span.read_base {cs : CNF} {stop : Nat} {rows : ClauseDB}
    (h : Span cs 0 stop rows) {r : Nat × Clause} (hr : r ∈ rows) :
    r.1 ≤ stop ∧ (none :: cs.map some).toArray[r.1]? = some (some r.2) := by
  obtain ⟨lo,atIndex⟩ := h.atRow r hr
  obtain ⟨bound,_⟩ := List.getElem?_eq_some_iff.mp atIndex
  have len := h.size
  refine ⟨by omega, ?_⟩
  rw [List.getElem?_toArray, show r.1 = (r.1 - (0+1)) + 1 by omega,
    List.getElem?_cons_succ, List.getElem?_map, atIndex, Option.map_some]

private theorem six_ids :
    (selected.map Prod.fst).Nodup ∧
      ((selected.map Prod.fst).all fun i => decide (484781 < i)) = true := by
  decide +kernel

theorem sparse_read {rows : ClauseDB} (h : Span ThetaSym.fullPrefix 0 484781 rows) :
    ∀ r ∈ rows ++ (selected.map fun p => (p.1,p.2.clause)), sparse[r.1]? = some (some r.2) := by
  intro r hr
  rcases List.mem_append.mp hr with base | cuts
  · obtain ⟨le,eq⟩ := h.read_base base
    apply addSelected_preserves (db := generated []) (ws := selected)
    · simpa only [generated, combined, List.map_nil, List.append_nil] using eq
    · intro mem
      exact le.not_gt (of_decide_eq_true (List.all_eq_true.mp six_ids.2 _ mem))
  · obtain ⟨p,mem,rfl⟩ := List.mem_map.mp cuts
    exact addSelected_read (generated []) six_ids.1 mem

theorem present_of_lookup {certs : Batch} {rows : ClauseDB} {db : FastClauseDB}
    (read : ∀ r ∈ rows, db[r.1]? = some (some r.2))
    (cover : ∀ cert ∈ certs, cert.table ⊆ rows) :
    present certs db = true := by
  apply List.all_eq_true.mpr
  intro cert hcert
  apply List.all_eq_true.mpr
  intro r hr
  exact beq_iff_eq.mpr (read r (cover cert hcert hr))

/-- It suffices to check historical row numbers on the used part of
the prefix. The extra rows and their indices are fixed by the six cuts. -/
theorem inputsOK_of_span {rows : ClauseDB} (h : Span ThetaSym.fullPrefix 0 484781 rows)
    (cover : ∀ cert ∈ certificates,
      cert.table ⊆ rows ++ (selected.map fun p => (p.1,p.2.clause))) : inputsOK = true :=
  present_of_lookup (sparse_read h) cover

end Db666.ThetaT.LBatch

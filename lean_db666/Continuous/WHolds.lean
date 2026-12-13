import QSegment

/-!
# Independent checks of blocks against a shared history

A history is a list of packed pairs of clause identifier and signed clause.
Each block checks its requested sublist on the integers. It must also prove
that its actual RUP outputs equal the decoded entries it publishes. Thus the
common history can be computed in advance without trusting any of its rows.
-/

namespace Db666.ThetaT.LBatch.W

def Holds (a : Assign) (rows : List Nat) : Prop :=
  dbEval a (rows.map Packed.entry) = true

theorem extend {a : Assign} {prev needs made : List Nat} {steps : List LratStep}
    (part : needs.isSublist prev = true)
    (valid : LRup.segment (needs.map Packed.entry) steps = true)
    (publishes : LRup.outputs steps = made.map Packed.entry)
    (sat : Holds a prev) : Holds a (made ++ prev) := by
  have used : Holds a needs := List.all_eq_true.mpr fun r hr =>
    List.all_eq_true.mp sat r (((List.isSublist_iff_sublist.mp part).map Packed.entry).subset hr)
  have proved := LRup.segment_sound valid used
  rw [publishes] at proved
  unfold Holds
  rw [List.map_append, dbEval, List.all_append]
  exact Bool.and_eq_true_iff.mpr ⟨proved,sat⟩

theorem close {a : Assign} {rows : List Nat} (sat : Holds a rows)
    {n : Nat} (mem : n ∈ rows) (empty : (Packed.entry n).2 = []) : False := by
  have bad := List.all_eq_true.mp sat _ (List.mem_map_of_mem (f := Packed.entry) mem)
  rw [empty] at bad
  contradiction

end Db666.ThetaT.LBatch.W

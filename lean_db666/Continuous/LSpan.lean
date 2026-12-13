import LInput

/-!
# Sparse checks of numbered clauses

The interval of global row numbers is open at start and closed at stop.
Each block can be checked separately and combined by concatenation.
-/

namespace Db666.ThetaT.LBatch

def fits : CNF → Nat → ClauseDB → Bool
  | _, _, [] => true
  | [], _, _ => false
  | c::cs, i, (j,d)::ds => if j == i then c == d && fits cs (i+1) ds
                           else fits cs (i+1) ((j,d)::ds)

structure Span (cs : CNF) (start stop : Nat) (rows : ClauseDB) : Prop where
  size : cs.length + start = stop
  atRow : ∀ r ∈ rows, start < r.1 ∧ cs[r.1 - (start+1)]? = some r.2

theorem Span.of_fits {cs : CNF} {start stop : Nat} {rows : ClauseDB}
    (len : cs.length + start = stop) (ok : fits cs (start+1) rows = true) :
    Span cs start stop rows := by
  refine ⟨len,?_⟩
  clear len
  induction cs generalizing start rows with
  | nil =>
    cases rows with
    | nil => simp
    | cons => simp [fits] at ok
  | cons c cs ih =>
    intro r hr
    have advance (rest : ClauseDB) (check : fits cs (start+1+1) rest = true)
        (inRest : r ∈ rest) :
        start < r.1 ∧ (c::cs)[r.1 - (start+1)]? = some r.2 := by
      obtain ⟨lo,eq⟩ := ih check r inRest
      refine ⟨by omega, ?_⟩
      rw [show r.1 - (start+1) = (r.1 - (start+1+1)) + 1 by omega,
        List.getElem?_cons_succ, eq]
    rcases rows with _|⟨⟨j,d⟩,ds⟩
    · simp at hr
    rw [fits] at ok
    split at ok
    · rename_i matchId
      obtain ⟨matchRow,tail⟩ := Bool.and_eq_true _ _ |>.mp ok
      rcases List.mem_cons.mp hr with rfl | later
      · simp only [beq_iff_eq.mp matchId, beq_iff_eq.mp matchRow, Nat.lt_succ_self,
          Nat.sub_self, List.getElem?_cons_zero, and_self]
      · exact advance ds tail later
    · exact advance _ ok hr

theorem Span.append {cs ds : CNF} {start mid stop : Nat} {xs ys : ClauseDB}
    (l : Span cs start mid xs) (r : Span ds mid stop ys) :
    Span (cs ++ ds) start stop (xs ++ ys) := by
  have leftLen := l.size
  have rightLen := r.size
  constructor
  · rw [List.length_append]
    omega
  intro p hp
  rcases List.mem_append.mp hp with first | second
  · obtain ⟨lo,eq⟩ := l.atRow p first
    obtain ⟨bound,_⟩ := List.getElem?_eq_some_iff.mp eq
    exact ⟨lo,(List.getElem?_append_left bound).trans eq⟩
  · obtain ⟨lo,eq⟩ := r.atRow p second
    refine ⟨by omega, ?_⟩
    rw [List.getElem?_append_right (by omega),
      show p.1 - (start+1) - cs.length = p.1 - (mid+1) by omega, eq]

end Db666.ThetaT.LBatch

import R3Base

/-!
# Oriented R-III. One-way blocker variables

Number the tests consecutively from the free cursor. Each pair of clauses
enforces only the implication from its blocker to unequal inputs. A request
ends with one clause containing all positive blockers, then the goal literal.
The accumulator holds the reversed clause prefix for a tail-recursive pass.
-/

namespace Db666.R3

open KSignedSum K13

def blocker (u : (Lit × Lit) × Nat) : Lit := ⟨u.2, true⟩

def gate (u : (Lit × Lit) × Nat) : CNF :=
  [[(blocker u).neg, u.1.1.neg, u.1.2.neg],
   [(blocker u).neg, u.1.1, u.1.2]]

def Request.emit (r : Request) (first : Nat) : CNF :=
  let numbered := r.tests.zipIdx first
  numbered.flatMap gate ++ [numbered.map blocker ++ [r.goal]]

private def push (out : Nat × CNF) (r : Request) : Nat × CNF :=
  (out.1 + r.tests.length, (r.emit out.1).reverseAux out.2)

def compile (rs : List Request) (first : Nat) : Nat × CNF :=
  let out := rs.foldl push (first, [])
  (out.1, out.2.reverse)

private theorem fold_push (rs : List Request) (first : Nat) (acc : CNF) :
    let out := rs.foldl push (first, [])
    rs.foldl push (first, acc) = (out.1, out.2 ++ acc) := by
  induction rs generalizing first acc with
  | nil => rfl
  | cons r rs ih =>
    simp only [List.foldl_cons, push, List.reverseAux_eq, List.append_nil]
    rw [ih (first + r.tests.length) ((r.emit first).reverse ++ acc),
      ih (first + r.tests.length) (r.emit first).reverse]
    simp only [List.append_assoc]

theorem compile_nil (first : Nat) : compile [] first = (first, []) := rfl

theorem compile_cons (r : Request) (rs : List Request) (first : Nat) :
    compile (r :: rs) first =
      let out := compile rs (first + r.tests.length)
      (out.1, r.emit first ++ out.2) := by
  simp only [compile, List.foldl_cons, push, List.reverseAux_eq, List.append_nil]
  rw [fold_push rs (first + r.tests.length) (r.emit first).reverse]
  simp only [List.reverse_append, List.reverse_reverse]

theorem gate_iff (u : (Lit × Lit) × Nat) (a : Assign) :
    (gate u).eval a = true ↔ (a u.2 = true → u.1.1.eval a ≠ u.1.2.eval a) := by
  have hb : (blocker u).eval a = a u.2 := by simp [blocker, Lit.eval]
  simp only [gate, CNF.eval, Clause.eval, List.all_cons, List.all_nil, List.any_cons,
    List.any_nil, lit_eval_neg, hb]
  cases a u.2 <;> cases u.1.1.eval a <;> cases u.1.2.eval a <;> decide

private theorem numbered_mem {r : Request} {first : Nat} {u : (Lit × Lit) × Nat}
    (mem : u ∈ r.tests.zipIdx first) : u.1 ∈ r.tests := by
  obtain ⟨_, _, eq⟩ := List.mem_zipIdx (x := u.1) (i := u.2) mem
  rw [eq]
  exact List.getElem_mem _

theorem Request.emit_iff (r : Request) (first : Nat) (a : Assign) :
    (r.emit first).eval a = true ↔
      (∀ u ∈ r.tests.zipIdx first, a u.2 = true → u.1.1.eval a ≠ u.1.2.eval a) ∧
      ((∃ u ∈ r.tests.zipIdx first, a u.2 = true) ∨ r.goal.eval a = true) := by
  rw [emit, append_iff, blocks_iff]
  simp only [gate_iff]
  simp only [CNF.eval, List.all_cons, List.all_nil, Bool.and_true, Clause.eval,
    List.any_append, Bool.or_eq_true, List.any_cons, List.any_nil, Bool.or_false,
    List.any_eq_true, List.mem_map]
  constructor
  · rintro ⟨gates, (⟨l, ⟨u, mem, rfl⟩, val⟩ | goal)⟩
    · exact ⟨gates, .inl ⟨u, mem, by simpa [blocker, Lit.eval] using val⟩⟩
    · exact ⟨gates, .inr goal⟩
  · rintro ⟨gates, (⟨u, mem, val⟩ | goal)⟩
    · exact ⟨gates, .inl ⟨blocker u, ⟨u, mem, rfl⟩, by simp [blocker, Lit.eval, val]⟩⟩
    · exact ⟨gates, .inr goal⟩

theorem Request.emit_sound (r : Request) (first : Nat) (a : Assign)
    (sat : (r.emit first).eval a = true) : r.Holds a := by
  obtain ⟨gates, ⟨u, mem, val⟩ | goal⟩ := (r.emit_iff first a).mp sat
  · exact .inl ⟨u.1, numbered_mem mem, gates u mem val⟩
  · exact .inr goal

theorem compile_sound (rs : List Request) (first : Nat) (a : Assign)
    (sat : (compile rs first).2.eval a = true) : ∀ r ∈ rs, r.Holds a := by
  induction rs generalizing first with
  | nil => simp
  | cons r rs ih =>
    rw [compile_cons] at sat
    obtain ⟨one, rest⟩ := (append_iff ..).mp sat
    intro t mem
    rcases List.mem_cons.mp mem with rfl | tail
    · exact t.emit_sound first a one
    · exact ih _ rest _ tail

theorem Request.emit_below (r : Request) (first : Nat) (base : 1939 ≤ first)
    (small : r.Small) : Below (first + r.tests.length) (r.emit first) := by
  intro c hc l hl
  rcases List.mem_append.mp hc with body | last
  · obtain ⟨u, mem, clause⟩ := List.mem_flatMap.mp body
    have out := (List.mem_zipIdx (x := u.1) (i := u.2) mem).2.1
    obtain ⟨left,right⟩ := small.1 u.1 (numbered_mem mem)
    simp only [gate, List.mem_cons, List.not_mem_nil, or_false] at clause
    rcases clause with rfl | rfl <;>
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hl <;>
      rcases hl with rfl | rfl | rfl
    all_goals first | omega | (simp only [Lit.neg, blocker]; omega)
  · obtain rfl := List.eq_of_mem_singleton last
    rcases List.mem_append.mp hl with named | goal
    · obtain ⟨u, mem, rfl⟩ := List.mem_map.mp named
      exact (List.mem_zipIdx (x := u.1) (i := u.2) mem).2.1
    · obtain rfl := List.eq_of_mem_singleton goal
      exact small.2.trans_le (base.trans (Nat.le_add_right ..))

theorem compile_bounds (rs : List Request) (first : Nat) (base : 1939 ≤ first)
    (small : ∀ r ∈ rs, r.Small) :
    let out := compile rs first
    first ≤ out.1 ∧ Below out.1 out.2 := by
  induction rs generalizing first with
  | nil => exact ⟨le_rfl, by simp [Below,compile_nil]⟩
  | cons r rs ih =>
    have inc : first ≤ first + r.tests.length := Nat.le_add_right ..
    obtain ⟨le,lo⟩ := ih _ (base.trans inc) (fun _ h => small _ (List.mem_cons_of_mem r h))
    rw [compile_cons]
    refine ⟨inc.trans le, ?_⟩
    intro c hc l hl
    rcases List.mem_append.mp hc with one | rest
    · exact (r.emit_below first base (small _ List.mem_cons_self) c one l hl).trans_le le
    · exact lo c rest l hl

/-- A canonical extension sets each blocker to the XOR of its two
primary literals. All variables outside this request keep their values. -/
def Request.assign (r : Request) (first : Nat) (a f : Assign) : Assign :=
  fun i => if h : first ≤ i ∧ i < first + r.tests.length then
    let t := r.tests[i - first]'(by omega)
    t.1.eval a != t.2.eval a
  else f i

theorem Request.assign_keep (r : Request) (first : Nat) (a f : Assign) :
    Agrees first f (r.assign first a f) := by
  intro i hi
  exact dite_eq_right fun h => hi.not_ge h.1

theorem Request.assign_test (r : Request) (first : Nat) (a f : Assign)
    {u : (Lit × Lit) × Nat} (mem : u ∈ r.tests.zipIdx first) :
    r.assign first a f u.2 = true ↔ u.1.1.eval a ≠ u.1.2.eval a := by
  obtain ⟨lo, hi, eq⟩ := List.mem_zipIdx (x := u.1) (i := u.2) mem
  rw [assign, dite_eq_left ⟨lo,hi⟩, bne_iff_ne, eq]

theorem Request.emit_extend (r : Request) (first : Nat) (a f : Assign)
    (base : 1939 ≤ first) (keep : Agrees 1939 a f)
    (small : r.Small) (sat : r.Holds a) :
    (r.emit first).eval (r.assign first a f) = true := by
  have fixed (l : Lit) (low : l.var < 1939) : l.eval (r.assign first a f) = l.eval a := by
    rw [Lit.eval,r.assign_keep first a f _ (low.trans_le base),keep _ low]
    rfl
  apply (r.emit_iff ..).mpr
  constructor
  · intro u mem val
    obtain ⟨left,right⟩ := small.1 u.1 (numbered_mem mem)
    rw [fixed _ left, fixed _ right]
    exact (r.assign_test first a f mem).mp val
  · rcases sat with ⟨p,mem,ne⟩ | goal
    · obtain ⟨k,hi,rfl⟩ := List.mem_iff_getElem.mp mem
      have pos : k < (r.tests.zipIdx first).length := by simpa using hi
      have witness : (r.tests[k],first + k) ∈ r.tests.zipIdx first :=
        List.mem_iff_getElem.mpr ⟨k,pos,List.getElem_zipIdx pos⟩
      exact .inl ⟨_, witness, (r.assign_test first a f witness).mpr ne⟩
    · exact .inr ((fixed _ small.2).trans goal)

theorem compile_extend (rs : List Request) (first : Nat) (a f : Assign)
    (base : 1939 ≤ first) (keep : Agrees 1939 a f)
    (small : ∀ r ∈ rs, r.Small) (sat : ∀ r ∈ rs, r.Holds a) :
    let out := compile rs first
    first ≤ out.1 ∧ Below out.1 out.2 ∧
      ∃ g, Agrees first f g ∧ out.2.eval g = true := by
  induction rs generalizing first f with
  | nil => exact ⟨le_rfl, by simp [Below,compile_nil], f, fun _ _ => rfl, rfl⟩
  | cons r rs ih =>
    have inc : first ≤ first + r.tests.length := Nat.le_add_right ..
    have low := r.emit_below first base (small _ List.mem_cons_self)
    have one := r.emit_extend first a f base keep (small _ List.mem_cons_self)
      (sat _ List.mem_cons_self)
    have prev := r.assign_keep first a f
    have primary : Agrees 1939 a (r.assign first a f) :=
      fun i hi => (prev i (hi.trans_le base)).trans (keep i hi)
    obtain ⟨_,_,g,fixed,rest⟩ := ih _ _ (base.trans inc) primary
      (fun _ h => small _ (List.mem_cons_of_mem r h))
      (fun _ h => sat _ (List.mem_cons_of_mem r h))
    have bounds := compile_bounds (r :: rs) first base small
    refine ⟨bounds.1, bounds.2, g, fun i hi => (fixed i (hi.trans_le inc)).trans (prev i hi), ?_⟩
    rw [compile_cons]
    exact (append_iff ..).mpr ⟨(low.stable fixed).trans one, rest⟩

theorem Request.emit_length (r : Request) (first : Nat) :
    (r.emit first).length = 2 * r.tests.length + 1 := by
  have two (xs : List ((Lit × Lit) × Nat)) : (xs.flatMap gate).length = 2 * xs.length := by
    induction xs with
    | nil => rfl
    | cons u xs ih =>
      rw [List.flatMap_cons, List.length_append, ih, List.length_cons]
      change 2 + 2 * xs.length = _
      omega
  rw [emit, List.length_append, two, List.length_zipIdx]
  rfl

theorem compile_counts (rs : List Request) (first : Nat) :
    let n := (rs.map fun r => r.tests.length).sum
    let out := compile rs first
    out.1 = first + n ∧ out.2.length = 2 * n + rs.length := by
  induction rs generalizing first with
  | nil => exact ⟨rfl,rfl⟩
  | cons r rs ih =>
    obtain ⟨cursor,size⟩ := ih (first + r.tests.length)
    simp only [compile_cons, List.map_cons, List.sum_cons, List.length_cons, List.length_append,
      Request.emit_length,cursor,size]
    omega

end Db666.R3

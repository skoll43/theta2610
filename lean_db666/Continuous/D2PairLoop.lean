import D2PairStep

/-!
# D2-06. The complete chord-pair loop for a cut

Visit every larger edge in the allocated table for each successive base
edge. A job carries the two table lookups and the strict edge comparison.
The loop threads all three caches and the cursor through the individual
steps. It retains their outputs in execution order.
-/

namespace Db666.D2Geometry

open D2Incidence Theta2610Encoder KSignedSum ChordInput

structure PairRun where
  state : PairState
  cnf : CNF
  rows : List PairOutput

namespace PairCut

structure Job (c : Cut theta2610SimpleGraph) (first : ℕ) where
  q : ChordInput
  n : ℕ
  d : ChordInput
  m : ℕ
  hq : (q, n) ∈ alloc (forCut c) first
  hd : (d, m) ∈ alloc (forCut c) first
  lt : q.f < d.f

variable {c : Cut theta2610SimpleGraph} {first : ℕ}

theorem Job.left (j : Job c first) : j.q.c = c :=
  mem_forCut.mp (mem_alloc.mp ⟨j.n, j.hq⟩)

theorem Job.right (j : Job c first) : j.d.c = c :=
  mem_forCut.mp (mem_alloc.mp ⟨j.m, j.hd⟩)

theorem Job.same (j : Job c first) : j.q.c = j.d.c := j.left.trans j.right.symm

def pairs (c : Cut theta2610SimpleGraph) (first : ℕ) : List (Job c first) :=
  let rows := (alloc (forCut c) first).attach
  rows.flatMap fun x => rows.filterMap fun y =>
    if lt : x.val.1.f < y.val.1.f then
      some ⟨x.val.1, x.val.2, y.val.1, y.val.2, x.property, y.property, lt⟩
    else none

theorem mem_pairs (j : Job c first) : j ∈ pairs c first := by
  rw [pairs]
  exact List.mem_flatMap.mpr ⟨⟨(j.q, j.n), j.hq⟩, List.mem_attach _ _,
    List.mem_filterMap.mpr ⟨⟨(j.d, j.m), j.hd⟩, List.mem_attach _ _, dite_eq_left j.lt⟩⟩

/-- In particular, adjacent chords are included. -/
theorem pair_present (first : ℕ) {q d : ChordInput}
    (hq : q.c = c) (hd : d.c = c) (lt : q.f < d.f) :
    ∃ j ∈ pairs c first, j.q = q ∧ j.d = d := by
  obtain ⟨n, hn⟩ := (mem_alloc (first := first)).mpr (mem_forCut.mpr hq)
  obtain ⟨m, hm⟩ := (mem_alloc (first := first)).mpr (mem_forCut.mpr hd)
  exact ⟨⟨q, n, d, m, hn, hm, lt⟩, mem_pairs _, rfl, rfl⟩

private theorem alloc_inputs (qs : List ChordInput) (start : ℕ) :
    (alloc qs start).map Prod.fst = qs := by
  induction qs generalizing start with
  | nil => rfl
  | cons q qs ih => simp [alloc, ih]

/-- Lexicographic order agrees with the nested loop on sorted edge numbers. -/
theorem pairs_sorted (c : Cut theta2610SimpleGraph) (first : ℕ) :
    (pairs c first).Pairwise fun i j =>
      i.q.f < j.q.f ∨ i.q.f = j.q.f ∧ i.d.f < j.d.f := by
  let rows := (alloc (forCut c) first).attach
  have map : rows.map (fun x => x.val.1) = forCut c :=
    (List.attach_map_val (f := Prod.fst)).trans (alloc_inputs _ _)
  have sorted := forCut_sorted c
  rw [← map, List.pairwise_map] at sorted
  apply List.pairwise_flatMap.mpr
  constructor
  · intro x _
    apply List.pairwise_filterMap.mpr
    refine sorted.imp ?_
    intro y z lt j hj k hk
    split at hj <;> try contradiction
    split at hk <;> try contradiction
    obtain rfl := Option.some.inj hj
    obtain rfl := Option.some.inj hk
    exact .inr ⟨rfl, lt⟩
  · refine sorted.imp ?_
    intro x y lt j hj k hk
    obtain ⟨_, _, eq⟩ := List.mem_filterMap.mp hj
    obtain ⟨_, _, eq'⟩ := List.mem_filterMap.mp hk
    split at eq <;> try contradiction
    split at eq' <;> try contradiction
    obtain rfl := Option.some.inj eq
    obtain rfl := Option.some.inj eq'
    exact .inl lt

theorem pairs_nodup (c : Cut theta2610SimpleGraph) (first : ℕ) :
    ((pairs c first).map fun j => (j.q.f, j.d.f)).Nodup := by
  apply List.pairwise_map.mpr
  refine (pairs_sorted c first).imp ?_
  intro i j lt eq
  rcases lt with lt | ⟨_, lt⟩
  · exact lt.ne (congrArg Prod.fst eq)
  · exact lt.ne (congrArg Prod.snd eq)

def loop (mirror : Bool) : PairState → List (Job c first) → PairRun
  | s, [] => ⟨s, [], []⟩
  | s, j :: js =>
    let o := s.step mirror j.q j.n j.d j.m j.same
    let rest := loop mirror o.state js
    ⟨rest.state, o.cnf ++ rest.cnf, o :: rest.rows⟩

def pairRun (mirror : Bool) (c : Cut theta2610SimpleGraph) (first : ℕ) : PairRun :=
  loop mirror (PairState.initial (first + usage (forCut c))) (pairs c first)

/-- Emit the chord fields before the signed constraints for all pairs. -/
def run (mirror : Bool) (c : Cut theta2610SimpleGraph) (first : ℕ) : PairRun :=
  let out := pairRun mirror c first
  {out with cnf := batchCNF (forCut c) first ++ out.cnf}

theorem loop_length (mirror : Bool) (s : PairState) (js : List (Job c first)) :
    (loop mirror s js).rows.length = js.length := by
  induction js generalizing s with
  | nil => rfl
  | cons j js ih => simp [loop, ih]

theorem run_rows (mirror : Bool) (c : Cut theta2610SimpleGraph) (first : ℕ) :
    (run mirror c first).rows.length = (pairs c first).length :=
  loop_length mirror (PairState.initial _) _

def StepExtends (mirror : Bool) (c : Cut theta2610SimpleGraph) (first : ℕ)
    (R : PairState → Assign → Prop) : Prop :=
  ∀ (s : PairState) (fn : Assign), R s fn → first + usage (forCut c) ≤ s.next →
    (batchCNF (forCut c) first).eval fn = true → ∀ j : Job c first,
    let o := s.step mirror j.q j.n j.d j.m j.same
    ∃ g : Assign, Agrees s.next fn g ∧ o.cnf.eval g = true ∧ s.next ≤ o.state.next ∧
      R o.state g ∧ ∀ k ∈ o.cnf, ∀ l ∈ k, l.var < o.state.next

variable {mirror : Bool} {R : PairState → Assign → Prop}

/-- The next step still sees the same table because every field clause
is bounded by the end of the table allocation. -/
private theorem keep_table {fn g : Assign} {n : ℕ} (base : 1939 ≤ first)
    (lo : first + usage (forCut c) ≤ n) (keep : Agrees n fn g)
    (fields : (batchCNF (forCut c) first).eval fn = true) :
    (batchCNF (forCut c) first).eval g = true :=
  (EncoderCircuit.cnf_eval_congr g fn _ (fun k hk l hl =>
    keep _ ((batch_below (forCut c) first base k hk l hl).trans_le lo))).trans fields

theorem loop_extend (base : 1939 ≤ first) (one : StepExtends mirror c first R)
    (s : PairState) (fn : Assign) (ok : R s fn) (lo : first + usage (forCut c) ≤ s.next)
    (fields : (batchCNF (forCut c) first).eval fn = true) (js : List (Job c first)) :
    let out := loop mirror s js
    ∃ g : Assign, Agrees s.next fn g ∧ out.cnf.eval g = true ∧ s.next ≤ out.state.next ∧
      R out.state g ∧ ∀ k ∈ out.cnf, ∀ l ∈ k, l.var < out.state.next := by
  induction js generalizing s fn with
  | nil => exact ⟨fn, fun _ _ => rfl, rfl, le_rfl, ok, by simp [loop]⟩
  | cons j js ih =>
    let o := s.step mirror j.q j.n j.d j.m j.same
    obtain ⟨a, keep, sat, grow, stepOk, below⟩ := one s fn ok lo fields j
    obtain ⟨g, fix, rest, grows, finalOk, bounds⟩ :=
      ih o.state a stepOk (lo.trans grow) (keep_table base lo keep fields)
    simp only [loop, append_iff]
    refine ⟨g, fun i hi => (fix i (hi.trans_le grow)).trans (keep i hi),
      ⟨?_, rest⟩, grow.trans grows, finalOk, ?_⟩
    · exact (EncoderCircuit.cnf_eval_congr g a _ (fun k hk l hl =>
        fix _ (below k hk l hl))).trans sat
    · intro k hk l hl
      rcases List.mem_append.mp hk with head | tail
      · exact (below k head l hl).trans_le grows
      · exact bounds k tail l hl

theorem run_extend (base : 1939 ≤ first) (fn : Assign)
    (init : ∀ g, Agrees first fn g → R (PairState.initial (first + usage (forCut c))) g)
    (one : StepExtends mirror c first R) :
    let out := run mirror c first
    ∃ g : Assign, Agrees first fn g ∧ out.cnf.eval g = true ∧
      first + usage (forCut c) ≤ out.state.next ∧ R out.state g ∧
      ∀ k ∈ out.cnf, ∀ l ∈ k, l.var < out.state.next := by
  obtain ⟨a, agree, fields⟩ := batch_extend (forCut c) first base fn
  obtain ⟨g, fix, sat, grow, finalOk, below⟩ := loop_extend base one _ a (init a agree)
    le_rfl fields (pairs c first)
  refine ⟨g, fun i hi => (fix i (Nat.lt_add_right _ hi)).trans (agree i hi),
    (append_iff ..).mpr ⟨keep_table base le_rfl fix fields, sat⟩, grow, finalOk, ?_⟩
  intro k hk l hl
  rcases List.mem_append.mp hk with head | tail
  · exact (batch_below (forCut c) first base k head l hl).trans_le grow
  · exact below k tail l hl

end PairCut
end Db666.D2Geometry

import D2PairLoop

/-!
# D2-06. Running the chord-pair block across cuts

Each cut starts with empty caches at the cursor returned by the previous
cut. The output keeps the per-cut runs and concatenates their clauses
in emission order.
-/

namespace Db666.D2Geometry.PairFamily

open D2Incidence KSignedSum D2ThetaRotation

abbrev ThetaCut := Cut theta2610SimpleGraph

structure Output where
  next : ℕ
  cnf : CNF
  runs : List PairRun

def run (mirror : Bool) : List ThetaCut → ℕ → Output
  | [], first => ⟨first, [], []⟩
  | c :: cs, first =>
    let out := PairCut.run mirror c first
    let rest := run mirror cs out.state.next
    ⟨rest.next, out.cnf ++ rest.cnf, out :: rest.runs⟩

def CutExtends (mirror : Bool) (primary : Assign) (c : ThetaCut) : Prop :=
  ∀ first : ℕ, 1939 ≤ first → ∀ fn, Agrees 1939 primary fn →
    let out := PairCut.run mirror c first
    ∃ g : Assign, Agrees first fn g ∧ out.cnf.eval g = true ∧
      first ≤ out.state.next ∧ ∀ k ∈ out.cnf, ∀ l ∈ k, l.var < out.state.next

variable {mirror : Bool} {primary : Assign}

theorem run_append (mirror : Bool) (left right : List ThetaCut) (first : ℕ) :
    run mirror (left ++ right) first =
      let x := run mirror left first
      let y := run mirror right x.next
      ⟨y.next, x.cnf ++ y.cnf, x.runs ++ y.runs⟩ := by
  induction left generalizing first with
  | nil => rfl
  | cons c cs ih => simp only [List.cons_append, run, ih, List.append_assoc]

theorem runs_length (mirror : Bool) (cuts : List ThetaCut) (first : ℕ) :
    (run mirror cuts first).runs.length = cuts.length := by
  induction cuts generalizing first with
  | nil => rfl
  | cons c cs ih => simp only [run, List.length_cons, ih]

theorem cnf_runs (mirror : Bool) (cuts : List ThetaCut) (first : ℕ) :
    (run mirror cuts first).cnf = (run mirror cuts first).runs.flatMap PairRun.cnf := by
  induction cuts generalizing first with
  | nil => rfl
  | cons c cs ih => simp only [run, List.flatMap_cons, ih]

/-- Each extension preserves all primary literals and the clauses of
every preceding cut, including outputs of the preceding local caches. -/
theorem run_extend (cuts : List ThetaCut)
    (one : ∀ c ∈ cuts, CutExtends mirror primary c) (first : ℕ) (base : 1939 ≤ first)
    (fn : Assign) (keep : Agrees 1939 primary fn) :
    let out := run mirror cuts first
    ∃ g : Assign, Agrees first fn g ∧ out.cnf.eval g = true ∧
      first ≤ out.next ∧ ∀ k ∈ out.cnf, ∀ l ∈ k, l.var < out.next := by
  induction cuts generalizing first fn with
  | nil => exact ⟨fn, fun _ _ => rfl, rfl, le_rfl, by simp [run]⟩
  | cons c cs ih =>
    let row := PairCut.run mirror c first
    obtain ⟨a, fixed, sat, grow, below⟩ := one c List.mem_cons_self first base fn keep
    have prim : Agrees 1939 primary a :=
      fun i hi => (fixed i (hi.trans_le base)).trans (keep i hi)
    obtain ⟨g, agree, rest, grows, bounds⟩ :=
      ih (fun d hd => one d (List.mem_cons_of_mem _ hd)) row.state.next (base.trans grow) a prim
    refine ⟨g, fun i hi => (agree i (hi.trans_le grow)).trans (fixed i hi),
      (append_iff ..).mpr ⟨?_, rest⟩, grow.trans grows, ?_⟩
    · exact (EncoderCircuit.cnf_eval_congr g a row.cnf (fun k hk l hl =>
        agree _ (below k hk l hl))).trans sat
    · intro k hk l hl
      rcases List.mem_append.mp hk with head | tail
      · exact (below k head l hl).trans_le grows
      · exact bounds k tail l hl

theorem run_preserves (cuts : List ThetaCut)
    (one : ∀ c ∈ cuts, CutExtends mirror primary c) (first : ℕ) (base : 1939 ≤ first)
    (fn : Assign) (keep : Agrees 1939 primary fn) (old : CNF)
    (below : ∀ k ∈ old, ∀ l ∈ k, l.var < first) (sat : old.eval fn = true) :
    let out := run mirror cuts first
    ∃ g : Assign, Agrees first fn g ∧ (old ++ out.cnf).eval g = true ∧
      first ≤ out.next ∧ ∀ k ∈ old ++ out.cnf, ∀ l ∈ k, l.var < out.next := by
  obtain ⟨g, agree, rows, grows, bounds⟩ := run_extend cuts one first base fn keep
  refine ⟨g, agree, (append_iff ..).mpr ⟨?_, rows⟩, grows, ?_⟩
  · exact (EncoderCircuit.cnf_eval_congr g fn old (fun k hk l hl =>
      agree _ (below k hk l hl))).trans sat
  · intro k hk l hl
    rcases List.mem_append.mp hk with head | tail
    · exact (below k head l hl).trans_le grows
    · exact bounds k tail l hl

private abbrev Vertex := Fin theta2610SimpleGraph.numVerts
private abbrev Link := Fin theta2610SimpleGraph.numEdges

private def other (u : Vertex) (e : Link) : Vertex :=
  let ends := theta2610SimpleGraph.endpoints e
  if ends.1 == u then ends.2 else ends.1

private def build (u : Vertex) (e f : Link) : Option ThetaCut :=
  let x := other u e
  let y := other u f
  let edge := theta2610SimpleGraph.endpoints
  if h : e ≠ f ∧ (edge e = (u, x) ∨ edge e = (x, u)) ∧
      (edge f = (u, y) ∨ edge f = (y, u)) then
    some ⟨e, f, u, x, y, h.1, h.2.1, h.2.2⟩
  else none

private def select (reverse : Bool) (u : Vertex) (e f : Link) : Option ThetaCut :=
  if e < f then
    if reverse then build u f e else build u e f
  else none

/-- Hubs in vertex order, followed by pairs of incident edges in numerical
order. The optional reversal exchanges the two labels after selection. -/
def archivedCuts (reverse : Bool) : List ThetaCut :=
  (List.finRange 17).flatMap fun u =>
    (incident u).flatMap fun e =>
      (incident u).filterMap (select reverse u e)

theorem archivedCuts_length (reverse : Bool) : (archivedCuts reverse).length = 21 := by
  cases reverse <;> decide

theorem archivedCuts_nodup (reverse : Bool) : (archivedCuts reverse).Nodup := by
  apply List.Nodup.of_map (fun c : ThetaCut => (c.u, c.e1, c.e2))
  cases reverse <;> decide

private theorem other_eq {u v : Vertex} {e : Link} (ends : Ends theta2610SimpleGraph e u v)
    (ne : u ≠ v) : other u e = v := by
  rcases ends with h | h <;> simp [other, h, ne.symm]

private theorem build_eq_some {c : ThetaCut} {u : Vertex} {e f : Link} :
    build u e f = some c ↔ c.u = u ∧ c.e1 = e ∧ c.e2 = f := by
  constructor
  · unfold build
    dsimp only
    split
    · intro eq
      obtain rfl := Option.some.inj eq
      exact ⟨rfl, rfl, rfl⟩
    · intro eq
      contradiction
  · rintro ⟨rfl, rfl, rfl⟩
    unfold build
    dsimp only
    have left := other_eq c.ends1 c.vertices_distinct.1
    have right := other_eq c.ends2 c.vertices_distinct.2.1
    split
    · apply congrArg some
      cases c
      exact (Cut.mk.injEq ..).mpr ⟨rfl, rfl, rfl, left, right⟩
    · rename_i bad
      rw [left, right] at bad
      exact (bad ⟨c.distinct, c.ends1, c.ends2⟩).elim

private theorem select_eq_some {reverse : Bool} {c : ThetaCut} {u : Vertex} {e f : Link} :
    select reverse u e f = some c ↔
      e < f ∧ c.u = u ∧ (if reverse then c.e1 = f ∧ c.e2 = e else c.e1 = e ∧ c.e2 = f) := by
  cases reverse <;> by_cases lt : e < f <;> simp [select, lt, build_eq_some]

/-- The 21 cuts cover precisely the chosen order of the incident pair.
Reversing the order lists all remaining oriented cuts. -/
theorem mem_archivedCuts {reverse : Bool} {c : ThetaCut} :
    c ∈ archivedCuts reverse ↔ (if reverse then c.e2 < c.e1 else c.e1 < c.e2) := by
  have first := (mem_incident_iff c.u c.e1).mpr ((c.ends1.incident _).mpr (.inl rfl))
  have second := (mem_incident_iff c.u c.e2).mpr ((c.ends2.incident _).mpr (.inl rfl))
  rw [archivedCuts, List.mem_flatMap]
  constructor
  · rintro ⟨u, _, rest⟩
    obtain ⟨e, _, tail⟩ := List.mem_flatMap.mp rest
    obtain ⟨f, _, eq⟩ := List.mem_filterMap.mp tail
    obtain ⟨lt, _, order⟩ := select_eq_some.mp eq
    cases reverse <;> simp only [Bool.false_eq_true, ↓reduceIte] at order ⊢
    · exact order.1.trans_lt (lt.trans_eq order.2.symm)
    · exact order.2.trans_lt (lt.trans_eq order.1.symm)
  · intro order
    cases reverse
    · exact ⟨c.u, List.mem_finRange _, List.mem_flatMap.mpr ⟨c.e1, first,
        List.mem_filterMap.mpr ⟨c.e2, second, select_eq_some.mpr ⟨order, rfl, rfl, rfl⟩⟩⟩⟩
    · exact ⟨c.u, List.mem_finRange _, List.mem_flatMap.mpr ⟨c.e2, second,
        List.mem_filterMap.mpr ⟨c.e1, first, select_eq_some.mpr ⟨order, rfl, rfl, rfl⟩⟩⟩⟩

end Db666.D2Geometry.PairFamily

import D2FirstLeg

/-!
# D2-05. The second-arm query from a terminal leg

The queried edge has an exterior endpoint and misses the second corner.
If it meets the first corner the second-arm query is unconditional.
Otherwise its order literal guards the consuming equation.
-/

namespace Db666.D2Geometry

open D2Incidence KSignedSum

structure SecondLeg where
  q : ChordInput
  z : Fin 17
  inc : Incident theta2610SimpleGraph q.f z
  outside : z ≠ q.c.u ∧ z ≠ q.c.v1 ∧ z ≠ q.c.v2
  free : ¬ Incident theta2610SimpleGraph q.f q.c.v2

namespace SecondLeg

def ofVertex (q : ChordInput) (z : Fin 17) : Option SecondLeg :=
  let z : Fin theta2610SimpleGraph.numVerts := z
  if h : (z = (theta2610SimpleGraph.endpoints q.f).1 ∨
      z = (theta2610SimpleGraph.endpoints q.f).2) ∧
      (z ≠ q.c.u ∧ z ≠ q.c.v1 ∧ z ≠ q.c.v2) ∧
      ¬ (q.c.v2 = (theta2610SimpleGraph.endpoints q.f).1 ∨
        q.c.v2 = (theta2610SimpleGraph.endpoints q.f).2) then
    some ⟨q, z, h.1, h.2.1, h.2.2⟩
  else none

theorem ofVertex_eq_some {q : ChordInput} {z : Fin 17} {p : SecondLeg} :
    ofVertex q z = some p ↔ p.q = q ∧ p.z = z := by
  constructor
  · unfold ofVertex
    dsimp only
    split
    · intro eq
      obtain rfl := Option.some.inj eq
      exact ⟨rfl, rfl⟩
    · intro eq
      contradiction
  · rintro ⟨rfl, rfl⟩
    unfold ofVertex
    dsimp only
    split
    · rfl
    · rename_i bad
      exact (bad ⟨p.inc, p.outside, p.free⟩).elim

theorem domain (q : ChordInput) (z : Fin 17) :
    (ofVertex q z).isSome = true ↔ Incident theta2610SimpleGraph q.f z ∧
      (z ≠ q.c.u ∧ z ≠ q.c.v1 ∧ z ≠ q.c.v2) ∧ ¬ Incident theta2610SimpleGraph q.f q.c.v2 := by
  rw [Option.isSome_iff_exists]
  constructor
  · rintro ⟨p, eq⟩
    obtain ⟨rfl, rfl⟩ := ofVertex_eq_some.mp eq
    exact ⟨p.inc, p.outside, p.free⟩
  · rintro ⟨i, o, f⟩
    exact ⟨⟨q, z, i, o, f⟩, ofVertex_eq_some.mpr ⟨rfl, rfl⟩⟩

variable (p : SecondLeg)

def head : Bool := p.z == (theta2610SimpleGraph.endpoints p.q.f).2

def bank : Lit := if p.head then p.q.s₂.neg else p.q.s₂

def guard : Clause :=
  if p.q.c.v1 = (theta2610SimpleGraph.endpoints p.q.f).1 ∨
      p.q.c.v1 = (theta2610SimpleGraph.endpoints p.q.f).2 then []
  else if p.head then [p.q.ord.neg] else [p.q.ord]

theorem bank_eval (fn : Assign) :
    p.bank.eval fn = D2Intervals.queryBank p.head (p.q.s₂.eval fn) := by
  cases h : p.head <;> simp [bank, h, D2Intervals.queryBank, lit_eval_neg]

private theorem classify {n : ℕ} (tail tip v w z : Fin n)
    (inc : z = tail ∨ z = tip) (outside : z ≠ w) (free : ¬ (v = tail ∨ v = tip)) :
    ((w = tail ∨ w = tip) ∧
      ((modeOf tail tip w v = .v1Head ∧ (z == tip) = false) ∨
       (modeOf tail tip w v = .v1Tail ∧ (z == tip) = true))) ∨
    (¬ (w = tail ∨ w = tip) ∧ modeOf tail tip w v = .mid) := by
  unfold modeOf
  grind

theorem modes :
    (p.q.mode = .v1Head ∧ p.head = false ∧ p.guard = []) ∨
    (p.q.mode = .v1Tail ∧ p.head = true ∧ p.guard = []) ∨
    (p.q.mode = .mid ∧ p.guard = if p.head then [p.q.ord.neg] else [p.q.ord]) := by
  rcases classify (n := theta2610SimpleGraph.numVerts) _ _ _ _ _ p.inc p.outside.2.1 p.free with
    ⟨hit, ⟨m, z⟩ | ⟨m, z⟩⟩ | ⟨miss, m⟩
  · exact .inl ⟨m, z, by rw [guard, ite_eq_left hit]⟩
  · exact .inr (.inl ⟨m, z, by rw [guard, ite_eq_left hit]⟩)
  · exact .inr (.inr ⟨m, by rw [guard, ite_eq_right miss]⟩)

theorem cross : theta2610SimpleGraph.mustCross p.q.f p.q.c.e2 = true := by
  apply p.q.second_crossing
  rcases p.modes with ⟨m, _⟩ | ⟨m, _⟩ | ⟨m, _⟩
  · exact .inr (.inl m)
  · exact .inl m
  · exact .inr (.inr m)

/-- In the same-edge shortcut, activation is exactly the condition that the
leg uses the port opposite the second endpoint of the middle chord. -/
theorem active_iff {fn : Assign} :
    p.guard.eval fn = false ↔ (p.q.values fn).t2 = some (!(p.bank.eval fn)) := by
  rw [p.bank_eval, ChordInput.values]
  rcases p.modes with ⟨m, z, g⟩ | ⟨m, z, g⟩ | ⟨m, g⟩
  · simp [m, z, g, D2Chord.chords, D2Intervals.queryBank, Clause.eval]
  · simp [m, z, g, D2Chord.chords, D2Intervals.queryBank, Clause.eval]
  · rw [m, g]
    cases p.head <;> simp [D2Chord.chords, D2Intervals.queryBank, Clause.eval, lit_eval_neg] <;>
      cases p.q.ord.eval fn <;> cases p.q.s₂.eval fn <;> decide

theorem opposite {fn : Assign} (active : p.guard.eval fn = false) :
    (p.q.values fn).t2 = some (!(p.bank.eval fn)) := p.active_iff.mp active

theorem active_mid (m : p.q.mode = .mid) (fn : Assign) :
    p.guard.eval fn = false ↔ p.q.ord.eval fn = p.head := by
  rcases p.modes with ⟨bad, _⟩ | ⟨bad, _⟩ | ⟨_, g⟩
  · rw [m] at bad
    contradiction
  · rw [m] at bad
    contradiction
  · rw [g]
    cases p.head <;> simp [Clause.eval, lit_eval_neg]

/-- The two calls can coexist only on a middle chord. -/
theorem both_mid (a : FirstLeg) (edge : a.q = p.q) : p.q.mode = .mid := by
  have h := a.modes
  rw [edge] at h
  have k := p.modes
  grind

/-- Exactly one terminal equation is active when both calls are issued
from the same exterior vertex on the same edge. -/
theorem guard_complement (a : FirstLeg) (edge : a.q = p.q) (vertex : a.z = p.z)
    (fn : Assign) : p.guard.eval fn = !(a.guard.eval fn) := by
  have m := p.both_mid a edge
  have one := a.active_mid (edge.symm ▸ m) fn
  have same : a.head = p.head := by rw [FirstLeg.head, head, vertex, edge]
  rw [edge, same] at one
  have two := p.active_mid m fn
  grind

/-- For every exterior endpoint of a chord, the two executable selectors
give exactly one active equation, also in the unguarded cases. -/
theorem one_active (q : ChordInput) (z : Fin 17)
    (inc : Incident theta2610SimpleGraph q.f z)
    (out : z ≠ q.c.u ∧ z ≠ q.c.v1 ∧ z ≠ q.c.v2) (fn : Assign) :
    (ofVertex q z).any (fun b => !(b.guard.eval fn)) =
      !((FirstLeg.ofVertex q z).any (fun a => !(a.guard.eval fn))) := by
  have absent₁ (h : FirstLeg.ofVertex q z = none) :
      Incident theta2610SimpleGraph q.f q.c.v1 := by
    by_contra free
    exact Option.not_isSome_iff_eq_none.mpr h ((FirstLeg.domain q z).mpr ⟨inc, out, free⟩)
  have absent₂ (h : ofVertex q z = none) :
      Incident theta2610SimpleGraph q.f q.c.v2 := by
    by_contra free
    exact Option.not_isSome_iff_eq_none.mpr h ((domain q z).mpr ⟨inc, out, free⟩)
  cases ha : FirstLeg.ofVertex q z <;> cases hb : ofVertex q z
  · have i := absent₁ ha
    have j := absent₂ hb
    have ne := q.c.vertices_distinct.2.2
    grind [Incident]
  · have i := absent₁ ha
    obtain ⟨rfl, rfl⟩ := ofVertex_eq_some.mp hb
    unfold Incident at i
    rw [Option.any_some, guard, ite_eq_left i]
    rfl
  · have j := absent₂ hb
    obtain ⟨rfl, rfl⟩ := FirstLeg.ofVertex_eq_some.mp ha
    unfold Incident at j
    rw [Option.any_some, FirstLeg.guard, ite_eq_left j]
    rfl
  · rename_i a b
    obtain ⟨ea, va⟩ := FirstLeg.ofVertex_eq_some.mp ha
    obtain ⟨eb, vb⟩ := ofVertex_eq_some.mp hb
    rw [Option.any_some, Option.any_some,
      b.guard_complement a (ea.trans eb.symm) (va.trans vb.symm)]

theorem below : p.bank.var < 1939 ∧ ∀ l ∈ p.guard, l.var < 1939 := by
  have bound := p.q.used_below (le_refl 1939)
  have sign : p.bank.var = p.q.s₂.var := by unfold bank; split <;> rfl
  rw [sign]
  rcases p.modes with ⟨m, _, g⟩ | ⟨m, _, g⟩ | ⟨m, g⟩
  · rw [m] at bound
    exact ⟨bound, by simp [g]⟩
  · rw [m] at bound
    exact ⟨bound, by simp [g]⟩
  · obtain ⟨_, s, o⟩ := p.q.fresh (le_refl 1939) m
    exact ⟨s, by rw [g]; split <;> simp [Lit.neg, o]⟩

/-- The existing literal returned by the same-edge shortcut is the
negation of the second endpoint, hence the bank of the active leg. -/
theorem shortcut {fn : Assign} {n : ℕ} {t : Lit} (gates : (p.q.cnf n).eval fn = true)
    (second : (p.q.bits n).t2 = some t) (active : p.guard.eval fn = false) :
    t.neg.eval fn = p.bank.eval fn := by
  have row : (p.q.bits n).eval fn = p.q.values fn := (p.q.cnf_iff n fn).mp gates
  have port := p.opposite active
  rw [← row, ChordBits.eval, second, Option.map_some, Option.some.injEq] at port
  rw [lit_eval_neg, port, Bool.not_not]

private theorem emit_prefix (g : Clause) (bs : List Bit) :
    ∀ c ∈ emit g bs, List.IsPrefix g c := by
  induction bs generalizing g with
  | nil => simp [emit]
  | cons b bs ih =>
    cases b with
    | const b =>
      cases b
      · exact ih g
      · simp [emit]
    | lit l =>
      intro c hc
      exact (List.prefix_append g [l]).trans (ih _ _ hc)

private theorem rhs_prefix (g : Clause) (v : ℤ) (x y : Bit) :
    ∀ c ∈ rhs g v x y, List.IsPrefix g c := by
  unfold rhs
  split_ifs
  all_goals
    first
    | exact fun c hc => (List.mem_append.mp hc).elim
        (emit_prefix g _ c) (emit_prefix g _ c)
    | simp

/-- Every clause emitted for the equation carries the guard, even after
constant folding. This excludes the separate gate definitions. -/
theorem consumer_prefix (pair : D2Pair.Pair) (other : Bit) :
    ∀ c ∈ pair.emit p.guard other, List.IsPrefix p.guard c := by
  intro c hc
  obtain ⟨⟨extra, v⟩, _, row⟩ := List.mem_flatMap.mp hc
  exact (List.prefix_append p.guard extra).trans (rhs_prefix _ v pair.port other c row)

theorem inactive_clause {fn : Assign} (inactive : p.guard.eval fn = true) (body : Clause) :
    (p.guard ++ body).eval fn = true := by
  simp only [Clause.eval, List.any_append] at inactive ⊢
  simp [inactive]

theorem inactive_consumer {fn : Assign} (inactive : p.guard.eval fn = true)
    (pair : D2Pair.Pair) (other : Bit) : (pair.emit p.guard other).eval fn = true := by
  apply List.all_eq_true.mpr
  intro c hc
  obtain ⟨body, rfl⟩ := p.consumer_prefix pair other c hc
  exact p.inactive_clause inactive body

/-- Change the query bit whenever it agrees on active calls. The
crossing and the other side of the equation stay fixed. -/
theorem consumer_congr {fn : Assign} (crossing : Option D2Pair.Crossing) (x y other : Bit)
    (same : p.guard.eval fn = false → x.eval fn = y.eval fn) :
    ((D2Pair.Pair.mk x crossing).emit p.guard other).eval fn =
      ((D2Pair.Pair.mk y crossing).emit p.guard other).eval fn := by
  cases hg : p.guard.eval fn with
  | true => rw [p.inactive_consumer hg, p.inactive_consumer hg]
  | false =>
    apply Bool.eq_iff_iff.mpr
    simp only [D2Pair.Pair.emit, direct_iff, same hg]

end SecondLeg

end Db666.D2Geometry

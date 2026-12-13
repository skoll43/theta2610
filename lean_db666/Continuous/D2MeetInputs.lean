import D2ChordTables

/-!
# D2-03. Directed queries for membership in a chord

The second edge in the cache key is the chord being queried. The first
edge may meet the hub, so it only needs to be residual and independent
of the chord. The cut is fixed for the lifetime of the cache.
-/

namespace Db666.D2Geometry

open D2Incidence D2Orientation Theta2610Encoder

structure MeetInput where
  q : ChordInput
  g : Edge
  residual : q.c.Residual g
  independent : theta2610SimpleGraph.mustCross q.f g = true

namespace MeetInput

variable (p : MeetInput)

def a : Lit := orderLiteral p.q.f p.q.c.e1 p.g
def b : Lit := orderLiteral p.q.f p.g p.q.c.e1
def c : Lit := orderLiteral p.q.f p.q.c.e2 p.g
def d : Lit := orderLiteral p.q.f p.g p.q.c.e2

theorem first_below (used : p.q.mode = .v2Head ∨ p.q.mode = .v2Tail ∨ p.q.mode = .mid) :
    p.a.var < 1939 ∧ p.b.var < 1939 := by
  have hc := p.q.first_crossing used
  exact ⟨order_bound hc p.independent p.residual.1.symm,
    order_bound p.independent hc p.residual.1⟩

theorem second_below (used : p.q.mode = .v1Tail ∨ p.q.mode = .v1Head ∨ p.q.mode = .mid) :
    p.c.var < 1939 ∧ p.d.var < 1939 := by
  have hc := p.q.second_crossing used
  exact ⟨order_bound hc p.independent p.residual.2.symm,
    order_bound p.independent hc p.residual.2⟩

def key : Edge × Edge := (p.g, p.q.f)

theorem ext_key {p r : MeetInput} (cut : p.q.c = r.q.c) (eq : p.key = r.key) : p = r := by
  rcases p with ⟨⟨k, f, _, _⟩, g, _, _⟩
  rcases r with ⟨⟨k', f', _, _⟩, g', _, _⟩
  change k = k' at cut
  change (g, f) = (g', f') at eq
  cases cut
  cases eq
  rfl

theorem edge_ne : p.q.f ≠ p.g := by
  intro eq
  have hc := p.independent
  rw [eq] at hc
  exact Bool.false_ne_true ((theta2610SimpleGraph.mustCross_irrefl p.g).symm.trans hc)

theorem key_ne_swap : p.key ≠ p.key.swap :=
  fun eq => p.edge_ne (congrArg Prod.snd eq)

theorem reverse_distinct {r : MeetInput} (rev : r.key = p.key.swap) : p.key ≠ r.key :=
  fun eq => p.key_ne_swap (eq.trans rev)

/-- The query about the first chord made by the chord-pair block. -/
def ofChord (q r : ChordInput) (same : q.c = r.c)
    (ind : theta2610SimpleGraph.mustCross q.f r.f = true) : MeetInput :=
  ⟨q, r.f, same.symm ▸ r.residual, ind⟩

theorem ofChord_reverse (q r : ChordInput) (same : q.c = r.c)
    (ind : theta2610SimpleGraph.mustCross q.f r.f = true) :
    (ofChord q r same ind).key ≠
      (ofChord r q same.symm ((theta2610SimpleGraph.mustCross_symm r.f q.f).trans ind)).key :=
  (ofChord q r same ind).key_ne_swap

theorem residual_of_leg {cut : Cut theta2610SimpleGraph} {g : Edge} {z : Fin 17}
    (inc : Incident theta2610SimpleGraph g z)
    (outside : z ≠ cut.u ∧ z ≠ cut.v1 ∧ z ≠ cut.v2) : cut.Residual g := by
  constructor
  · rintro rfl
    exact (cut.ends1.incident z |>.mp inc).elim outside.1 outside.2.1
  · rintro rfl
    exact (cut.ends2.incident z |>.mp inc).elim outside.1 outside.2.2

/-- A leg at an exterior vertex is residual even if its other endpoint
is the hub. The query only requires a chord for the second key entry. -/
def ofLeg (q : ChordInput) (g : Edge) {z : Fin 17}
    (inc : Incident theta2610SimpleGraph g z)
    (outside : z ≠ q.c.u ∧ z ≠ q.c.v1 ∧ z ≠ q.c.v2)
    (ind : theta2610SimpleGraph.mustCross q.f g = true) : MeetInput :=
  ⟨q, g, residual_of_leg inc outside, ind⟩

/-- Compute cache entries directly from the ordered pair in the encoder. -/
def ofEdges (cut : Cut theta2610SimpleGraph) (g f : Edge) : Option MeetInput :=
  let g : Fin theta2610SimpleGraph.numEdges := g
  let f : Fin theta2610SimpleGraph.numEdges := f
  if h : (f ≠ cut.e1 ∧ f ≠ cut.e2) ∧
      ¬ (cut.u = (theta2610SimpleGraph.endpoints f).1 ∨
        cut.u = (theta2610SimpleGraph.endpoints f).2) ∧
      (g ≠ cut.e1 ∧ g ≠ cut.e2) ∧ theta2610SimpleGraph.mustCross f g = true then
    some ⟨⟨cut, f, h.1, h.2.1⟩, g, h.2.2.1, h.2.2.2⟩
  else none

theorem ofEdges_eq_some_iff {cut : Cut theta2610SimpleGraph} {g f : Edge} {p : MeetInput} :
    ofEdges cut g f = some p ↔ p.q.c = cut ∧ p.key = (g, f) := by
  dsimp only [ofEdges]
  constructor
  · split
    · intro eq
      obtain rfl := Option.some.inj eq
      exact ⟨rfl, rfl⟩
    · intro eq
      contradiction
  · rintro ⟨rfl, eq⟩
    change (p.g, p.q.f) = (g, f) at eq
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
    split
    · rfl
    · rename_i bad
      exact (bad ⟨p.q.residual, p.q.off, p.residual, p.independent⟩).elim

theorem ofEdges_isSome_iff (cut : Cut theta2610SimpleGraph) (g f : Edge) :
    (ofEdges cut g f).isSome = true ↔
    cut.Residual f ∧ ¬ Incident theta2610SimpleGraph f cut.u ∧
      cut.Residual g ∧ theta2610SimpleGraph.mustCross f g = true := by
  dsimp only [ofEdges]
  split
  · exact iff_of_true rfl ‹_›
  · exact iff_of_false Bool.false_ne_true ‹_›

end MeetInput
end Db666.D2Geometry

import D2EncounterFields

/-!
# D2-02. Inputs to the chord table

Enumerate residual edges not incident to the hub. Each sign literal
actually used by the table is a primary variable. The middle case also
uses an order literal to compare the two transverse crossings along
the stored residual edge.
-/

namespace Db666.D2Geometry

open D2Incidence D2Orientation Theta2610Encoder

structure ChordInput where
  c : Cut theta2610SimpleGraph
  f : Edge
  residual : c.Residual f
  off : ¬ Incident theta2610SimpleGraph f c.u

namespace ChordInput

variable (q : ChordInput)

def mode : D2Chord.Mode := q.c.mode q.f
def s₁ : Lit := sgnAlong q.f q.c.e1 (bandForward q.c q.c.e1)
def s₂ : Lit := sgnAlong q.f q.c.e2 (bandForward q.c q.c.e2)
def ord : Lit := orderLiteral q.f q.c.e1 q.c.e2

private def select (c : Cut theta2610SimpleGraph) (f : Fin theta2610SimpleGraph.numEdges) :
    Option ChordInput :=
  if h : (f ≠ c.e1 ∧ f ≠ c.e2) ∧
      ¬ (c.u = (theta2610SimpleGraph.endpoints f).1 ∨
        c.u = (theta2610SimpleGraph.endpoints f).2) then
    some ⟨c, f, h.1, h.2⟩
  else none

def forCut (c : Cut theta2610SimpleGraph) : List ChordInput :=
  (List.finRange theta2610SimpleGraph.numEdges).filterMap (select c)

theorem s₁_eq : q.s₁ = sgnAlong q.f q.c.e1 (sig1 q.c.e1 q.c.v1 q.c.u) := by
  simp [s₁, bandForward]

theorem s₂_eq : q.s₂ = sgnAlong q.f q.c.e2 (sig2 q.c.e2 q.c.u q.c.v2) := by
  simp [s₂, bandForward, q.c.distinct.symm]

private theorem select_eq {c : Cut theta2610SimpleGraph} {e : Fin theta2610SimpleGraph.numEdges}
    {q : ChordInput} : select c e = some q ↔ q.c = c ∧ q.f = e := by
  constructor
  · unfold select
    split
    · intro eq
      obtain rfl := Option.some.inj eq
      exact ⟨rfl, rfl⟩
    · intro eq
      contradiction
  · rintro ⟨rfl, rfl⟩
    unfold select
    split
    · rfl
    · rename_i bad
      exact (bad ⟨q.residual, q.off⟩).elim

theorem mem_forCut {q : ChordInput} {c : Cut theta2610SimpleGraph} :
    q ∈ forCut c ↔ q.c = c := by
  rw [forCut, List.mem_filterMap]
  constructor
  · rintro ⟨e, _, eq⟩
    exact (select_eq.mp eq).1
  · intro eq
    exact ⟨q.f, List.mem_finRange _, select_eq.mpr ⟨eq, rfl⟩⟩

/-- The list follows the stored edge numbering even when some edges
are omitted between consecutive inputs. -/
theorem forCut_sorted (c : Cut theta2610SimpleGraph) :
    (forCut c).Pairwise (fun q r => q.f < r.f) := by
  apply List.pairwise_filterMap.mpr
  refine (List.pairwise_lt_finRange theta2610SimpleGraph.numEdges).imp ?_
  intro e d lt q hq r hr
  rw [(select_eq.mp hq).2, (select_eq.mp hr).2]
  exact lt

theorem forCut_nodup (c : Cut theta2610SimpleGraph) : (forCut c).Nodup :=
  (forCut_sorted c).imp fun lt eq => lt.ne (congrArg ChordInput.f eq)

private theorem cross_of_free {G : SimpleGraphFin} {f e : Fin G.numEdges}
    {u v : Fin G.numVerts} (ne : f ≠ e) (ends : Ends G e u v)
    (hu : ¬ Incident G f u) (hv : ¬ Incident G f v) : G.mustCross f e = true := by
  have nonadj : G.edgesAdj f e ≠ true := by
    unfold SimpleGraphFin.edgesAdj
    rcases ends with left | right <;> grind [Incident]
  rw [G.distinct_edges_adj_xor_mustCross ne]
  simp [nonadj]

theorem first_crossing (used : q.mode = .v2Head ∨ q.mode = .v2Tail ∨ q.mode = .mid) :
    theta2610SimpleGraph.mustCross q.f q.c.e1 = true := by
  apply cross_of_free q.residual.1 q.c.ends1 q.off
  unfold mode Cut.mode modeOf at used
  grind [Incident]

theorem second_crossing (used : q.mode = .v1Tail ∨ q.mode = .v1Head ∨ q.mode = .mid) :
    theta2610SimpleGraph.mustCross q.f q.c.e2 = true := by
  apply cross_of_free q.residual.2 q.c.ends2 q.off
  have distinct := q.c.vertices_distinct.2.2
  unfold mode Cut.mode modeOf at used
  grind [Incident]

private theorem sign_below {e : Edge}
    (cross : theta2610SimpleGraph.mustCross q.f e = true) (dir : Bool) :
    (sgnAlong q.f e dir).var < 1939 := by
  have h := sign_bound ((theta2610SimpleGraph.mustCross_symm e q.f).trans cross)
  cases dir <;> exact h

theorem fresh {first : ℕ} (base : 1939 ≤ first) (mid : q.mode = .mid) :
    q.s₁.var < first ∧ q.s₂.var < first ∧ q.ord.var < first := by
  have h₁ := q.first_crossing (.inr (.inr mid))
  have h₂ := q.second_crossing (.inr (.inr mid))
  exact ⟨(q.sign_below h₁ _).trans_le base, (q.sign_below h₂ _).trans_le base,
    (order_bound h₁ h₂ q.c.distinct).trans_le base⟩

/-- Bounds for exactly the input literals used in each row of the table. -/
theorem used_below {first : ℕ} (base : 1939 ≤ first) :
    match q.mode with
    | .v1v2 _ => True
    | .v1Tail | .v1Head => q.s₂.var < first
    | .v2Head | .v2Tail => q.s₁.var < first
    | .mid => q.s₁.var < first ∧ q.s₂.var < first ∧ q.ord.var < first := by
  cases m : q.mode with
  | v1v2 _ => trivial
  | v1Tail => exact (q.sign_below (q.second_crossing (.inl m)) _).trans_le base
  | v1Head => exact (q.sign_below (q.second_crossing (.inr (.inl m))) _).trans_le base
  | v2Head => exact (q.sign_below (q.first_crossing (.inl m)) _).trans_le base
  | v2Tail => exact (q.sign_below (q.first_crossing (.inr (.inl m))) _).trans_le base
  | mid => exact q.fresh base m

end ChordInput
end Db666.D2Geometry

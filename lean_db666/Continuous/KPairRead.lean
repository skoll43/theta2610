import KMeetings
import KDirections

/-!
# K2. Matching each of the four ranked crossings to its actual inputs
-/

namespace Db666.KCompare

open Theta2610Encoder D2Orientation KSignedSum KIntersection

variable {pat : Pattern} {e g : Edge} {p q : Label} {fn : Assign}

theorem rankedLeg_adjacent (pat : Pattern) (e : Edge) (p : Label) :
    (rankedLeg pat e p).adjacent = !theta2610SimpleGraph.mustCross p.1 e := by
  by_cases hc : theta2610SimpleGraph.mustCross p.1 e = true
  · have h := eventRank_bounds pat hc
    cases ht : atTail p <;>
      simp [Leg.adjacent, rankedLeg, cutRank, hc, ht, h.1.ne', h.2.ne]
  · cases ht : atTail p <;> simp [Leg.adjacent, rankedLeg, cutRank, hc, ht]

theorem rankedLeg_agrees (pat : Pattern) (e : Edge) (p : Label) (i : Bool) :
    (rankedLeg pat e p).agrees i = toward p i := by
  cases i <;> simp [Leg.agrees, rankedLeg, toward]

private theorem reverse_order (f : Edge) (hne : g ≠ e) :
    (orderLiteral f g e).neg = orderLiteral f e g := by
  have ne : g.val ≠ e.val := fun h => hne (Fin.ext h)
  by_cases h : g.val < e.val
  · simp [orderLiteral, h, Nat.not_lt.mpr h.le]
  · have k : e.val < g.val := by omega
    simp [orderLiteral, h, k, Lit.neg]

theorem rankedLeg_meets (pat : Pattern) (e g : Edge) (p : Label) (hne : g ≠ e) :
    (rankedLeg pat e p).meets (orderLiteral p.1 g e) = meetsInput e g p := by
  rw [Leg.meets, rankedLeg_adjacent]
  cases h : theta2610SimpleGraph.mustCross p.1 e <;> cases ht : atTail p <;>
    simp [meetsInput, meetsLeg, h, ht, rankedLeg, reverse_order p.1 hne]

theorem rankedLeg_reading (keep : Agrees 1939 (primaryAssign pat) fn)
    (hc : theta2610SimpleGraph.mustCross p.1 g = true) (hne : g ≠ e)
    {first : Nat} (le : 1939 ≤ first) :
    (rankedLeg pat e p).Reading (eventRank pat hc) (orderLiteral p.1 g e) fn first := by
  refine ⟨eventRank_bounds pat hc, ?_, ?_⟩
  · change eventRank pat hc < cutRank pat e p ∨ cutRank pat e p < eventRank pat hc
    unfold cutRank
    split
    · rename_i hit
      have ne := rankAlong_ne pat true hc hit hne
      unfold eventRank
      omega
    · split
      · exact Or.inl (eventRank_bounds pat hc).2
      · exact Or.inr (eventRank_bounds pat hc).1
  · intro adj
    rw [rankedLeg_adjacent, Bool.not_eq_false'] at adj
    refine ⟨(order_bound hc adj hne).trans_le le, ?_⟩
    change (orderLiteral p.1 g e).eval fn = decide (eventRank pat hc < cutRank pat e p)
    simp only [cutRank, dite_eq_left adj, eventRank, Nat.add_lt_add_iff_right]
    exact ordAlong_rank keep true hc adj hne

theorem rankedLeg_contains (keep : Agrees 1939 (primaryAssign pat) fn)
    (hc : theta2610SimpleGraph.mustCross p.1 g = true) (hne : g ≠ e) :
    (rankedLeg pat e p).contains (eventRank pat hc) = (meetsLeg e g p).eval fn := by
  have hr := rankedLeg_reading keep hc hne le_rfl
  rw [← Leg.meets_correct hr (show Agrees 1939 fn fn from fun _ _ => rfl),
    rankedLeg_meets pat e g p hne, hit_meetsInput]

theorem rankedMeeting_reading (keep : Agrees 1939 (primaryAssign pat) fn)
    (hp : p.1 ≠ e) (hq : q.1 ≠ e) {first : Nat} (le : 1939 ≤ first)
    {m : Meeting} {id : Nat} (hm : rankedMeeting pat e p q id = some m) :
    m.Reading (rankedLeg pat e p) (rankedLeg pat e q) fn first := by
  unfold rankedMeeting at hm
  split at hm
  · rename_i hc
    have hd := (theta2610SimpleGraph.mustCross_symm q.1 p.1).trans hc
    cases hm
    exact ⟨rankedLeg_reading keep hc hq le, rankedLeg_reading keep hd hp le,
      (sign_bound hd).trans_le le, sgnAlong_eval keep true hd⟩
  · contradiction

theorem rankedMeeting_crossings (pat : Pattern) (e : Edge) (p q : Label) (s : Slot) (id : Nat)
    (hp : p.1 ≠ e) (hq : q.1 ≠ e) :
    ((rankedMeeting pat e p q id).toList.map fun m =>
      m.crossing (rankedLeg pat e p) (rankedLeg pat e q) s) = crossings e p q s id := by
  unfold rankedMeeting crossings
  split
  · simp only [Option.toList_some, List.map_cons, List.map_nil, Meeting.crossing,
      rankedLeg_agrees, rankedLeg_meets pat e q.1 p hq, rankedLeg_meets pat e p.1 q hp]
  · rfl

theorem rankedMeeting_events (keep : Agrees 1939 (primaryAssign pat) fn)
    (hp : p.1 ≠ e) (hq : q.1 ≠ e) (s : Slot) (id : Nat) :
    ((rankedMeeting pat e p q id).toList.flatMap fun m =>
      m.events (rankedLeg pat e p) (rankedLeg pat e q) s) =
    if theta2610SimpleGraph.mustCross p.1 q.1 = true ∧
        (meetsLeg e q.1 p).eval fn = true ∧ (meetsLeg e p.1 q).eval fn = true then
      [D2Pair.sign (toward p s.1) * D2Pair.sign (toward q s.2) * D2Pair.sign (pat.sgn p.1 q.1)]
    else [] := by
  by_cases hc : theta2610SimpleGraph.mustCross p.1 q.1 = true
  · have hd := (theta2610SimpleGraph.mustCross_symm q.1 p.1).trans hc
    rw [rankedMeeting, dite_eq_left hc]
    simp only [Option.toList_some, List.flatMap_cons,
      List.flatMap_nil, List.append_nil, Meeting.events, rankedLeg_agrees,
      rankedLeg_contains (p := p) keep hc hq, rankedLeg_contains (p := q) keep hd hp,
      Bool.and_eq_true, hc, true_and]
  · simp [rankedMeeting, hc]

end Db666.KCompare

namespace Db666.D2Geometry.KChord

open ContinuousCrossingOrder Theta2610Encoder KSignedSum KCompare
open scoped Classical

variable {S : S2JordanSchoenfliesModel} [TopologicalSpace S.Point]
variable {T : TopologicalS2Thrackle S theta2610SimpleGraph} {P : ParameterizedEdges T}
variable {D : PlanarDrawing P} {e : Edge} {r : ℝ} {fn : Assign}
variable (L M : KChord D e r) (C : CrossBlocks D) (ids : Bool × Bool → Nat)

theorem pair_readings_of_le (keep : Agrees 1939 C.bandPrimary fn) {first : Nat}
    (le : 1939 ≤ first) : (L.pair M C ids).Readings fn first := by
  intro s m hm
  exact rankedMeeting_reading (p := (L.pick s.1).label) (q := (M.pick s.2).label)
    (e := e) (id := ids s) keep (L.pick s.1).ne (M.pick s.2).ne le hm

theorem pair_readings (keep : Agrees 1939 C.bandPrimary fn) :
    (L.pair M C ids).Readings fn 1939 :=
  L.pair_readings_of_le M C ids keep le_rfl

theorem pair_crossings (s : Bool × Bool) :
    (L.pair M C ids).crossings s =
      crossings e (L.pick s.1).label (M.pick s.2).label s (ids s) :=
  rankedMeeting_crossings (P.toCrossingPattern C.frames.sign C.frames.antisymm)
    e _ _ s (ids s) (L.pick s.1).ne (M.pick s.2).ne

theorem pair_events (keep : Agrees 1939 C.bandPrimary fn) (s : Bool × Bool) :
    (L.pair M C ids).events s =
      if L.active M fn s then
        [D2Pair.sign (L.along s.1) * D2Pair.sign (M.along s.2) *
          D2Pair.sign (C.frames.sign (L.pick s.1).f (M.pick s.2).f)]
      else [] := by
  have h := rankedMeeting_events (pat := P.toCrossingPattern C.frames.sign C.frames.antisymm)
    (p := (L.pick s.1).label) (q := (M.pick s.2).label) (e := e) keep
    (L.pick s.1).ne (M.pick s.2).ne s (ids s)
  exact h.trans (by unfold active; congr 1)

end Db666.D2Geometry.KChord

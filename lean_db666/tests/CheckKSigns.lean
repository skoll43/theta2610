import KIdentity

/-!
K2 sign checks for the cut at edge 4 and two legs at each pole.
The finite tests supply values at the signed terms, including their
activation bits. They make no claim that a drawing realizes those values.
The last test uses the full geometric hypotheses.
-/

namespace Db666.CheckKSigns

open D2Geometry Theta2610Encoder KCompare KIntersection KSignedSum D2Pair

def sample : PairInput := ⟨4, (0,0), (2,0), (7,1), (17,1)⟩
def visits : List Slot := [(true,true), (false,true), (true,false), (false,false)]

/-- The stored signs in encoder order are +, −, +, −. -/
def inputs (active : List Slot) : Assign :=
  fun i => decide (i = 5 ∨ i = 32 ∨ i ∈ active.map (sample.andId 1939))

def events (active : List Slot) (s : Slot) : List ℤ :=
  ((sample.atSlot 1939 s).map Crossing.term).flatMap fun t =>
    if t.active (inputs active) then [t.value (inputs active)] else []

/-- One orientation reversal complements the literal. Two cancel. -/
theorem orientation :
    (slots.map fun s => (toward (sample.left s.1) s.1, toward (sample.right s.2) s.2)) =
      [(false,true), (false,false), (true,true), (true,false)] ∧
    ((sample.terms 1939).map fun t => (t.pos.var, t.pos.pol)) =
      [(5,false), (14,true), (32,true), (41,false)] := by decide

private theorem trace_total {active : List Slot} {a b : Bool}
    (trace : SideTrace a (visits.flatMap (events active)) b) :
    total (inputs active) (sample.terms 1939) = (a.toNat : ℤ) - b.toNat := by
  have perm : visits.Perm slots := by decide
  rw [← trace.telescope, (perm.flatMap_right (events active)).sum_eq]
  have strip (ts : List Term) : total (inputs active) ts =
      (ts.flatMap fun t =>
        if t.active (inputs active) then [t.value (inputs active)] else []).sum := by
    induction ts with
    | nil => rfl
    | cons t ts ih =>
      unfold total at ih ⊢
      rw [List.map_cons, List.sum_cons, ih, List.flatMap_cons]
      cases h : t.active (inputs active) <;> simp [Term.value, h]
  rw [strip, PairInput.terms, List.map_flatMap, List.flatMap_assoc]
  rfl

theorem zero_crossings (a : Bool) :
    SideTrace a (visits.flatMap (events [])) a ∧
    total (inputs []) (sample.terms 1939) = 0 := by
  have skipped : ∀ i ∈ visits, i ∉ ([] : List Slot) → events [] i = [] := by decide
  have trace : SideTrace a (visits.flatMap (events [])) a := by
    rw [KTravel.filter_events (fun i => i ∈ ([] : List Slot)) _ _ skipped]
    exact .same a
  exact ⟨trace, (trace_total trace).trans (sub_self _)⟩

theorem one_crossing :
    total (inputs (visits.take 1)) (sample.terms 1939) = -1 := by
  apply trace_total (a := false) (b := true)
  rw [show visits.flatMap (events (visits.take 1)) = [-1] by decide]
  exact .negative (.same true)

theorem two_crossings :
    total (inputs (visits.take 2)) (sample.terms 1939) = 0 := by
  apply trace_total (a := false) (b := false)
  rw [show visits.flatMap (events (visits.take 2)) = [-1,1] by decide]
  exact .negative (.positive (.same false))

theorem three_crossings :
    total (inputs (visits.drop 1)) (sample.terms 1939) = 1 := by
  apply trace_total (a := true) (b := false)
  rw [show visits.flatMap (events (visits.drop 1)) = [1,-1,1] by decide]
  exact .positive (.negative (.positive (.same false)))

/-- The two negatives are adjacent in encoder order only. -/
theorem four_crossings :
    slots.flatMap (events slots) = [-1,-1,1,1] ∧
    visits.flatMap (events slots) = [-1,1,-1,1] ∧
    total (inputs slots) (sample.terms 1939) = 0 := by
  have order : visits.flatMap (events slots) = [-1,1,-1,1] := by decide
  refine ⟨by decide, order, trace_total (a := false) (b := false) ?_⟩
  rw [order]
  exact .negative (.positive (.negative (.positive (.same false))))

theorem encoder_order_is_not_a_walk (a b : Bool) :
    ¬ SideTrace a (slots.flatMap (events slots)) b := by
  rw [four_crossings.1]
  intro h
  cases h with
  | negative tail => cases tail

open ContinuousCrossingOrder

/-- With the actual gates defined, every geometry covered by the identity
has total in the range of a difference of two indicators. -/
theorem geometric_bound {S : S2JordanSchoenfliesModel} [TopologicalSpace S.Point]
    {T : TopologicalS2Thrackle S theta2610SimpleGraph} {P : ParameterizedEdges T}
    {D : PlanarDrawing P} {e : Edge} {r : ℝ} {C : CrossBlocks D} {fn g : Assign}
    (L M : KChord D e r) (ex : ExactArcs T) (v : L.first.v ≠ M.first.v)
    (B : D.KAdapted e r) (poles : D.Poles) (keep : Agrees 1939 C.bandPrimary fn)
    (first : ℕ) (fixed : Agrees 1939 fn g) (gates : Defined g ((L.input M).gates first)) :
    |total g ((L.input M).terms first)| ≤ 1 := by
  rw [L.integer_terms M ex v B poles keep first fixed gates]
  cases L.indicator M C false <;> cases L.indicator M C true <;> decide

#print axioms orientation
#print axioms zero_crossings
#print axioms one_crossing
#print axioms two_crossings
#print axioms three_crossings
#print axioms four_crossings
#print axioms encoder_order_is_not_a_walk
#print axioms geometric_bound

end Db666.CheckKSigns

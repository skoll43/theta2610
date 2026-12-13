import D2MarkedTheta

/-!
# D2-02. Read chord endpoints from the two actual encounters

Endpoints of the stored edge use corner slots. A transverse encounter
uses the incoming bank or its opposite according to which side faces
the intervening gap.
-/

open scoped unitInterval

namespace Db666.D2Geometry

noncomputable def endBank (t : I) (out s : Bool) : Option Bool :=
  if t = 0 ∨ t = 1 then none else some (if out then !s else s)

open D2Incidence ContinuousCrossingOrder

variable {S : S2JordanSchoenfliesModel} [TopologicalSpace S.Point]
variable {a x b l y d : I}

namespace Coded

section General

variable {G : SimpleGraphFin} {T : TopologicalS2Thrackle S G}
variable {P : ParameterizedEdges T} {c : Cut G} {f : Fin G.numEdges}

/-- Convert the ranked gap fields back to the two continuous parameters.
The outgoing bank is used at the earlier encounter in stored order. -/
theorem fields (coded : Coded P c f a x b l y d) (s₁ s₂ : Bool) :
    D2Chord.chords (c.mode f) s₁ s₂ (decide (x < y)) =
      ⟨endBank x (decide (x < y)) s₁, endBank y (decide (y < x)) s₂,
        decide (x < y)⟩ := by
  obtain ⟨ρ, K, strict, zero, last, _, rx, _, _, ry, _, _, code⟩ := coded.rank []
  let events : Set I := {z | z ∈ [0, 1, a, x, b, l, y, d]}
  have mx : x ∈ events := by simp [events]
  have my : y ∈ events := by simp [events]
  have m₀ : (0 : I) ∈ events := by simp [events]
  have m₁ : (1 : I) ∈ events := by simp [events]
  have x₀ : K.j1.pos = 0 ↔ x = 0 := by rw [rx, ← zero, strict.injOn.eq_iff mx m₀]
  have x₁ : K.j1.pos = K.last ↔ x = 1 := by rw [rx, last, strict.injOn.eq_iff mx m₁]
  have y₀ : K.j2.pos = 0 ↔ y = 0 := by rw [ry, ← zero, strict.injOn.eq_iff my m₀]
  have y₁ : K.j2.pos = K.last ↔ y = 1 := by rw [ry, last, strict.injOn.eq_iff my m₁]
  have order : K.j1.pos < K.j2.pos ↔ x < y := by rw [rx, ry, strict.lt_iff_lt mx my]
  have rev : (!decide (x < y)) = decide (y < x) := by
    have other : K.j2.pos < K.j1.pos ↔ y < x := by rw [ry, rx, strict.lt_iff_lt my mx]
    rcases K.disjoint with h | h
    · have xy := order.mp (K.j1.right.trans_lt (h.trans_le K.j2.left))
      simp [xy, xy.not_gt]
    · have yx := other.mp (K.j2.right.trans_lt (h.trans_le K.j1.left))
      simp [yx, yx.not_gt]
  rw [code]
  simp only [D2Chord.Cut.gapFields, D2Chord.Encounter.port, K.forward_iff,
    order, rev, x₀, x₁, y₀, y₁, endBank]

private theorem cross_time {e : Fin G.numEdges} {t : I}
    (h : S.crossesTransverselyAt (T.edgeArc f) (T.edgeArc e) (P.edgePath f t)) :
    ∃ hc : G.mustCross f e = true, P.crossingParameter f e hc = t := by
  have ne : f ≠ e := by
    rintro rfl
    exact S.transverse_irrefl _ _ h
  have mc : G.mustCross f e = true := by
    cases eq : G.mustCross f e with
    | false => exact (T.adj_no_interior_intersection f e _ ne eq
        (S.transverse_in_interior _ _ _ h)).elim
    | true => rfl
  exact ⟨mc, P.crossing_parameter_unique f e mc _ _ (P.crossingParameter_spec f e mc) h⟩

/-- The two comparisons in the middle case involve genuine crossings,
and the selected crossing parameters are precisely the contacts. -/
theorem mid_contacts (coded : Coded P c f a x b l y d)
    (hu : ¬ Incident G f c.u) (mid : c.mode f = .mid) :
    (∃ h : G.mustCross f c.e1 = true, P.crossingParameter f c.e1 h = x) ∧
    (∃ h : G.mustCross f c.e2 = true, P.crossingParameter f c.e2 h = y) := by
  have free : ¬ Incident G f c.v1 ∧ ¬ Incident G f c.v2 := by
    unfold Cut.mode modeOf at mid
    split_ifs at mid
    grind [Incident]
  exact ⟨cross_time (coded.first.crossing.mpr ⟨hu, free.1⟩),
    cross_time (coded.second.crossing.mpr ⟨hu, free.2⟩)⟩

end General

open D2Orientation Theta2610Encoder KSignedSum

variable {T : TopologicalS2Thrackle S theta2610SimpleGraph}
variable {P : ParameterizedEdges T} {c : Cut theta2610SimpleGraph} {f : Edge}
variable {D : PlanarDrawing P} {C : CrossBlocks D} {fn : Assign}

theorem order_lit (coded : Coded P c f a x b l y d)
    (hu : ¬ Incident theta2610SimpleGraph f c.u) (mid : c.mode f = .mid)
    (keep : Agrees 1939 C.bandPrimary fn) :
    (orderLiteral f c.e1 c.e2).eval fn = decide (x < y) := by
  obtain ⟨⟨h₁, eq₁⟩, ⟨h₂, eq₂⟩⟩ := coded.mid_contacts hu mid
  rw [order_eval keep h₁ h₂ c.distinct]
  change decide (P.crossingTime f c.e1 < P.crossingTime f c.e2) = _
  rw [P.crossingTime_eq_parameter _ _ h₁, P.crossingTime_eq_parameter _ _ h₂, eq₁, eq₂]
  rfl

/-- Only the middle case reads the order literal. In the five corner
cases the table already determines the traversal direction. -/
theorem read_fields (coded : Coded P c f a x b l y d)
    (hu : ¬ Incident theta2610SimpleGraph f c.u) (keep : Agrees 1939 C.bandPrimary fn)
    (s₁ s₂ : Bool) :
    D2Chord.chords (c.mode f) s₁ s₂ ((orderLiteral f c.e1 c.e2).eval fn) =
      ⟨endBank x (decide (x < y)) s₁, endBank y (decide (y < x)) s₂,
        decide (x < y)⟩ := by
  rw [← coded.fields]
  by_cases mid : c.mode f = .mid
  · rw [coded.order_lit hu mid keep]
  · cases mode : c.mode f <;> first | rfl | exact (mid mode).elim

end Coded

end Db666.D2Geometry

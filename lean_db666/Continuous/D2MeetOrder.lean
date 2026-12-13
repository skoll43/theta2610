import D2MeetInputs

/-!
# D2-03. The queried crossing in the stored edge order

The two residual edges meet at a unique point outside the closed band.
Each comparison used by the membership table reads the order of that
point and the corresponding cut contact on the chord's stored edge.
-/

open Set
open scoped unitInterval

namespace Db666.D2Geometry.MeetInput

open D2Incidence ContinuousCrossingOrder D2Orientation Theta2610Encoder KSignedSum

variable {S : S2JordanSchoenfliesModel} [TopologicalSpace S.Point]
variable {T : TopologicalS2Thrackle S theta2610SimpleGraph} (p : MeetInput)

section Crossing

variable (P : ParameterizedEdges T)

noncomputable def time : I := P.crossingParameter p.q.f p.g p.independent

noncomputable def point : S.Point := P.edgePath p.q.f (p.time P)

theorem interior : p.time P ∈ Ioo (0 : I) 1 :=
  P.crossingParameter_interior p.q.f p.g p.independent

theorem cross :
    S.crossesTransverselyAt (T.edgeArc p.q.f) (T.edgeArc p.g) (p.point P) :=
  P.crossingParameter_spec p.q.f p.g p.independent

theorem external : p.q.c.External T (p.point P) :=
  .inr ⟨p.q.f, p.g, p.q.residual, p.residual, p.cross P⟩

/-- Even a common point specified only by closed edge incidence must be
the queried crossing. -/
theorem unique (z : S.Point) :
    OnEdge T p.q.f z ∧ OnEdge T p.g z ↔ z = p.point P := by
  obtain ⟨w, _, unique⟩ := independent_intersection T p.independent
  have both := S.transverse_in_interior _ _ _ (p.cross P)
  have eq := (unique (p.point P)).mp ⟨.inr (.inr both.1), .inr (.inr both.2)⟩
  rw [unique, eq]

theorem cross_iff (z : S.Point) :
    S.crossesTransverselyAt (T.edgeArc p.q.f) (T.edgeArc p.g) z ↔ z = p.point P := by
  constructor
  · intro h
    have both := S.transverse_in_interior _ _ _ h
    exact (p.unique P z).mp ⟨.inr (.inr both.1), .inr (.inr both.2)⟩
  · rintro rfl
    exact p.cross P

end Crossing

variable {P : ParameterizedEdges T} {D : PlanarDrawing P} {r : ℝ}
variable {C : CrossBlocks D} {fn : Assign}

theorem outside (B : D.DirectBand p.q.c r) : r < D.band p.q.c (p.point P) :=
  B.adapted.outside _ (p.external P)

theorem distinct (M : MiddleChord D r p.q) (B : D.DirectBand p.q.c r) :
    p.time P ≠ M.left.t ∧ p.time P ≠ M.right.t := by
  obtain ⟨_, _, _, _, two, _⟩ := M.faces.intervals B p.q.off
  obtain ⟨off₁, off₂⟩ := (two.outside_iff (p.time P)).mp (p.outside B)
  constructor
  · rcases off₁ with before | after
    · exact (before.trans_le two.first.before).ne
    · exact (two.first.after.trans_lt after).ne'
  · rcases off₂ with before | after
    · exact (before.trans_le two.second.before).ne
    · exact (two.second.after.trans_lt after).ne'

private theorem eval_pair {e : Edge} {x : I} {u v : Fin theta2610SimpleGraph.numVerts}
    (keep : Agrees 1939 C.bandPrimary fn) (hc : theta2610SimpleGraph.mustCross p.q.f e = true)
    (ne : p.g ≠ e) (contact : Contact T p.q.f e u v (P.edgePath p.q.f x)) :
    (orderLiteral p.q.f e p.g).eval fn = decide (x < p.time P) ∧
      (orderLiteral p.q.f p.g e).eval fn = decide (p.time P < x) := by
  have both := S.transverse_in_interior _ _ _ (P.crossingParameter_spec p.q.f e hc)
  have at_x : P.crossingParameter p.q.f e hc = x :=
    P.injective p.q.f ((contact.unique _).mp
      ⟨.inr (.inr both.1), .inr (.inr both.2)⟩)
  rw [order_eval keep hc p.independent ne.symm, order_eval keep p.independent hc ne]
  change decide (P.crossingTime p.q.f e < P.crossingTime p.q.f p.g) = _ ∧
    decide (P.crossingTime p.q.f p.g < P.crossingTime p.q.f e) = _
  rw [P.crossingTime_eq_parameter _ _ hc, P.crossingTime_eq_parameter _ _ p.independent, at_x]
  exact ⟨rfl, rfl⟩

theorem first_eval (M : MiddleChord D r p.q) (B : D.DirectBand p.q.c r)
    (keep : Agrees 1939 C.bandPrimary fn)
    (used : p.q.mode = .v2Head ∨ p.q.mode = .v2Tail ∨ p.q.mode = .mid) :
    p.a.eval fn = decide (M.left.t < p.time P) ∧
      p.b.eval fn = decide (p.time P < M.left.t) := by
  obtain ⟨_, _, _, _, _, code, _⟩ := M.faces.intervals B p.q.off
  exact p.eval_pair keep (p.q.first_crossing used) p.residual.1 code.first

theorem second_eval (M : MiddleChord D r p.q) (B : D.DirectBand p.q.c r)
    (keep : Agrees 1939 C.bandPrimary fn)
    (used : p.q.mode = .v1Tail ∨ p.q.mode = .v1Head ∨ p.q.mode = .mid) :
    p.c.eval fn = decide (M.right.t < p.time P) ∧
      p.d.eval fn = decide (p.time P < M.right.t) := by
  obtain ⟨_, _, _, _, _, code, _⟩ := M.faces.intervals B p.q.off
  exact p.eval_pair keep (p.q.second_crossing used) p.residual.2 code.second

end Db666.D2Geometry.MeetInput

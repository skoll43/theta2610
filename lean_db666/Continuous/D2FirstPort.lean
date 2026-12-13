import D2ChordEncoding

/-!
# D2-04. A marked point in the first three boundary arcs

Membership of the actual endpoint in the marked tour fixes its kind.
The rank then comes from the vertex rotation or the crossing order
along the first arm.
-/

namespace Db666.D2Geometry

open D2Plane D2Incidence ContinuousCrossingOrder D2Orientation Theta2610Encoder KSignedSum

variable {S : S2JordanSchoenfliesModel} [TopologicalSpace S.Point]
variable {T : TopologicalS2Thrackle S theta2610SimpleGraph} {P : ParameterizedEdges T}
variable {D : PlanarDrawing P} {c : Cut theta2610SimpleGraph} {r : ℝ}
variable {C : CrossBlocks D}

structure FirstPort (B : ChordBoundary C c r) (g : Edge) (kind : Option Bool)
    (Q : BandPortAt D c r) : Prop where
  edge : Q.f = g
  slot : ∀ j, P.edgePath Q.f Q.z ∈ B.chart.arc B.w j ↔ j = slot₁ kind

theorem MiddleChord.first_port {q : ChordInput} (M : MiddleChord D r q)
    (B : ChordBoundary C q.c r) {row : D2Chord.Fields} (read : M.Reads B row) :
    FirstPort B q.f row.t1 M.left :=
  ⟨M.faces.edge₁, read.first⟩

theorem slot₁_injective : Function.Injective slot₁ := by
  rintro (_ | ⟨_ | _⟩) (_ | ⟨_ | _⟩) <;> decide

namespace FirstPort

variable {B : ChordBoundary C c r} {g g' : Edge} {kind kind' : Option Bool}
variable {Q Q' : BandPortAt D c r}

theorem point_slot (h : FirstPort B g kind Q) (j : Fin 8) :
    D.ψ.symm (Q.point : Sphere) ∈ B.chart.arc B.w j ↔ j = slot₁ kind := by
  rw [BandPortAt.point, ← D.realize, Homeomorph.symm_apply_apply]
  exact h.slot j

theorem kind_unique (h : FirstPort B g kind Q) (h' : FirstPort B g' kind' Q) : kind = kind' :=
  slot₁_injective ((h'.slot _).mp ((h.slot _).mpr rfl))

theorem key_slot (h : FirstPort B g kind Q) {fn : Assign} (keep : Agrees 1939 C.bandPrimary fn) :
    (Q.key fn).slot = slot₁ kind :=
  (h.slot _).mp (((B.read fn keep).1.only Q _).mpr rfl)

/-- A first-arm mark is either a terminal exit at the outer vertex
or a bank determined by a transverse crossing of that arm. -/
theorem cases_at (h : FirstPort B g kind Q) (ex : ExactArcs T) :
    (kind = none ∧ Q.Term c.v1) ∨ ∃ b, ∃ X : Q.Cross c.e1 b, kind = some (X.side C.bandPrimary) := by
  have slot := h.key_slot (fn := C.bandPrimary) (fun _ _ => rfl)
  rcases Q.cases_at ex with X | X | X | ⟨e, b, X⟩
  · rw [(X.key_first ex C.bandPrimary).2.2] at slot
    exact .inl ⟨slot₁_injective slot.symm, X⟩
  · rw [(X.key_last ex C.bandPrimary).2.2] at slot
    have other : ∀ k, 3 ≠ slot₁ k := by rintro (_ | ⟨_ | _⟩) <;> decide
    exact (other kind slot).elim
  · rw [(X.key_hub ex C.bandPrimary).2] at slot
    have other : ∀ k, 1 ≠ slot₁ k ∧ 5 ≠ slot₁ k := by rintro (_ | ⟨_ | _⟩) <;> decide
    split at slot
    · exact ((other kind).1 slot).elim
    · exact ((other kind).2 slot).elim
  · rw [X.key_slot ex C.bandPrimary] at slot
    unfold armBank at slot
    rcases X.arm with rfl | rfl
    · rw [ite_eq_left rfl] at slot
      exact .inr ⟨b, X, slot₁_injective slot.symm⟩
    · rw [ite_eq_right c.distinct.symm] at slot
      have other : ∀ k, 2 ≠ slot₁ k ∧ 4 ≠ slot₁ k := by rintro (_ | ⟨_ | _⟩) <;> decide
      split at slot
      · exact ((other kind).1 slot).elim
      · exact ((other kind).2 slot).elim

theorem cross (h : FirstPort B g kind Q) (ex : ExactArcs T) (has : kind.isSome) :
    theta2610SimpleGraph.mustCross g c.e1 = true := by
  rcases h.cases_at ex with ⟨rfl, _⟩ | ⟨_, X, _⟩
  · contradiction
  · rw [← h.edge]
    exact X.hc

theorem corner (h : FirstPort B g kind Q) (ex : ExactArcs T) (hk : kind = none) :
    Incident theta2610SimpleGraph g c.v1 := by
  subst kind
  rcases h.cases_at ex with ⟨_, X⟩ | ⟨_, _, bad⟩
  · rw [← h.edge]
    exact X.inc
  · contradiction

theorem position (h : FirstPort B g kind Q) (ex : ExactArcs T) :
    B.p Q = D2Intervals.position .e1 ⟨kind, firstRank C c g⟩ := by
  have pos := (B.read C.bandPrimary (fun _ _ => rfl)).2 Q
  rw [← h.edge]
  rcases h.cases_at ex with ⟨rfl, X⟩ | ⟨_, X, rfl⟩
  · rw [pos.first X, firstRank_corner C X.inc]
  · rw [firstRank_cross C X.hc, pos.crossing X, BandCrossing.position, ite_eq_left rfl]
    rfl

theorem unique (h : FirstPort B g kind Q) (h' : FirstPort B g kind Q') (ex : ExactArcs T) :
    Q = Q' :=
  B.order.1 ((h.position ex).trans (h'.position ex).symm)

end FirstPort

end Db666.D2Geometry

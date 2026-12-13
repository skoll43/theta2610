import D2MarkedTheta
import D2EncounterFields

/-!
# D2-02. From encounters on the cut to boundary slots

An edge missing the hub meets each arm either at the far endpoint or
at an interior crossing. The time of that meeting and the direction of
departure determine which of the eight slots contains its mark.
-/

open scoped unitInterval

namespace Db666.D2Geometry

open D2Incidence ContinuousCrossingOrder D2Orientation Theta2610Encoder KSignedSum

variable {S : S2JordanSchoenfliesModel} [TopologicalSpace S.Point]
variable {T : TopologicalS2Thrackle S theta2610SimpleGraph} {P : ParameterizedEdges T}
variable {D : PlanarDrawing P} {c : Cut theta2610SimpleGraph} {r : ℝ}
variable {X : BandPortAt D c r} {f e : Edge} {v : Fin 17} {t : I} {out : Bool}

theorem contact_port (h : ExactArcs T) (hu : ¬ Incident theta2610SimpleGraph f c.u)
    (arm : e = c.e1 ∨ e = c.e2) (ct : Contact T f e c.u v (P.edgePath f t))
    (hf : X.f = f) (ht : X.t = t) (dir : if out then X.t < X.z else X.z < X.t) :
    ((t = 0 ∨ t = 1) ∧ X.Term v) ∨ (0 < t ∧ t < 1 ∧ X.Cross e out) := by
  subst f t
  by_cases hv : Incident theta2610SimpleGraph X.f v
  · have term : X.Term v := by
      apply (X.term_iff h v).mpr
      refine Eq.trans ?_ (ct.corner.mpr hv)
      apply D.ψ.injective
      rw [← D.spine_coe, D.realize, X.hit]
    exact .inl ⟨term.time.symm ▸ terminalTime_end _ _ _, term⟩
  have trans := ct.crossing.mpr ⟨hu, hv⟩
  have ne : X.f ≠ e := by
    rcases arm with rfl | rfl
    · exact X.fiber.residual.1
    · exact X.fiber.residual.2
  have hc : theta2610SimpleGraph.mustCross X.f e = true := by
    cases he : theta2610SimpleGraph.mustCross X.f e with
    | true => rfl
    | false => exact (T.adj_no_interior_intersection _ _ _ ne he
        (S.transverse_in_interior _ _ _ trans)).elim
  have time := P.crossing_parameter_unique _ _ hc _ _ trans (P.crossingParameter_spec _ _ hc)
  have mid : 0 < X.t ∧ X.t < 1 := by
    rw [time]
    exact P.crossingParameter_interior _ _ hc
  exact .inr ⟨mid.1, mid.2, arm, hc, time, dir⟩

def slot₁ : Option Bool → Fin 8
  | none => 7
  | some left => if left then 0 else 6

def slot₂ : Option Bool → Fin 8
  | none => 3
  | some left => if left then 2 else 4

theorem first_slot (h : ExactArcs T) (hu : ¬ Incident theta2610SimpleGraph f c.u)
    (ct : Contact T f c.e1 c.u c.v1 (P.edgePath f t))
    (hf : X.f = f) (ht : X.t = t) (dir : if out then X.t < X.z else X.z < X.t)
    (fn : Assign) :
    (X.key fn).slot = slot₁ (endBank t out ((sgnAlong f c.e1 (bandForward c c.e1)).eval fn)) := by
  rcases contact_port h hu (.inl rfl) ct hf ht dir with ⟨endpt, term⟩ | ⟨lo, hi, cross⟩
  · rw [endBank, ite_eq_left endpt]
    exact (term.key_first h fn).2.2
  · rw [endBank, ite_eq_right (not_or.mpr ⟨lo.ne', hi.ne⟩), cross.key_slot h fn, ← hf,
      armBank, ite_eq_left rfl]
    rfl

theorem second_slot (h : ExactArcs T) (hu : ¬ Incident theta2610SimpleGraph f c.u)
    (ct : Contact T f c.e2 c.u c.v2 (P.edgePath f t))
    (hf : X.f = f) (ht : X.t = t) (dir : if out then X.t < X.z else X.z < X.t)
    (fn : Assign) :
    (X.key fn).slot = slot₂ (endBank t out ((sgnAlong f c.e2 (bandForward c c.e2)).eval fn)) := by
  rcases contact_port h hu (.inr rfl) ct hf ht dir with ⟨endpt, term⟩ | ⟨lo, hi, cross⟩
  · rw [endBank, ite_eq_left endpt]
    exact (term.key_last h fn).2.2
  · rw [endBank, ite_eq_right (not_or.mpr ⟨lo.ne', hi.ne⟩), cross.key_slot h fn, ← hf,
      armBank, ite_eq_right c.distinct.symm]
    rfl

end Db666.D2Geometry

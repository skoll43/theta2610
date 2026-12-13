import D2BandCorners

/-!
# Terminal multiplicities for Θ(2,6,10)

Only the two poles have degree three. Removing the single reference
at a path end leaves at most two ports. Removing the two cut edges at
the hub leaves at most one port across both sectors together.
-/

namespace Db666.D2Geometry

open D2Incidence D2Corners D2ThetaRotation

private theorem degree_bound (m : Bool) (v : Fin 17) : (rotation m v).length ≤ 3 := by
  rw [rotation_length]
  split <;> decide

variable {S : S2JordanSchoenfliesModel} (T : TopologicalS2Thrackle S theta2610SimpleGraph)

theorem theta_degree (v : Fin theta2610SimpleGraph.numVerts) :
    ((thetaRotations T).star v).length ≤ 3 :=
  degree_bound (extractTheta2610PoleBits T).1 v

theorem theta_corner_length {v ref} (inc : Incident theta2610SimpleGraph ref v) :
    (cornerListCW ((thetaRotations T).star v) ref).length ≤ 2 := by
  rw [corner_length (((thetaRotations T).incident v ref).mpr inc)]
  have := theta_degree T v
  omega

variable (c : Cut theta2610SimpleGraph)

theorem theta_cv1_length :
    (cornerListCW ((thetaRotations T).star c.v1) c.e1).length ≤ 2 :=
  theta_corner_length T ((c.ends1.incident _).mpr (.inr rfl))

theorem theta_cv2_length :
    (cornerListCW ((thetaRotations T).star c.v2) c.e2).length ≤ 2 :=
  theta_corner_length T ((c.ends2.incident _).mpr (.inr rfl))

theorem theta_hub_length :
    (splitCornerU ((thetaRotations T).star c.u) c.e1 c.e2).1.length +
    (splitCornerU ((thetaRotations T).star c.u) c.e1 c.e2).2.length ≤ 1 := by
  have h₁ := ((thetaRotations T).incident c.u c.e1).mpr ((c.ends1.incident _).mpr (.inl rfl))
  have h₂ := ((thetaRotations T).incident c.u c.e2).mpr ((c.ends2.incident _).mpr (.inl rfl))
  rw [split_length ((thetaRotations T).nodup _) h₁ h₂ c.distinct]
  have := theta_degree T c.u
  omega

/-- This bound on distinct incidences is independent of the drawing. -/
theorem theta_incident_cases {v a b d e}
    (ha : Incident theta2610SimpleGraph a v) (hb : Incident theta2610SimpleGraph b v)
    (hd : Incident theta2610SimpleGraph d v) (he : Incident theta2610SimpleGraph e v)
    (ab : a ≠ b) (ad : a ≠ d) (bd : b ≠ d) : e = a ∨ e = b ∨ e = d := by
  by_contra bad
  have nd : [e, a, b, d].Nodup := by simp [bad, ab, ad, bd]
  have subset : [e, a, b, d] ⊆ rotation false v := by
    intro i hi
    apply (mem_rotation_iff false v i).mpr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl <;> assumption
  have size : 4 ≤ 3 := (nd.length_le_of_subset subset).trans (degree_bound false v)
  exact (by decide : ¬4 ≤ 3) size

theorem theta_hub_unique {e f} (he : c.Residual e) (hf : c.Residual f)
    (ei : Incident theta2610SimpleGraph e c.u) (fi : Incident theta2610SimpleGraph f c.u) :
    e = f := by
  have cases := theta_incident_cases ((c.ends1.incident _).mpr (.inl rfl))
    ((c.ends2.incident _).mpr (.inl rfl)) fi ei c.distinct hf.1.symm hf.2.symm
  exact (cases.resolve_left he.1).resolve_left he.2

theorem theta_cv1_cases {e f g} (he : c.Residual e) (hf : c.Residual f) (hg : c.Residual g)
    (ei : Incident theta2610SimpleGraph e c.v1) (fi : Incident theta2610SimpleGraph f c.v1)
    (gi : Incident theta2610SimpleGraph g c.v1) (ne : e ≠ f) : g = e ∨ g = f :=
  (theta_incident_cases ((c.ends1.incident _).mpr (.inr rfl)) ei fi gi
    he.1.symm hf.1.symm ne).resolve_left hg.1

theorem theta_cv2_cases {e f g} (he : c.Residual e) (hf : c.Residual f) (hg : c.Residual g)
    (ei : Incident theta2610SimpleGraph e c.v2) (fi : Incident theta2610SimpleGraph f c.v2)
    (gi : Incident theta2610SimpleGraph g c.v2) (ne : e ≠ f) : g = e ∨ g = f :=
  (theta_incident_cases ((c.ends2.incident _).mpr (.inr rfl)) ei fi gi
    he.2.symm hf.2.symm ne).resolve_left hg.2

end Db666.D2Geometry

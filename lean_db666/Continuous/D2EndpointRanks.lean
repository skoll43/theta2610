import D2MarkedTheta
import D2ContactPort

/-!
# Padded ranks of the two encounters

The rank on a bank is the rank along the directed spine. At an outer
vertex it is the index in the corresponding clockwise corner list.
The direction of departure chooses the bank while leaving its rank fixed.
-/

open scoped unitInterval

namespace Db666.D2Geometry

open D2Incidence ContinuousCrossingOrder D2Orientation Theta2610Encoder KSignedSum

variable {S : S2JordanSchoenfliesModel} [TopologicalSpace S.Point]
variable {T : TopologicalS2Thrackle S theta2610SimpleGraph} {P : ParameterizedEdges T}
variable {D : PlanarDrawing P} {c : Cut theta2610SimpleGraph} {r : ℝ}
variable {f : Edge}

noncomputable def firstRank (C : CrossBlocks D) (c : Cut theta2610SimpleGraph) (f : Edge) :
    Fin 18 :=
  if hc : theta2610SimpleGraph.mustCross f c.e1 = true then
    rankAlong (P.toCrossingPattern C.frames.sign C.frames.antisymm) c.e1
      (bandForward c c.e1) f ((theta2610SimpleGraph.mustCross_symm c.e1 f).trans hc)
  else BandPortAt.cv₁ T c f

noncomputable def secondRank (C : CrossBlocks D) (c : Cut theta2610SimpleGraph) (f : Edge) :
    Fin 18 :=
  if hc : theta2610SimpleGraph.mustCross f c.e2 = true then
    rankAlong (P.toCrossingPattern C.frames.sign C.frames.antisymm) c.e2
      (bandForward c c.e2) f ((theta2610SimpleGraph.mustCross_symm c.e2 f).trans hc)
  else BandPortAt.cv₂ T c f

theorem firstRank_cross (C : CrossBlocks D) (hc : theta2610SimpleGraph.mustCross f c.e1 = true) :
    firstRank C c f = rankAlong (P.toCrossingPattern C.frames.sign C.frames.antisymm) c.e1
      (bandForward c c.e1) f ((theta2610SimpleGraph.mustCross_symm c.e1 f).trans hc) :=
  dite_eq_left hc

theorem secondRank_cross (C : CrossBlocks D) (hc : theta2610SimpleGraph.mustCross f c.e2 = true) :
    secondRank C c f = rankAlong (P.toCrossingPattern C.frames.sign C.frames.antisymm) c.e2
      (bandForward c c.e2) f ((theta2610SimpleGraph.mustCross_symm c.e2 f).trans hc) :=
  dite_eq_left hc

omit [TopologicalSpace S.Point] in
private theorem incident_excludes_crossing (T : TopologicalS2Thrackle S theta2610SimpleGraph)
    {e f : Edge} {v : Fin 17} (hf : Incident theta2610SimpleGraph f v)
    (he : Incident theta2610SimpleGraph e v) : ¬ theta2610SimpleGraph.mustCross f e = true := by
  intro hc
  obtain ⟨p, trans, unique⟩ := independent_intersection T hc
  have point := (unique (T.vertexPos v)).mp
    ⟨(vertex_on_edge T f v).mpr hf, (vertex_on_edge T e v).mpr he⟩
  subst p
  exact T.edge_no_extra_vertex f v (S.transverse_in_interior _ _ _ trans).1

theorem firstRank_corner (C : CrossBlocks D) (h : Incident theta2610SimpleGraph f c.v1) :
    firstRank C c f = BandPortAt.cv₁ T c f :=
  dite_eq_right (incident_excludes_crossing T h ((c.ends1.incident _).mpr (.inr rfl)))

theorem secondRank_corner (C : CrossBlocks D) (h : Incident theta2610SimpleGraph f c.v2) :
    secondRank C c f = BandPortAt.cv₂ T c f :=
  dite_eq_right (incident_excludes_crossing T h ((c.ends2.incident _).mpr (.inr rfl)))

variable {X : BandPortAt D c r} {C : CrossBlocks D} {fn : Assign} {p : Fin 144}
variable {t : I} {out : Bool}

theorem first_position (h : ExactArcs T) (hu : ¬ Incident theta2610SimpleGraph f c.u)
    (ct : Contact T f c.e1 c.u c.v1 (P.edgePath f t))
    (hf : X.f = f) (ht : X.t = t) (dir : if out then X.t < X.z else X.z < X.t)
    (pos : BandPortAt.Position C fn X p) :
    p = D2Intervals.position .e1
      ⟨endBank t out ((sgnAlong f c.e1 (bandForward c c.e1)).eval fn), firstRank C c f⟩ := by
  rcases contact_port h hu (.inl rfl) ct hf ht dir with ⟨endpt, term⟩ | ⟨lo, hi, cross⟩
  · rw [endBank, ite_eq_left endpt, ← hf, firstRank_corner C term.inc, pos.first term]
  · rw [endBank, ite_eq_right (not_or.mpr ⟨lo.ne', hi.ne⟩), ← hf, firstRank_cross C cross.hc,
      pos.crossing cross, BandCrossing.position, ite_eq_left rfl]
    rfl

theorem second_position (h : ExactArcs T) (hu : ¬ Incident theta2610SimpleGraph f c.u)
    (ct : Contact T f c.e2 c.u c.v2 (P.edgePath f t))
    (hf : X.f = f) (ht : X.t = t) (dir : if out then X.t < X.z else X.z < X.t)
    (pos : BandPortAt.Position C fn X p) :
    p = D2Intervals.position .e2
      ⟨endBank t out ((sgnAlong f c.e2 (bandForward c c.e2)).eval fn), secondRank C c f⟩ := by
  rcases contact_port h hu (.inr rfl) ct hf ht dir with ⟨endpt, term⟩ | ⟨lo, hi, cross⟩
  · rw [endBank, ite_eq_left endpt, ← hf, secondRank_corner C term.inc, pos.last term]
  · rw [endBank, ite_eq_right (not_or.mpr ⟨lo.ne', hi.ne⟩), ← hf, secondRank_cross C cross.hc,
      pos.crossing cross, BandCrossing.position, ite_eq_right c.distinct.symm]
    rfl

end Db666.D2Geometry

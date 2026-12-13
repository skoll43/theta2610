import D2SecondPort
import D2ChordEncoding

/-!
# D2-05. Comparisons in the second block of the marked boundary

The second corner has its own clockwise ordering, obtained from the
rotation at the outer vertex. On the two banks the rank refers to a
crossing of the second arm in the direction from the hub to the vertex.
-/

namespace Db666.D2Geometry

open D2Incidence D2Corners D2ThetaRotation ContinuousCrossingOrder
open D2Orientation Theta2610Encoder KSignedSum

/-- Direct index in the encoder's clockwise list for the second corner.
The list has at most two entries for either rotation. -/
def secondIndex (mirror : Bool) (c : Cut theta2610SimpleGraph) (f : Edge) : Fin 18 :=
  ⟨(cornerListCW (rotation mirror c.v2) c.e2).idxOf f, by
    have mem := (mem_rotation_iff mirror c.v2 c.e2).mpr
      ((c.ends2.incident _).mpr (.inr rfl))
    apply List.idxOf_le_length.trans_lt
    rw [corner_length mem]
    erw [rotation_length]
    split <;> decide⟩

variable {S : S2JordanSchoenfliesModel}

theorem secondIndex_cv₂ (T : TopologicalS2Thrackle S theta2610SimpleGraph)
    (c : Cut theta2610SimpleGraph) (f : Edge) :
    secondIndex (extractTheta2610PoleBits T).1 c f = BandPortAt.cv₂ T c f := rfl

namespace SecondPort

variable [TopologicalSpace S.Point] {T : TopologicalS2Thrackle S theta2610SimpleGraph}
variable {P : ParameterizedEdges T} {D : PlanarDrawing P} {C : CrossBlocks D}
variable {c : Cut theta2610SimpleGraph} {r : ℝ} {B : ChordBoundary C c r}
variable {f g : Edge} {ka kb : Option Bool} {X Q : BandPortAt D c r}
variable {fn : Assign} {mirror : Bool}

/-- In a corner case the lookup always succeeds. The index is strictly
inside the clockwise list, for either choice of orientation. -/
theorem index_lt (x : SecondPort B f ka X) (ex : ExactArcs T) (hk : ka = none) (mirror : Bool) :
    (secondIndex mirror c f).val < (cornerListCW (rotation mirror c.v2) c.e2).length := by
  have second := (mem_rotation_iff mirror c.v2 c.e2).mpr
    ((c.ends2.incident _).mpr (.inr rfl))
  have mem := (mem_rotation_iff mirror c.v2 f).mpr (x.corner ex hk)
  have ne : f ≠ c.e2 := fun h => X.fiber.residual.2 (x.edge.trans h)
  exact List.idxOf_lt_length_iff.mpr
    ((mem_corner_iff (rotation_nodup _ _) second).mpr ⟨mem, ne⟩)

theorem index (x : SecondPort B f ka X) (ex : ExactArcs T)
    (mir : mirror = (extractTheta2610PoleBits T).1) (hk : ka = none) :
    secondIndex mirror c f = secondRank C c f := by
  rw [mir, secondIndex_cv₂, secondRank_corner C (x.corner ex hk)]

theorem corner_order (x : SecondPort B f ka X) (y : SecondPort B g kb Q)
    (ex : ExactArcs T) (mir : mirror = (extractTheta2610PoleBits T).1)
    (ha : ka = none) (hb : kb = none) :
    D2Intervals.ordered .e2 (secondIndex mirror c f).val (secondIndex mirror c g).val =
      D2Intervals.ordered .e2 (secondRank C c f).val (secondRank C c g).val := by
  rw [x.index ex mir ha, y.index ex mir hb]

/-- On stretch three the query must precede the second chord endpoint.
The encoder compares the index of g with the index of f. -/
theorem corner_compare (x : SecondPort B f ka X) (y : SecondPort B g kb Q)
    (ex : ExactArcs T) (mir : mirror = (extractTheta2610PoleBits T).1)
    (ha : ka = none) (hb : kb = none) :
    (secondIndex mirror c g).val < (secondIndex mirror c f).val ↔ B.p Q < B.p X := by
  rw [x.index ex mir ha, y.index ex mir hb, x.position ex, y.position ex, ha, hb]
  simp [D2Intervals.position]

private theorem reverse_cross (x : SecondPort B f ka X) (ex : ExactArcs T) (ha : ka.isSome) :
    theta2610SimpleGraph.mustCross c.e2 f = true :=
  (theta2610SimpleGraph.mustCross_symm c.e2 f).trans (x.cross ex ha)

/-- For a query on the same edge, distinct points force opposite bank
bits. For different edges the two crossing ranks cannot coincide. -/
theorem valid (x : SecondPort B f ka X) (y : SecondPort B g kb Q) (ex : ExactArcs T)
    (ne : Q.point ≠ X.point) :
    D2Intervals.ValidBanks (decide (g = f)) ⟨ka, secondRank C c f⟩ ⟨kb, secondRank C c g⟩ := by
  rcases ka with _ | a
  · exact True.intro
  rcases kb with _ | b
  · exact True.intro
  by_cases same : g = f
  · subst g
    rw [decide_eq_true rfl]
    refine ⟨rfl, ?_⟩
    rintro rfl
    exact ne (congrArg BandPortAt.point (y.unique x ex))
  · rw [decide_eq_false same, secondRank_cross C (x.cross ex rfl),
      secondRank_cross C (y.cross ex rfl)]
    exact rankAlong_ne _ _ (x.reverse_cross ex rfl) (y.reverse_cross ex rfl) (Ne.symm same)

/-- The second-arm order literal reads the query edge first. -/
theorem order (x : SecondPort B f ka X) (y : SecondPort B g kb Q) (ex : ExactArcs T)
    (keep : Agrees 1939 C.bandPrimary fn) (ha : ka.isSome) (hb : kb.isSome)
    (ne : decide (g = f) = false) :
    (ordAlong c.e2 (bandForward c c.e2) g f).eval fn =
      D2Intervals.ordered .e2 (secondRank C c f).val (secondRank C c g).val := by
  rw [secondRank_cross C (x.cross ex ha), secondRank_cross C (y.cross ex hb)]
  exact ordAlong_rank keep _ (y.reverse_cross ex hb) (x.reverse_cross ex ha)
    (of_decide_eq_false ne)

end SecondPort

end Db666.D2Geometry

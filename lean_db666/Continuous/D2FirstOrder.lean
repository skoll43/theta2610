import D2FirstPort
import D2ChordEncoding

/-!
# D2-04. Comparisons in the first block of the marked boundary

The first corner has its own clockwise ordering, obtained from the
rotation at the outer vertex. On the two banks the rank refers to a
crossing of the first arm in the direction from the vertex to the hub.
-/

namespace Db666.D2Geometry

open D2Incidence D2Corners D2ThetaRotation ContinuousCrossingOrder
open D2Orientation Theta2610Encoder KSignedSum

/-- Direct index in the encoder's clockwise list for the first corner.
The list has at most two entries for either rotation. -/
def firstIndex (mirror : Bool) (c : Cut theta2610SimpleGraph) (f : Edge) : Fin 18 :=
  ⟨(cornerListCW (rotation mirror c.v1) c.e1).idxOf f, by
    have mem := (mem_rotation_iff mirror c.v1 c.e1).mpr
      ((c.ends1.incident _).mpr (.inr rfl))
    apply List.idxOf_le_length.trans_lt
    rw [corner_length mem]
    erw [rotation_length]
    split <;> decide⟩

variable {S : S2JordanSchoenfliesModel}

theorem firstIndex_cv₁ (T : TopologicalS2Thrackle S theta2610SimpleGraph)
    (c : Cut theta2610SimpleGraph) (f : Edge) :
    firstIndex (extractTheta2610PoleBits T).1 c f = BandPortAt.cv₁ T c f := rfl

namespace FirstPort

variable [TopologicalSpace S.Point] {T : TopologicalS2Thrackle S theta2610SimpleGraph}
variable {P : ParameterizedEdges T} {D : PlanarDrawing P} {C : CrossBlocks D}
variable {c : Cut theta2610SimpleGraph} {r : ℝ} {B : ChordBoundary C c r}
variable {f g : Edge} {ka kb : Option Bool} {X Q : BandPortAt D c r}
variable {fn : Assign} {mirror : Bool}

/-- In a corner case the lookup always succeeds. The index is strictly
inside the clockwise list, for either choice of orientation. -/
theorem index_lt (x : FirstPort B f ka X) (ex : ExactArcs T) (hk : ka = none) (mirror : Bool) :
    (firstIndex mirror c f).val < (cornerListCW (rotation mirror c.v1) c.e1).length := by
  have first := (mem_rotation_iff mirror c.v1 c.e1).mpr
    ((c.ends1.incident _).mpr (.inr rfl))
  have mem := (mem_rotation_iff mirror c.v1 f).mpr (x.corner ex hk)
  have ne : f ≠ c.e1 := fun h => X.fiber.residual.1 (x.edge.trans h)
  exact List.idxOf_lt_length_iff.mpr
    ((mem_corner_iff (rotation_nodup _ _) first).mpr ⟨mem, ne⟩)

theorem index (x : FirstPort B f ka X) (ex : ExactArcs T)
    (mir : mirror = (extractTheta2610PoleBits T).1) (hk : ka = none) :
    firstIndex mirror c f = firstRank C c f := by
  rw [mir, firstIndex_cv₁, firstRank_corner C (x.corner ex hk)]

theorem corner_order (x : FirstPort B f ka X) (y : FirstPort B g kb Q)
    (ex : ExactArcs T) (mir : mirror = (extractTheta2610PoleBits T).1)
    (ha : ka = none) (hb : kb = none) :
    D2Intervals.ordered .e1 (firstIndex mirror c f).val (firstIndex mirror c g).val =
      D2Intervals.ordered .e1 (firstRank C c f).val (firstRank C c g).val := by
  rw [x.index ex mir ha, y.index ex mir hb]

/-- On stretch seven, the two list indices compare in exactly the
same order as the two marks of the chosen boundary. -/
theorem corner_compare (x : FirstPort B f ka X) (y : FirstPort B g kb Q)
    (ex : ExactArcs T) (mir : mirror = (extractTheta2610PoleBits T).1)
    (ha : ka = none) (hb : kb = none) :
    (firstIndex mirror c f).val < (firstIndex mirror c g).val ↔ B.p X < B.p Q := by
  rw [x.index ex mir ha, y.index ex mir hb, x.position ex, y.position ex, ha, hb]
  simp [D2Intervals.position]

private theorem reverse_cross (x : FirstPort B f ka X) (ex : ExactArcs T) (ha : ka.isSome) :
    theta2610SimpleGraph.mustCross c.e1 f = true :=
  (theta2610SimpleGraph.mustCross_symm c.e1 f).trans (x.cross ex ha)

/-- For a query on the same edge, distinct points force opposite bank
bits. For different edges the two crossing ranks cannot coincide. -/
theorem valid (x : FirstPort B f ka X) (y : FirstPort B g kb Q) (ex : ExactArcs T)
    (ne : Q.point ≠ X.point) :
    D2Intervals.ValidBanks (decide (g = f)) ⟨ka, firstRank C c f⟩ ⟨kb, firstRank C c g⟩ := by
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
  · rw [decide_eq_false same, firstRank_cross C (x.cross ex rfl),
      firstRank_cross C (y.cross ex rfl)]
    exact rankAlong_ne _ _ (x.reverse_cross ex rfl) (y.reverse_cross ex rfl) (Ne.symm same)

theorem order (x : FirstPort B f ka X) (y : FirstPort B g kb Q) (ex : ExactArcs T)
    (keep : Agrees 1939 C.bandPrimary fn) (ha : ka.isSome) (hb : kb.isSome)
    (ne : decide (g = f) = false) :
    (ordAlong c.e1 (bandForward c c.e1) f g).eval fn =
      D2Intervals.ordered .e1 (firstRank C c f).val (firstRank C c g).val := by
  rw [firstRank_cross C (x.cross ex ha), firstRank_cross C (y.cross ex hb)]
  exact ordAlong_rank keep _ (x.reverse_cross ex ha) (y.reverse_cross ex hb)
    (Ne.symm (of_decide_eq_false ne))

end FirstPort

end Db666.D2Geometry

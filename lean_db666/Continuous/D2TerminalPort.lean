import D2BandTripod
import D2SpineChords
import D2BandCorners
import D2ThetaCorners

/-!
# Terminal ports of a metric band for Θ(2,6,10)

Identify a terminal contact from its position on the spine and recover
the outgoing direction of its branch. Uniqueness of the exit on each
incidence turns the degree bounds into bounds on distinct port points.
-/

open Set Filter Topology
open scoped unitInterval

namespace Db666.D2Geometry.BandPortAt

open D2Incidence D2Plane D2Corners ContinuousCrossingOrder

variable {S : S2JordanSchoenfliesModel} [TopologicalSpace S.Point]
variable {T : TopologicalS2Thrackle S theta2610SimpleGraph} {P : ParameterizedEdges T}
variable {D : PlanarDrawing P} {c : Cut theta2610SimpleGraph} {r : ℝ}

structure Term (x : BandPortAt D c r) (v : Fin theta2610SimpleGraph.numVerts) : Prop where
  inc : Incident theta2610SimpleGraph x.f v
  time : x.t = terminalTime theta2610SimpleGraph v x.f
  exit : BandExitAt P (D.band c) r v x.f x.z

variable (x : BandPortAt D c r)

theorem term_iff (exactArcs : ExactArcs T) (v : Fin theta2610SimpleGraph.numVerts) :
    x.Term v ↔ cutPath P c x.i = T.vertexPos v := by
  have eq : cutPath P c x.i = P.edgePath x.f x.t := by
    apply D.ψ.injective
    rw [← D.spine_coe, D.realize, x.hit]
  rw [eq]
  constructor
  · intro X
    rw [X.time, terminal_pos P X.inc]
  · intro hit
    have inc := (vertex_on_edge T x.f v).mp ((range_iff P exactArcs _ _).mp ⟨x.t, hit⟩)
    have time := P.injective x.f (hit.trans (terminal_pos P inc).symm)
    obtain ⟨a, b, piece, mem⟩ := x.fiber.piece
    exact ⟨inc, time, a, b, time ▸ piece, mem, x.fiber.level⟩

theorem first_iff (exactArcs : ExactArcs T) : x.Term c.v1 ↔ x.i = 0 := by
  rw [x.term_iff exactArcs, ← (cutPath_injective P exactArcs c).eq_iff, Path.source]

theorem last_iff (exactArcs : ExactArcs T) : x.Term c.v2 ↔ x.i = 1 := by
  rw [x.term_iff exactArcs, ← (cutPath_injective P exactArcs c).eq_iff, Path.target]

theorem hub_iff (exactArcs : ExactArcs T) : x.Term c.u ↔ x.i = hubTime := by
  rw [x.term_iff exactArcs, ← cutPath_hub P c, (cutPath_injective P exactArcs c).eq_iff]

namespace Term

variable {x y z : BandPortAt D c r} {v : Fin theta2610SimpleGraph.numVerts}

theorem first (X : x.Term c.v1) (exactArcs : ExactArcs T) : x.i = 0 :=
  (x.first_iff exactArcs).mp X

theorem last (X : x.Term c.v2) (exactArcs : ExactArcs T) : x.i = 1 :=
  (x.last_iff exactArcs).mp X

theorem hub (X : x.Term c.u) (exactArcs : ExactArcs T) : x.i = hubTime :=
  (x.hub_iff exactArcs).mp X

theorem on_path (X : x.Term v) : c.OnPath T (T.vertexPos v) := by
  have contact := x.fiber.contact
  rwa [X.time, terminal_pos P X.inc] at contact

theorem depart (X : x.Term v) (stars : D.BandStars c (thetaRotations T) r) :
    StartsToward (D.path x.f) x.t x.z (stars.vector v x.f) := by
  obtain ⟨b, hb, scale⟩ := stars.scale v x.f X.on_path x.fiber.residual X.inc x.z X.exit
  rw [stars.vector_eq X.on_path x.fiber.residual X.inc X.exit, scale, X.time]
  filter_upwards [D.starts_terminal v x.f x.z] with t ht inside ne
  obtain ⟨a, ha, eq⟩ := ht inside ne
  exact ⟨a / b, div_pos ha hb, by rw [eq, ← mul_smul, div_mul_cancel₀ _ hb.ne']⟩

theorem point_eq (X : x.Term v) (Y : y.Term v)
    (stars : D.BandStars c (thetaRotations T) r) (same : x.f = y.f) :
    x.point = y.point := by
  have other : BandExitAt P (D.band c) r v x.f y.z := same.symm ▸ Y.exit
  have times := (stars.unique _ _ X.on_path x.fiber.residual X.inc).unique X.exit other
  rw [point, point, times, same]

theorem distinct (X : x.Term v) (Y : y.Term v) (stars : D.BandStars c (thetaRotations T) r)
    (ne : x.point ≠ y.point) : x.f ≠ y.f :=
  fun same => ne (X.point_eq Y stars same)

theorem hub_eq (X : x.Term c.u) (Y : y.Term c.u) (stars : D.BandStars c (thetaRotations T) r) :
    x.point = y.point :=
  X.point_eq Y stars (theta_hub_unique c x.fiber.residual y.fiber.residual X.inc Y.inc)

theorem first_cases (X : x.Term c.v1) (Y : y.Term c.v1) (Z : z.Term c.v1)
    (stars : D.BandStars c (thetaRotations T) r) (xy : x.point ≠ y.point) :
    z.point = x.point ∨ z.point = y.point :=
  (theta_cv1_cases c x.fiber.residual y.fiber.residual z.fiber.residual X.inc Y.inc Z.inc
    (X.distinct Y stars xy)).imp (Z.point_eq X stars) (Z.point_eq Y stars)

theorem last_cases (X : x.Term c.v2) (Y : y.Term c.v2) (Z : z.Term c.v2)
    (stars : D.BandStars c (thetaRotations T) r) (xy : x.point ≠ y.point) :
    z.point = x.point ∨ z.point = y.point :=
  (theta_cv2_cases c x.fiber.residual y.fiber.residual z.fiber.residual X.inc Y.inc Z.inc
    (X.distinct Y stars xy)).imp (Z.point_eq X stars) (Z.point_eq Y stars)

theorem no_three_first (X : x.Term c.v1) (Y : y.Term c.v1) (Z : z.Term c.v1)
    (stars : D.BandStars c (thetaRotations T) r)
    (xy : x.point ≠ y.point) (yz : y.point ≠ z.point) (zx : z.point ≠ x.point) : False :=
  (X.first_cases Y Z stars xy).elim zx yz.symm

theorem no_three_last (X : x.Term c.v2) (Y : y.Term c.v2) (Z : z.Term c.v2)
    (stars : D.BandStars c (thetaRotations T) r)
    (xy : x.point ≠ y.point) (yz : y.point ≠ z.point) (zx : z.point ≠ x.point) : False :=
  (X.last_cases Y Z stars xy).elim zx yz.symm

theorem hub_side (X : x.Term c.u) (_stars : D.BandStars c (thetaRotations T) r) :
    x.f ∈ (splitCornerU ((thetaRotations T).star c.u) c.e1 c.e2).1 ∨
    x.f ∈ (splitCornerU ((thetaRotations T).star c.u) c.e1 c.e2).2 := by
  have ha := ((thetaRotations T).incident c.u c.e1).mpr ((c.ends1.incident _).mpr (.inl rfl))
  have hb := ((thetaRotations T).incident c.u c.e2).mpr ((c.ends2.incident _).mpr (.inl rfl))
  exact (split_coverage ((thetaRotations T).nodup _) ha hb c.distinct).mpr
    ⟨((thetaRotations T).incident _ _).mpr X.inc, x.fiber.residual⟩

end Term
end Db666.D2Geometry.BandPortAt

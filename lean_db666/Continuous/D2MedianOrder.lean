import D2TripodBoundary
import D2PortCode

/-!
# Reading the boundary word at the middle contact

When the three spine times are strictly increasing, the side of the
middle port decides the entire comparison. With a tie, the two arms
either share a vertex or are the two halves of a crossing. The degree
bounds of Θ(2,6,10) exclude a triple tie.
-/

open Set Filter Topology
open scoped unitInterval

namespace Db666.D2Geometry

open D2Plane

open D2Incidence D2Corners ContinuousCrossingOrder D2Orientation Theta2610Encoder KSignedSum

variable {S : S2JordanSchoenfliesModel} [TopologicalSpace S.Point]
variable {T : TopologicalS2Thrackle S theta2610SimpleGraph} {P : ParameterizedEdges T}
variable {D : PlanarDrawing P} {c : Cut theta2610SimpleGraph} {r : ℝ}
variable {x y z : BandPortAt D c r} {C : CrossBlocks D} {fn : Assign}

namespace BandPortAt

private theorem self_start {d : Plane} (x : BandPortAt D c r)
    (ray : StartsToward (D.path x.f) x.t x.z d) :
    StartsToward (x.arm x.i) 0 1 d :=
  x.arm_toward (fun _ => ray) (fun ne => (ne rfl).elim)

private theorem from_spine {d : Plane} {m : I} (x : BandPortAt D c r) (ne : m ≠ x.i)
    (ray : StartsToward (D.spine c) m x.i d) :
    StartsToward (x.arm m) 0 1 d :=
  x.arm_toward (fun e => (ne e).elim) (fun _ => ray)

private theorem same_start {d : Plane} (x : BandPortAt D c r) {m : I} (eq : m = x.i)
    (ray : StartsToward (D.path x.f) x.t x.z d) :
    StartsToward (x.arm m) 0 1 d := eq.symm ▸ x.self_start ray

private theorem cycle_turn {a b d : Plane} :
    CycleCW a b d ↔ CycleCW d a b :=
  ⟨fun h => h.rotate.rotate, fun h => h.rotate⟩

private theorem cancel_left (a b : Plane) :
    CycleCW (-b) b a ↔ CycleCW (-a) b a := by
  rw [cycle_opposite_iff, CycleCW]
  have h : det (-b) b = 0 := by simp [det]; ring
  have k : det a (-b) = -det a b := by simp [det]; ring
  rw [h,k,det_swap b a]
  simp

private theorem cancel_right (a b : Plane) :
    CycleCW (-a) b (-b) ↔ CycleCW (-a) b a := by
  rw [cycle_opposite_iff, CycleCW]
  have h : det b (-b) = 0 := by simp [det]; ring
  have k : det (-a) b = -det a b := by simp [det]; ring
  have l : det (-b) (-a) = -det a b := by simp [det]; ring
  rw [h,k,l]
  simp

private theorem no_three (exactArcs : ExactArcs T)
    (stars : D.BandStars c (thetaRotations T) r) (C : CrossBlocks D) (fn : Assign)
    (a : x.i = y.i) (b : y.i = z.i) (xy : x.point ≠ y.point)
    (yz : y.point ≠ z.point) (zx : z.point ≠ x.point) : False := by
  rcases y.cases_at exactArcs with Y|Y|Y|⟨_,_,Y⟩
  · exact ((x.first_iff exactArcs).mpr (a.trans (Y.first exactArcs))).no_three_first Y
      ((z.first_iff exactArcs).mpr (b.symm.trans (Y.first exactArcs))) stars xy yz zx
  · exact ((x.last_iff exactArcs).mpr (a.trans (Y.last exactArcs))).no_three_last Y
      ((z.last_iff exactArcs).mpr (b.symm.trans (Y.last exactArcs))) stars xy yz zx
  · exact xy (((x.hub_iff exactArcs).mpr (a.trans (Y.hub exactArcs))).hub_eq Y stars)
  · obtain ⟨lo,hi,mid⟩ := Y.interior exactArcs
    obtain ⟨_,_,X⟩ := x.interior_case exactArcs (a ▸ lo.ne') (a ▸ hi.ne) (a ▸ mid)
    obtain ⟨_,_,Z⟩ := z.interior_case exactArcs (b.symm ▸ lo.ne') (b.symm ▸ hi.ne) (b.symm ▸ mid)
    have s := (X.same Y exactArcs a xy C fn).2.2.2.1
    have t := (Y.same Z exactArcs b yz C fn).2.2.2.1
    have u := (Z.same X exactArcs (a.trans b).symm zx C fn).2.2.2.1
    rw [s,t] at u
    simp at u

end BandPortAt

namespace BandChart

open BandPortAt
variable (A : BandChart D c r) (B : D.DirectBand c r) (exactArcs : ExactArcs T)
    (stars : D.BandStars c (thetaRotations T) r) (keep : Agrees 1939 C.bandPrimary fn)
include A B exactArcs stars keep

private theorem strict_order (a : x.i < y.i) (b : y.i < z.i)
    (xy : x.point ≠ y.point) (yz : y.point ≠ z.point) (zx : z.point ≠ x.point) :
    A.cw x.point y.point z.point ↔ (x.key fn).cw (y.key fn) (z.key fn) := by
  rw [PortKey.cw_strict (z := z.key fn) (show (x.key fn).time < (y.key fn).time from a) b]
  rcases y.cases_at exactArcs with Y|Y|Y|⟨_,_,Y⟩
  · exact (a.not_ge ((Y.first exactArcs).trans_le unitInterval.nonneg')).elim
  · exact (b.not_ge (unitInterval.le_one'.trans_eq (Y.last exactArcs).symm)).elim
  · have mid := Y.hub exactArcs
    have df := x.from_spine a.ne' (by rw [mid]; exact D.spine_left c (a.trans_eq mid))
      (d := D.chord c.u c.e1)
    have dh := z.from_spine b.ne (by rw [mid]; exact D.spine_right c (mid.symm.trans_lt b))
      (d := D.chord c.u c.e2)
    rw [A.median B exactArcs a.le b.le xy yz zx df (y.self_start (Y.depart stars)) dh,
        (Y.key_hub exactArcs fn).1]
    exact ⟨fun cw => stars.top_u.mem_iff.mpr ⟨y.fiber.residual,Y.inc,cw⟩,
      fun mem => (stars.top_u.mem_iff.mp mem).2.2⟩
  · rw [A.median B exactArcs a.le b.le xy yz zx
      (x.from_spine a.ne' (Y.backward exactArcs C a)) (y.self_start (Y.depart C))
      (z.from_spine b.ne (Y.forward exactArcs C b)), Y.key_side exactArcs fn]
    exact Y.cycle_iff C keep

private theorem first_order (a : x.i = y.i) (b : y.i < z.i)
    (xy : x.point ≠ y.point) (yz : y.point ≠ z.point) (zx : z.point ≠ x.point) :
    A.cw x.point y.point z.point ↔ (x.key fn).cw (y.key fn) (z.key fn) := by
  rw [PortKey.cw_first_tie (z := z.key fn) (show (x.key fn).time = (y.key fn).time from a) b]
  rcases y.cases_at exactArcs with Y|Y|Y|⟨_,_,Y⟩
  · have X := (x.first_iff exactArcs).mpr (a.trans (Y.first exactArcs))
    have dh := z.from_spine b.ne (d := D.chord c.v1 c.e1)
      (by rw [Y.first exactArcs]; exact D.spine_first c _)
    rw [A.median B exactArcs a.le b.le xy yz zx (x.same_start a.symm (X.depart stars))
      (y.self_start (Y.depart stars)) dh, cycle_turn]
    obtain ⟨hx,ix,_⟩ := X.key_first exactArcs fn
    obtain ⟨hy,iy,_⟩ := Y.key_first exactArcs fn
    simp only [hx,hy,ix,iy,Bool.false_eq_true,and_false,false_or,true_and]
    exact stars.cv1.lt_iff (stars.cv1.mem_iff.mpr ⟨x.fiber.residual,X.inc⟩)
      (stars.cv1.mem_iff.mpr ⟨y.fiber.residual,Y.inc⟩)
  · exact (b.not_ge (unitInterval.le_one'.trans_eq (Y.last exactArcs).symm)).elim
  · exact (xy (((x.hub_iff exactArcs).mpr (a.trans (Y.hub exactArcs))).hub_eq Y stars)).elim
  · obtain ⟨lo,hi,mid⟩ := Y.interior exactArcs
    obtain ⟨_,_,X⟩ := x.interior_case exactArcs (a ▸ lo.ne') (a ▸ hi.ne) (a ▸ mid)
    obtain ⟨_,_,_,opp,ray,_⟩ := X.same Y exactArcs a xy C fn
    rw [A.median B exactArcs a.le b.le xy yz zx (x.same_start a.symm (X.depart C))
      (y.self_start (Y.depart C)) (z.from_spine b.ne (Y.forward exactArcs C b)),
      ray,cancel_left,Y.cycle_iff C keep,X.key_side exactArcs fn,Y.key_side exactArcs fn,opp]
    cases Y.side fn <;> simp

private theorem second_order (a : x.i < y.i) (b : y.i = z.i)
    (xy : x.point ≠ y.point) (yz : y.point ≠ z.point) (zx : z.point ≠ x.point) :
    A.cw x.point y.point z.point ↔ (x.key fn).cw (y.key fn) (z.key fn) := by
  rw [PortKey.cw_second_tie (z := z.key fn) (show (x.key fn).time < (y.key fn).time from a) b]
  rcases y.cases_at exactArcs with Y|Y|Y|⟨_,_,Y⟩
  · exact (a.not_ge ((Y.first exactArcs).trans_le unitInterval.nonneg')).elim
  · have Z := (z.last_iff exactArcs).mpr (b.symm.trans (Y.last exactArcs))
    have df := x.from_spine a.ne' (d := D.chord c.v2 c.e2)
      (by rw [Y.last exactArcs]; exact D.spine_last c _)
    rw [A.median B exactArcs a.le b.le xy yz zx df (y.self_start (Y.depart stars))
      (z.same_start b (Z.depart stars))]
    obtain ⟨hy,iy,_⟩ := Y.key_last exactArcs fn
    obtain ⟨hz,iz,_⟩ := Z.key_last exactArcs fn
    simp only [hy,hz,iy,iz,Bool.true_eq_false,and_false,false_or,true_and]
    exact stars.cv2.lt_iff (stars.cv2.mem_iff.mpr ⟨y.fiber.residual,Y.inc⟩)
      (stars.cv2.mem_iff.mpr ⟨z.fiber.residual,Z.inc⟩)
  · exact (yz (Y.hub_eq ((z.hub_iff exactArcs).mpr (b.symm.trans (Y.hub exactArcs))) stars)).elim
  · obtain ⟨lo,hi,mid⟩ := Y.interior exactArcs
    obtain ⟨_,_,Z⟩ := z.interior_case exactArcs (b.symm ▸ lo.ne') (b.symm ▸ hi.ne) (b.symm ▸ mid)
    obtain ⟨_,_,_,opp,ray,_⟩ := Z.same Y exactArcs b.symm yz.symm C fn
    rw [A.median B exactArcs a.le b.le xy yz zx (x.from_spine a.ne' (Y.backward exactArcs C a))
      (y.self_start (Y.depart C)) (z.same_start b (Z.depart C)),
      ray,cancel_right,Y.cycle_iff C keep,Y.key_side exactArcs fn,Z.key_side exactArcs fn,opp]
    cases Y.side fn <;> simp

theorem sorted_order (a : x.i ≤ y.i) (b : y.i ≤ z.i)
    (xy : x.point ≠ y.point) (yz : y.point ≠ z.point) (zx : z.point ≠ x.point) :
    A.cw x.point y.point z.point ↔ (x.key fn).cw (y.key fn) (z.key fn) := by
  rcases a.eq_or_lt with a|a <;> rcases b.eq_or_lt with b|b
  · exact (no_three exactArcs stars C fn a b xy yz zx).elim
  · exact A.first_order B exactArcs stars keep a b xy yz zx
  · exact A.second_order B exactArcs stars keep a b xy yz zx
  · exact A.strict_order B exactArcs stars keep a b xy yz zx

end BandChart
end Db666.D2Geometry

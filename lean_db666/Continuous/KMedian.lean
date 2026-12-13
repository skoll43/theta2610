import KTies
import KAdapted
import KWalk
import KCap
import D2CyclicPorts

/-!
# K §2.4. From the order on the circle to the four-stretch code

Choose the middle of the three contact times as the root of an interior
tripod. If two times coincide, distinguish the opposite rays of a crossing
from the distinct outgoing rays of a corner.
-/

open Set Filter Topology
open scoped unitInterval

namespace Db666.D2Geometry

open D2Plane

open D2Incidence D2Corners ContinuousCrossingOrder D2Orientation Theta2610Encoder KSignedSum

variable {S : S2JordanSchoenfliesModel} [TopologicalSpace S.Point]
variable {T : TopologicalS2Thrackle S theta2610SimpleGraph} {P : ParameterizedEdges T}
variable {D : PlanarDrawing P} {e : Edge} {r : ℝ}
variable {x y z : KPortAt D e r}

namespace KChart

open KPortAt

variable (A : KChart D e r) (B : D.KAdapted e r) (ex : ExactArcs T)
    (poles : D.Poles) (C : CrossBlocks D)

include A B ex C

private theorem strict_order (a : x.i < y.i) (b : y.i < z.i)
    (xy : x.point ≠ y.point) (yz : y.point ≠ z.point) (zx : z.point ≠ x.point) :
    A.cw x.point y.point z.point ↔ (x.key C).cw (y.key C) (z.key C) := by
  have mid := And.intro (lt_of_le_of_lt unitInterval.nonneg' a) (b.trans_le unitInterval.le_one')
  rw [PortKey.cw_strict (z := z.key C) (show (x.key C).time < (y.key C).time from a) b,
    A.median B.pieces B.sep ex a.le b.le xy yz zx (x.from_spine a.ne' (y.backward C mid a))
      (y.self_start (y.depart C mid)) (z.from_spine b.ne (y.forward C mid b)),
    y.key_side C mid, y.cycle_iff C mid]

include poles

private theorem first_order (a : x.i = y.i) (b : y.i < z.i)
    (xy : x.point ≠ y.point) (yz : y.point ≠ z.point) (zx : z.point ≠ x.point) :
    A.cw x.point y.point z.point ↔ (x.key C).cw (y.key C) (z.key C) := by
  rw [PortKey.cw_first_tie (z := z.key C) (show (x.key C).time = (y.key C).time from a) b]
  rcases (show 0 ≤ y.i from unitInterval.nonneg').eq_or_lt with h|lo
  · have hx := a.trans h.symm
    have dh := z.from_spine b.ne (d := D.chord (KCompare.tail e) e)
      (by rw [← h]; exact axis_tail D e (h.trans_lt b))
    rw [A.median B.pieces B.sep ex a.le b.le xy yz zx (x.same_start a.symm (x.tail_toward hx))
      (y.self_start (y.tail_toward h.symm)) dh, cycle_turn,x.tail_rank y C poles hx h.symm]
    simp [KPortAt.key,hx,h.symm]
  · have mid := And.intro lo (b.trans_le unitInterval.le_one')
    have mx : 0 < x.i ∧ x.i < 1 := a.symm ▸ mid
    obtain ⟨opp,ray⟩ := x.opposite y C mx a (fun eq => xy (congrArg point eq))
    rw [A.median B.pieces B.sep ex a.le b.le xy yz zx (x.same_start a.symm (x.depart C mx))
      (y.self_start (y.depart C mid)) (z.from_spine b.ne (y.forward C mid b)),
      ray,cancel_left,y.cycle_iff C mid,x.key_side C mx,y.key_side C mid,opp]
    cases y.sideBank C <;> simp

private theorem second_order (a : x.i < y.i) (b : y.i = z.i)
    (xy : x.point ≠ y.point) (yz : y.point ≠ z.point) (zx : z.point ≠ x.point) :
    A.cw x.point y.point z.point ↔ (x.key C).cw (y.key C) (z.key C) := by
  rw [PortKey.cw_second_tie (z := z.key C) (show (x.key C).time < (y.key C).time from a) b]
  rcases (show y.i ≤ 1 from unitInterval.le_one').eq_or_lt with h|hi
  · have hz := b.symm.trans h
    have df := x.from_spine a.ne' (d := D.chord (KCompare.head e) e)
      (by rw [h]; exact axis_head D e (a.trans_eq h))
    rw [A.median B.pieces B.sep ex a.le b.le xy yz zx df (y.self_start (y.head_toward h))
      (z.same_start b (z.head_toward hz)), y.head_rank z C poles h hz]
    simp [KPortAt.key,h,hz]
  · have mid := And.intro (lt_of_le_of_lt unitInterval.nonneg' a) hi
    have mz : 0 < z.i ∧ z.i < 1 := b ▸ mid
    obtain ⟨opp,ray⟩ := z.opposite y C mz b.symm (fun eq => yz (congrArg point eq.symm))
    rw [A.median B.pieces B.sep ex a.le b.le xy yz zx (x.from_spine a.ne' (y.backward C mid a))
      (y.self_start (y.depart C mid)) (z.same_start b (z.depart C mz)),
      ray,cancel_right,y.cycle_iff C mid,y.key_side C mid,z.key_side C mz,opp]
    cases y.sideBank C <;> simp

theorem sorted_order (a : x.i ≤ y.i) (b : y.i ≤ z.i)
    (xy : x.point ≠ y.point) (yz : y.point ≠ z.point) (zx : z.point ≠ x.point) :
    A.cw x.point y.point z.point ↔ (x.key C).cw (y.key C) (z.key C) := by
  rcases a.eq_or_lt with a|a <;> rcases b.eq_or_lt with b|b
  · exact (no_three C a b (mt (congrArg point) xy) (mt (congrArg point) yz)
      (mt (congrArg point) zx)).elim
  · exact A.first_order B ex poles C a b xy yz zx
  · exact A.second_order B ex poles C a b xy yz zx
  · exact A.strict_order B ex C a b xy yz zx

private theorem cyclic_imp {x y z : KPortAt D e r}
    (xy : x.point ≠ y.point) (yz : y.point ≠ z.point) (zx : z.point ≠ x.point)
    (h : (x.key C).cw (y.key C) (z.key C)) : A.cw x.point y.point z.point := by
  have rev : ¬ A.cw x.point z.point y.point → A.cw x.point y.point z.point :=
    (A.cw_trichotomy x.level y.level z.level xy yz zx).resolve_right
  rcases le_total x.i y.i with a|a
  · rcases le_total y.i z.i with b|b
    · exact (A.sorted_order B ex poles C a b xy yz zx).mpr h
    rcases le_total x.i z.i with d|d
    · exact rev fun bad => PortKey.cw_asymm h
        ((A.sorted_order B ex poles C d b zx.symm yz.symm xy.symm).mp bad)
    · exact A.cw_rotate
        ((A.sorted_order B ex poles C d a zx xy yz).mpr (PortKey.cw_rotate (PortKey.cw_rotate h)))
  · rcases le_total z.i y.i with b|b
    · exact rev fun bad => PortKey.cw_asymm (PortKey.cw_rotate h)
        ((A.sorted_order B ex poles C b a yz.symm xy.symm zx.symm).mp (A.cw_rotate bad)
          |> PortKey.cw_rotate)
    rcases le_total z.i x.i with d|d
    · exact A.cw_rotate (A.cw_rotate
        ((A.sorted_order B ex poles C b d yz zx xy).mpr (PortKey.cw_rotate h)))
    · exact rev fun bad => PortKey.cw_asymm (PortKey.cw_rotate h)
        ((A.sorted_order B ex poles C a d xy.symm zx.symm yz.symm).mp
          (A.cw_rotate (A.cw_rotate bad)))

theorem encoder_cw (x y z : KPortAt D e r) (xy : x ≠ y) (yz : y ≠ z) (zx : z ≠ x) :
    A.cw x.point y.point z.point ↔ (x.key C).cw (y.key C) (z.key C) := by
  have pts := KPortAt.point_injective B.sep ex
  have inj := KPortAt.key_injective (e := e) (r := r) C
  refine ⟨?_,A.cyclic_imp B ex poles C (pts.ne xy) (pts.ne yz) (pts.ne zx)⟩
  intro forward
  refine (PortKey.cw_total (inj.ne xy) (inj.ne yz) (inj.ne zx)).resolve_right fun back => ?_
  exact A.cw_asymm forward
    (A.cyclic_imp B ex poles C (pts.ne zx.symm) (pts.ne yz.symm) (pts.ne xy.symm) back)

theorem slots (x y z : KPortAt D e r) (xy : x ≠ y) (yz : y ≠ z) (zx : z ≠ x) :
    A.cw x.point y.point z.point ↔
      cwStrictBetween 72 (x.code C).slot.val (y.code C).slot.val (z.code C).slot.val = true :=
  (A.encoder_cw B ex poles C x y z xy yz zx).trans (x.key_cw_iff y z C)

end KChart
end Db666.D2Geometry

import D2MedianOrder
import D2PortArc
import D2PortLiterals

/-!
# D2-01. Cyclic order and marking of the metric band

Comparisons of arbitrary triples are reduced to the three possible
median contacts. No choice of coordinates on the frontier occurs in
the hypotheses beyond a plane chart isotopic to the identity.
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

theorem PortKey.cw_total {l m n : PortKey} (lm : l ≠ m) (mn : m ≠ n) (nl : n ≠ l) :
    l.cw m n ∨ l.cw n m := by
  have a := PortKey.lt_trichotomy l m
  have b := PortKey.lt_trichotomy m n
  have d := PortKey.lt_trichotomy n l
  unfold PortKey.cw
  grind

namespace BandChart

variable (A : BandChart D c r) (B : D.DirectBand c r) (exactArcs : ExactArcs T)
    (stars : D.BandStars c (thetaRotations T) r) (keep : Agrees 1939 C.bandPrimary fn)

include A B exactArcs stars keep

private theorem cyclic_imp {x y z : BandPortAt D c r}
    (xy : x.point ≠ y.point) (yz : y.point ≠ z.point) (zx : z.point ≠ x.point)
    (h : (x.key fn).cw (y.key fn) (z.key fn)) : A.cw x.point y.point z.point := by
  have rev : ¬ A.cw x.point z.point y.point → A.cw x.point y.point z.point :=
    (A.cw_trichotomy x.level y.level z.level xy yz zx).resolve_right
  rcases le_total x.i y.i with a|a
  · rcases le_total y.i z.i with b|b
    · exact (A.sorted_order B exactArcs stars keep a b xy yz zx).mpr h
    rcases le_total x.i z.i with d|d
    · exact rev fun bad => PortKey.cw_asymm h
        ((A.sorted_order B exactArcs stars keep d b zx.symm yz.symm xy.symm).mp bad)
    · exact A.cw_rotate
        ((A.sorted_order B exactArcs stars keep d a zx xy yz).mpr (PortKey.cw_rotate (PortKey.cw_rotate h)))
  · rcases le_total z.i y.i with b|b
    · exact rev fun bad => PortKey.cw_asymm (PortKey.cw_rotate h)
        ((A.sorted_order B exactArcs stars keep b a yz.symm xy.symm zx.symm).mp (A.cw_rotate bad)
          |> PortKey.cw_rotate)
    rcases le_total z.i x.i with d|d
    · exact A.cw_rotate (A.cw_rotate
        ((A.sorted_order B exactArcs stars keep b d yz zx xy).mpr (PortKey.cw_rotate h)))
    · exact rev fun bad => PortKey.cw_asymm (PortKey.cw_rotate h)
        ((A.sorted_order B exactArcs stars keep a d xy.symm zx.symm yz.symm).mp
          (A.cw_rotate (A.cw_rotate bad)))

theorem encoder_cw (x y z : BandPortAt D c r) (xy : x ≠ y) (yz : y ≠ z) (zx : z ≠ x) :
    A.cw x.point y.point z.point ↔ (x.key fn).cw (y.key fn) (z.key fn) := by
  have pts := BandPortAt.point_injective B exactArcs
  have inj := BandPortAt.key_injective B exactArcs stars C fn
  refine ⟨?_,A.cyclic_imp B exactArcs stars keep (pts.ne xy) (pts.ne yz) (pts.ne zx)⟩
  intro forward
  refine (PortKey.cw_total (inj.ne xy) (inj.ne yz) (inj.ne zx)).resolve_right fun back => ?_
  exact A.cw_asymm forward
    (A.cyclic_imp B exactArcs stars keep (pts.ne zx.symm) (pts.ne yz.symm) (pts.ne xy.symm) back)

theorem encoder_marked : MarkedBoundary A (BandPortAt.key fn) :=
  A.marked B exactArcs _ (fun x => x.key_valid fn) (BandPortAt.key_injective B exactArcs stars C fn)
    (A.encoder_cw B exactArcs stars keep)

end BandChart
end Db666.D2Geometry

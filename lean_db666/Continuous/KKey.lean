import KPort
import KCompare
import D2PortKey
import D2BandBanks

/-!
# The geometric contact time and the four stretches of K
-/

open Set Filter Topology
open scoped unitInterval

namespace Db666.D2Geometry

open D2Plane

open D2Incidence D2Corners ContinuousCrossingOrder D2Orientation Theta2610Encoder KSignedSum

variable {S : S2JordanSchoenfliesModel} [TopologicalSpace S.Point]
variable {T : TopologicalS2Thrackle S theta2610SimpleGraph} {P : ParameterizedEdges T}
variable {D : PlanarDrawing P} {e : Edge} {r : ℝ}
variable {C : CrossBlocks D} {fn : Assign}
variable {mirror : Bool}
variable {x y z : KPortAt D e r}

namespace KPortAt

variable (x : KPortAt D e r)

def label : KCompare.Label := (x.f,x.v)

theorem valid : KCompare.Valid e x.label := ⟨x.leg.inc,x.off⟩

theorem label_injective : Function.Injective (label (D := D) (e := e) (r := r)) := by
  intro a b h
  exact a.ext (congrArg Prod.fst h) (congrArg Prod.snd h)

noncomputable def code (C : CrossBlocks D) : KCompare.Port :=
  KCompare.port (extractTheta2610PoleBits T).1 e
    (P.toCrossingPattern C.frames.sign C.frames.antisymm) x.label

noncomputable def sideBank (C : CrossBlocks D) : Bool :=
  C.frames.sign x.f e == KCompare.atTail x.label

noncomputable def key (C : CrossBlocks D) : PortKey :=
  ⟨x.i, if x.i = 0 then false else if x.i = 1 then true else x.sideBank C,
    if x.i = 0 then (KCompare.corner (extractTheta2610PoleBits T).1 e (KCompare.tail e)).idxOf x.f
    else if x.i = 1 then (KCompare.corner (extractTheta2610PoleBits T).1 e (KCompare.head e)).idxOf x.f
    else 0⟩

theorem key_time (C : CrossBlocks D) : (x.key C).time = x.i := rfl

theorem key_side (C : CrossBlocks D) (mid : 0 < x.i ∧ x.i < 1) :
    (x.key C).upper = x.sideBank C := by simp [key,mid.1.ne',mid.2.ne]

theorem crosses : (0 < x.i ∧ x.i < 1) ↔ theta2610SimpleGraph.mustCross e x.f = true :=
  P.kTime_interior_iff x.ne.symm

end KPortAt
end Db666.D2Geometry

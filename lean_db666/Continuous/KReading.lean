import KMedian
import KRotation
import KCache
import KStarUse

/-!
# K1. The exterior tripod supplies the exact parity tested by the encoder

The order of the labels is the order in the stored vertex rotation.
The three comparisons in a clause read the slots on the same circle.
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

open KCompare D2ThetaRotation

namespace PlanarDrawing.KAdapted

variable (B : D.KAdapted e r)
include B

theorem realize_label {p : Label} (hp : Valid e p) :
    ∃! x : KPortAt D e r, x.label = p := by
  obtain ⟨x,⟨a,b⟩,_⟩ := B.port hp.1 hp.2
  have hx : x.label = p := Prod.ext a b
  exact ⟨x,hx,fun _ eq => KPortAt.label_injective (eq.trans hx.symm)⟩

private theorem leg_port {v : Fin 17} (off : KStar.offCut theta2610SimpleGraph e v = true)
    (i : Fin (legs (extractTheta2610PoleBits T).1 v).length) :
    ∃ x : KPortAt D e r, x.label = (legs (extractTheta2610PoleBits T).1 v).get i :=
  (B.realize_label (leg_valid _ e v off i)).exists

omit B in
private theorem leg_position {v : Fin 17}
    {i : Fin (legs (extractTheta2610PoleBits T).1 v).length}
    (h : x.label = (legs (extractTheta2610PoleBits T).1 v).get i) :
    x.f = (rotation (extractTheta2610PoleBits T).1 v).get ⟨i.val,by
      simpa [legs] using i.isLt⟩ ∧ x.v = v := by
  obtain ⟨i,hi⟩ := i
  simp only [KPortAt.label,legs,List.get_eq_getElem,List.getElem_map] at h
  exact Prod.mk.inj h

theorem rotation_slots (ex : ExactArcs T) (poles : D.Poles) (C : CrossBlocks D)
    (v : Fin 17) (off : KStar.offCut theta2610SimpleGraph e v = true)
    (i j k : Fin (legs (extractTheta2610PoleBits T).1 v).length) (ij : i < j) (jk : j < k) :
    let s := slot (extractTheta2610PoleBits T).1 e
      (P.toCrossingPattern C.frames.sign C.frames.antisymm) v
    cwStrictBetween 72 (s i).val (s j).val (s k).val = true := by
  obtain ⟨A⟩ := B.chart
  obtain ⟨a,ha⟩ := B.leg_port off i
  obtain ⟨b,hb⟩ := B.leg_port off j
  obtain ⟨c,hc⟩ := B.leg_port off k
  have ab : a ≠ b := fun h => leg_ne _ _ ij.ne (ha.symm.trans (h ▸ hb))
  have bc : b ≠ c := fun h => leg_ne _ _ jk.ne (hb.symm.trans (h ▸ hc))
  have ca : c ≠ a := fun h => leg_ne _ _ (ij.trans jk).ne (ha.symm.trans (h ▸ hc))
  have la := a.leg
  have lb := b.leg
  have lc := c.leg
  obtain ⟨af,av⟩ := leg_position ha
  obtain ⟨bf,bv⟩ := leg_position hb
  obtain ⟨cf,cv⟩ := leg_position hc
  rw [af,av] at la
  rw [bf,bv] at lb
  rw [cf,cv] at lc
  have pos : A.cw a.point b.point c.point := by
    change A.cw (D.path a.f a.z) (D.path b.f b.z) (D.path c.f c.z)
    rw [af,bf,cf]
    exact A.leg_indices ex poles (show i.val < j.val from ij) (show j.val < k.val from jk) la lb lc
  have result := (A.slots B ex poles C a b c ab bc ca).mp pos
  rw [KPortAt.code,KPortAt.code,KPortAt.code,ha,hb,hc] at result
  exact result

theorem k1_sat (ex : ExactArcs T) (poles : D.Poles)
    (v : Fin 17) (ids : Label × Label → Nat) (keep : Agrees 1939 C.bandPrimary fn)
    (defs : ∀ p q, starUse (extractTheta2610PoleBits T).1 e p q →
      Valid e p → Valid e q → p ≠ q →
      (prec (extractTheta2610PoleBits T).1 e p q (ids (key p q))).2.eval fn = true) :
    (k1 (extractTheta2610PoleBits T).1 e v ids).eval fn = true := by
  by_cases off : KStar.offCut theta2610SimpleGraph e v = true
  · have comparisons := fun (h : 3 ≤ (legs (extractTheta2610PoleBits T).1 v).length)
        (i j : Fin (legs (extractTheta2610PoleBits T).1 v).length) (ne : i ≠ j) =>
      defs _ _ ⟨v,off,h,List.get_mem _ i,List.get_mem _ j⟩
        (leg_valid _ e v off i) (leg_valid _ e v off j) (leg_ne _ v ne)
    exact (k1_iff _ _ _ ids off keep comparisons).mpr (B.rotation_slots ex poles C v off)
  · rw [k1,ite_eq_right off]
    rfl

end PlanarDrawing.KAdapted
end Db666.D2Geometry

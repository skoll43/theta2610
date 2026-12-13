import SphereCount
import SphereRect
import SphereTurnTransfer

/-!
# The second pole is forced by the first

Use only the tube about edge 0. The corner data for this tube require
the order at pole 0 and no rotation test at pole 1. After the parity
count, the exterior tripod at pole 1 recovers its order.
-/

open Set Filter Topology
open scoped unitInterval

namespace Db666.D2Geometry

open D2Plane D2Incidence ContinuousCrossingOrder Theta2610Encoder KSignedSum

variable {S : S2JordanSchoenfliesModel} [TopologicalSpace S.Point]
variable {T : TopologicalS2Thrackle S theta2610SimpleGraph} {P : ParameterizedEdges T}
variable {D : PlanarDrawing P} {r : ℝ}

namespace PoleParity
open KCompare

theorem forced (ex : ExactArcs T) (B : D.KAdapted (0 : Edge) r)
    (pole : D.FirstPole) (C : CrossBlocks D) (ori : (extractTheta2610PoleBits T).1 = false) :
    D.Poles := by
  have valid (p : Label) : Valid 0 p ↔
      (p.2 = tail p.1 ∨ p.2 = head p.1) ∧ ¬ (p.2 = tail 0 ∨ p.2 = head 0) := Iff.rfl
  obtain ⟨a, ha, _⟩ := B.realize_label ((valid anchor).mpr (by decide))
  obtain ⟨b, hb, _⟩ := B.realize_label ((valid left).mpr (by decide))
  obtain ⟨c, hc, _⟩ := B.realize_label ((valid right).mpr (by decide))
  have ab : a ≠ b := fun h => (by decide : anchor ≠ left) (ha.symm.trans (h ▸ hb))
  have bc : b ≠ c := fun h => (by decide : left ≠ right) (hb.symm.trans (h ▸ hc))
  have ca : c ≠ a := fun h => (by decide : right ≠ anchor) (hc.symm.trans (h ▸ ha))
  let p := P.toCrossingPattern C.frames.sign C.frames.antisymm
  have ea : (a.code C).slot = pos p anchor := by rw [KPortAt.code,ori,ha]; rfl
  have eb : (b.code C).slot = pos p left := by rw [KPortAt.code,ori,hb]; rfl
  have ec : (c.code C).slot = pos p right := by rw [KPortAt.code,ori,hc]; rfl
  have count := pole_order p (by rw [← ea,← eb]; exact KChord.slot_ne C ab)
    (by rw [← eb,← ec]; exact KChord.slot_ne C bc)
    (by rw [← ec,← ea]; exact KChord.slot_ne C ca) (rect_zero ex B pole C ori)
  rw [← ea,← ec,← eb] at count
  obtain ⟨A⟩ := B.chart
  have cw := (A.first_slots B ex pole C a c b ca.symm bc.symm ab.symm).mpr count
  change A.cw (D.path a.f a.z) (D.path c.f c.z) (D.path b.f b.z) at cw
  have ha' : a.f = (1 : Edge) ∧ a.v = (1 : Fin 17) := Prod.mk.inj ha
  have hb' : b.f = (7 : Edge) ∧ b.v = (1 : Fin 17) := Prod.mk.inj hb
  have hc' : c.f = (17 : Edge) ∧ c.v = (1 : Fin 17) := Prod.mk.inj hc
  have la := a.leg
  have lb := b.leg
  have lc := c.leg
  rw [ha'.1,ha'.2] at la
  rw [hb'.1,hb'.2] at lb
  rw [hc'.1,hc'.2] at lc
  rw [ha'.1,hc'.1,hb'.1] at cw
  refine ⟨pole,?_⟩
  rw [ori]
  exact (A.leg_cw ex la lc lb (by decide : (1 : Edge) ≠ 17)
    (by decide : (17 : Edge) ≠ 7) (by decide : (7 : Edge) ≠ 1)).mp cw

end PoleParity

theorem PlaneFamily.both_poles (A : PlaneFamily P) (ex : ExactArcs T) (alt : A.Alternating ex)
    (ori : (extractTheta2610PoleBits T).1 = false)
    (pole : (A.system ex).PoleTurn false 0 0 2 8) : (A.system ex).TurnPoles false := by
  obtain ⟨R,rep,E,paths,_,⟨C⟩⟩ := A.regularize ex alt zero_lt_one
  have first := A.first_of_turn ex rep paths (by rw [ori]; exact pole)
  obtain ⟨δ,hδ,bands⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp (E.k_adapted R.exact)
  have both := PoleParity.forced R.exact (bands ⟨hδ,le_rfl⟩ (0 : Edge)) first C ori
  exact ori ▸ A.turns_of_poles ex rep paths both

end Db666.D2Geometry

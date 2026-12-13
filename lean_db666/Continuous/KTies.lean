import KBank
import KKeyOrder
import D2ThetaCorners

/-!
# K. At most two ports per contact on Θ(2,6,10)

At a corner, the cut edge itself is one of at most three incidences.
At a crossing, the two ports have opposite directions.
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

private theorem distinct_at {v : Fin 17} (hv : Incident theta2610SimpleGraph e v)
    (hx : Incident theta2610SimpleGraph x.f v) (h : x ≠ y) : x.f ≠ y.f := by
  intro same
  apply h
  refine x.ext same ?_
  have a := x.leg.inc
  have b := y.leg.inc
  rw [← same] at b
  have xv : x.v ≠ v := fun ev => x.off (ev.symm ▸ hv)
  have yv : y.v ≠ v := fun ev => y.off (ev.symm ▸ hv)
  grind [Incident]

private theorem no_three_at {v : Fin 17} (hv : Incident theta2610SimpleGraph e v)
    (hx : Incident theta2610SimpleGraph x.f v) (hy : Incident theta2610SimpleGraph y.f v)
    (hz : Incident theta2610SimpleGraph z.f v) (xy : x ≠ y) (yz : y ≠ z) (zx : z ≠ x) :
    False := by
  have cases := theta_incident_cases hv hx hy hz x.ne.symm y.ne.symm (distinct_at hv hx xy)
  exact (distinct_at hv hy yz).symm ((cases.resolve_left z.ne).resolve_left (distinct_at hv hz zx))

theorem no_three (C : CrossBlocks D) (a : x.i = y.i) (b : y.i = z.i)
    (xy : x ≠ y) (yz : y ≠ z) (zx : z ≠ x) : False := by
  rcases (show 0 ≤ y.i from unitInterval.nonneg').eq_or_lt with t|lo
  · exact no_three_at (.inl rfl) ((P.kTime_zero_iff x.ne.symm).mp (a.trans t.symm))
      ((P.kTime_zero_iff y.ne.symm).mp t.symm)
      ((P.kTime_zero_iff z.ne.symm).mp (b.symm.trans t.symm)) xy yz zx
  rcases (show y.i ≤ 1 from unitInterval.le_one').eq_or_lt with t|hi
  · exact no_three_at (.inr rfl) ((P.kTime_one_iff x.ne.symm).mp (a.trans t))
      ((P.kTime_one_iff y.ne.symm).mp t)
      ((P.kTime_one_iff z.ne.symm).mp (b.symm.trans t)) xy yz zx
  have j := (y.opposite x C ⟨lo,hi⟩ a.symm xy.symm).1
  have k := (y.opposite z C ⟨lo,hi⟩ b yz).1
  have l := (z.opposite x C ⟨lo.trans_eq b,b.symm.trans_lt hi⟩ (a.trans b).symm zx).1
  rw [l] at k
  rw [j] at k
  simp at k

theorem cycle_turn {a b d : Plane} :
    CycleCW a b d ↔ CycleCW d a b :=
  ⟨fun h => h.rotate.rotate, fun h => h.rotate⟩

theorem cancel_left (a b : Plane) :
    CycleCW (-b) b a ↔ CycleCW (-a) b a := by
  rw [cycle_opposite_iff, CycleCW]
  have h : det (-b) b = 0 := by simp [det]; ring
  have k : det a (-b) = -det a b := by simp [det]; ring
  rw [h,k,det_swap b a]
  simp

theorem cancel_right (a b : Plane) :
    CycleCW (-a) b (-b) ↔ CycleCW (-a) b a := by
  rw [cycle_opposite_iff, CycleCW]
  have h : det b (-b) = 0 := by simp [det]; ring
  have k : det (-a) b = -det a b := by simp [det]; ring
  have l : det (-b) (-a) = -det a b := by simp [det]; ring
  rw [h,k,l]
  simp

end KPortAt
end Db666.D2Geometry

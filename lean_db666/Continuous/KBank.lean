import KKey

/-!
# K §2.4. Directions of the two ports at a crossing

The leg ending at the stored tail leaves the contact in the negative
edge direction. Its bank is the crossing sign. The leg toward the head
uses the positive direction and the complementary bank.
-/

open Set Filter Topology
open scoped unitInterval

namespace Db666.D2Geometry

open D2Plane D2Incidence ContinuousCrossingOrder Theta2610Encoder

namespace CrossBlocks

variable {S : S2JordanSchoenfliesModel} {G : SimpleGraphFin} [TopologicalSpace S.Point]
variable {T : TopologicalS2Thrackle S G} {P : ParameterizedEdges T}
variable {D : PlanarDrawing P} (C : CrossBlocks D) {e f : Fin G.numEdges}

/-- The two germs are measured in the original parameter of the edge. -/
theorem k_directions (hc : G.mustCross e f = true) {t j : I}
    (atCross : t = P.crossingParameter e f hc) :
    (j < t → StartsToward (D.path e) t j (-C.frames.ray e f)) ∧
    (t < j → StartsToward (D.path e) t j (C.frames.ray e f)) := by
  have ht : t ∈ Ioo (C.block e f).1 (C.block e f).2 := atCross.symm ▸ C.inside e f hc
  let den := ((C.block e f).2 : ℝ) - (C.block e f).1
  have pos : 0 < den := sub_pos.mpr (ht.1.trans ht.2)
  have localRay : ∀ᶠ z in 𝓝 t, D.path e z - D.path e t =
      (((z : ℝ) - t) / den) • C.frames.ray e f := by
    filter_upwards [Icc_mem_nhds ht.1 ht.2] with z hz
    have line := (D.poly e).linear _ (C.member e f hc)
    rw [line.slope (ht.1.trans ht.2) hz (Ioo_subset_Icc_self ht), add_sub_cancel_left]
    rfl
  constructor
  · intro before
    filter_upwards [localRay] with z eq mem ne
    rw [uIcc_of_ge before.le] at mem
    have neg : (z : ℝ) - t < 0 := sub_neg.mpr (mem.2.lt_of_ne ne)
    refine ⟨-(((z : ℝ) - t) / den), neg_pos.mpr (div_neg_of_neg_of_pos neg pos), ?_⟩
    rwa [neg_smul_neg]
  · intro after
    filter_upwards [localRay] with z eq mem ne
    rw [uIcc_of_le after.le] at mem
    exact ⟨_, div_pos (sub_pos.mpr (mem.1.lt_of_ne ne.symm)) pos, eq⟩

end CrossBlocks

namespace KPortAt

variable {S : S2JordanSchoenfliesModel} [TopologicalSpace S.Point]
variable {T : TopologicalS2Thrackle S theta2610SimpleGraph} {P : ParameterizedEdges T}
variable {D : PlanarDrawing P} {e : Edge} {r : ℝ} (x : KPortAt D e r)

noncomputable def ray (C : CrossBlocks D) : Plane :=
  if KCompare.atTail x.label then -C.frames.ray x.f e else C.frames.ray x.f e

theorem atTail_iff :
    KCompare.atTail x.label = true ↔ terminalTime theta2610SimpleGraph x.v x.f = 0 := by
  rw [KCompare.atTail, beq_iff_eq, terminalTime]
  change x.v = (theta2610SimpleGraph.endpoints x.f).1 ↔ _
  split <;> simp_all

theorem depart (C : CrossBlocks D) (mid : 0 < x.i ∧ x.i < 1) :
    StartsToward (D.path x.f) x.t x.z (x.ray C) := by
  have hc := (theta2610SimpleGraph.mustCross_symm x.f e).trans (x.crosses.mp mid)
  have dirs := C.k_directions hc (t := x.t) (j := x.z) (P.kTime_cross x.ne hc)
  rcases x.side with ⟨tail, lt⟩ | ⟨head, lt⟩
  · rw [ray, ite_eq_left (x.atTail_iff.mpr tail)]
    exact dirs.1 lt
  · rw [ray, ite_eq_right (mt x.atTail_iff.mp (head.trans_ne one_ne_zero))]
    exact dirs.2 lt

theorem backward (C : CrossBlocks D) (mid : 0 < x.i ∧ x.i < 1) {j : I} (h : j < x.i) :
    StartsToward (D.path e) x.i j (-C.frames.ray e x.f) :=
  (C.k_directions (x.crosses.mp mid) (P.kTime_cross x.ne.symm _)).1 h

theorem forward (C : CrossBlocks D) (mid : 0 < x.i ∧ x.i < 1) {j : I} (h : x.i < j) :
    StartsToward (D.path e) x.i j (C.frames.ray e x.f) :=
  (C.k_directions (x.crosses.mp mid) (P.kTime_cross x.ne.symm _)).2 h

theorem cycle_iff (C : CrossBlocks D) (mid : 0 < x.i ∧ x.i < 1) :
    CycleCW (-C.frames.ray e x.f) (x.ray C) (C.frames.ray e x.f) ↔ x.sideBank C = true := by
  have reverse (u v : Plane) : det u (-v) = det v u := by simp [det]; ring
  rw [cycle_opposite_iff, ray, sideBank]
  cases KCompare.atTail x.label
  · simp only [Bool.false_eq_true, ite_false]
    refine decide_eq_true_iff.symm.trans ?_
    change C.frames.sign e x.f = true ↔ _
    rw [C.frames.antisymm e x.f (x.crosses.mp mid)]
    simp
  · simp [reverse, Frames.sign]

theorem same_edge (y : KPortAt D e r) (mid : 0 < x.i ∧ x.i < 1) (a : x.i = y.i) :
    x.f = y.f := by
  have hx := x.crosses.mp mid
  have hy := y.crosses.mp (a ▸ mid)
  exact P.crossingParameter_injective e x.f y.f hx hy
    ((P.kTime_cross x.ne.symm hx).symm.trans (a.trans (P.kTime_cross y.ne.symm hy)))

theorem opposite (y : KPortAt D e r) (C : CrossBlocks D)
    (mid : 0 < x.i ∧ x.i < 1) (a : x.i = y.i) (ne : x ≠ y) :
    x.sideBank C = !y.sideBank C ∧ x.ray C = -y.ray C := by
  have same := x.same_edge y mid a
  have opp : KCompare.atTail x.label = !KCompare.atTail y.label := by
    apply Bool.eq_not_of_ne
    intro eq
    have iff := Bool.eq_iff_iff.mp eq
    rw [KCompare.atTail, KCompare.atTail, beq_iff_eq, beq_iff_eq] at iff
    change x.v = (theta2610SimpleGraph.endpoints x.f).1 ↔
      y.v = (theta2610SimpleGraph.endpoints y.f).1 at iff
    have ix := x.leg.inc
    have iy := y.leg.inc
    rw [same] at iff ix
    exact ne (x.ext same (by grind [Incident]))
  unfold sideBank ray
  rw [opp, same]
  cases KCompare.atTail y.label <;> simp

end KPortAt
end Db666.D2Geometry

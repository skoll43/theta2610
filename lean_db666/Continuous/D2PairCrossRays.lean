import D2ChordTables
import D2TripodGerm

/-!
# D2-06. Initial directions at a crossing

Retiming a branch changes the direction of the segment precisely for
decreasing time. In the three-arm test the first and third arms traverse
the first chord towards its start and end respectively.
-/

open Set Filter Topology
open scoped unitInterval

namespace Db666.D2Geometry

open D2Plane ContinuousCrossingOrder

noncomputable def orientRay (forward : Bool) (p : Plane) : Plane :=
  if forward then p else -p

private theorem directed_cycle (p q : Plane) (ne : det p q ≠ 0) (a b side : Bool) :
    CycleCW (-(orientRay a p)) (orientRay side (orientRay b q)) (orientRay a p) ↔
      D2Pair.sign a * D2Pair.sign b * D2Pair.sign (decide (0 < det p q)) =
        D2Pair.sign side := by
  have left (x y : Plane) : det (-x) y = -det x y := by simp [det]; ring
  have right (x y : Plane) : det x (-y) = -det x y := by simp [det]; ring
  rw [cycle_opposite_iff]
  rcases lt_or_gt_of_ne ne with h | h <;> cases a <;> cases b <;> cases side <;>
    simp [orientRay, left, right, D2Pair.sign, h, h.not_gt]

namespace CrossBlocks

variable {S : S2JordanSchoenfliesModel} {G : SimpleGraphFin} [TopologicalSpace S.Point]
variable {T : TopologicalS2Thrackle S G} {P : ParameterizedEdges T}
variable {D : PlanarDrawing P} (C : CrossBlocks D)
variable {e f : Fin G.numEdges}

theorem ray_toward (hc : G.mustCross e f = true) {time : I → I}
    (ct : Continuous time) (start : time 0 = P.crossingParameter e f hc)
    (forward : Bool) (order : if forward then StrictMono time else StrictAnti time) :
    StartsToward (D.path e ∘ time) 0 1 (orientRay forward (C.frames.ray e f)) := by
  have ht : time 0 ∈ Ioo (C.block e f).1 (C.block e f).2 :=
    start.symm ▸ C.inside e f hc
  let den := ((C.block e f).2 : ℝ) - (C.block e f).1
  have pos : 0 < den := sub_pos.mpr (ht.1.trans ht.2)
  filter_upwards [(ct.tendsto 0).eventually (Icc_mem_nhds ht.1 ht.2)] with z hz _ ne
  have line := (D.poly e).linear _ (C.member e f hc)
  have diff : D.path e (time z) - D.path e (time 0) =
      (((time z : ℝ) - time 0) / den) • C.frames.ray e f := by
    rw [line.slope (ht.1.trans ht.2) hz (Ioo_subset_Icc_self ht), add_sub_cancel_left]
    rfl
  have lt : 0 < z := unitInterval.nonneg'.lt_of_ne ne.symm
  cases forward
  · have before := (show StrictAnti time from order) lt
    have neg : (time z : ℝ) - time 0 < 0 := sub_neg.mpr before
    refine ⟨-(((time z : ℝ) - time 0) / den), neg_pos.mpr (div_neg_of_neg_of_pos neg pos), ?_⟩
    simpa only [Function.comp_apply, orientRay, Bool.false_eq_true, ↓reduceIte, neg_smul_neg]
      using diff
  · have after := (show StrictMono time from order) lt
    exact ⟨_, div_pos (sub_pos.mpr after) pos, diff⟩

theorem cycle_sign (hc : G.mustCross e f = true) (a b side : Bool) :
    CycleCW (-(orientRay a (C.frames.ray e f))) (orientRay side (orientRay b (C.frames.ray f e)))
      (orientRay a (C.frames.ray e f)) ↔
      D2Pair.sign a * D2Pair.sign b * D2Pair.sign (C.frames.sign e f) = D2Pair.sign side :=
  directed_cycle _ _ (C.frames.transverse e f hc) a b side

end CrossBlocks
end Db666.D2Geometry

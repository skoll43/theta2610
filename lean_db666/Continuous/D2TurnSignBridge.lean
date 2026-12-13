import D2Regularization
import D2TripodGerm
import D2CrossingArms

/-!
# Recovering the crossing sign from the original tripod

Read the two forward arms, followed by the backward arm on the first
edge. This order is clockwise exactly for a negative determinant.
The replacement preserves the turn of this ordered triple.
-/

open Set Filter Topology
open scoped unitInterval

namespace Db666.D2Geometry.PlaneFamily

open D2Plane ContinuousCrossingOrder

variable {S : S2JordanSchoenfliesModel} {G : SimpleGraphFin}
variable [TopologicalSpace S.Point] {T : TopologicalS2Thrackle S G}
variable {P : ParameterizedEdges T}

private theorem block_directions {D : PlanarDrawing P} (C : CrossBlocks D)
    (e d : Fin G.numEdges) (hc : G.mustCross e d = true) (t u : I)
    (eq : t = P.crossingParameter e d hc) :
    (t < u → StartsToward (D.path e) t u (C.frames.ray e d)) ∧
    (u < t → StartsToward (D.path e) t u (-C.frames.ray e d)) := by
  have ht : t ∈ Ioo (C.block e d).1 (C.block e d).2 := eq.symm ▸ C.inside e d hc
  let den := ((C.block e d).2 : ℝ) - (C.block e d).1
  have pos : 0 < den := sub_pos.mpr (ht.1.trans ht.2)
  have along : ∀ᶠ z in 𝓝 t, D.path e z - D.path e t =
      (((z : ℝ) - t) / den) • C.frames.ray e d := by
    filter_upwards [Icc_mem_nhds ht.1 ht.2] with z hz
    have line := (D.poly e).linear _ (C.member e d hc)
    rw [line.slope (ht.1.trans ht.2) hz (Ioo_subset_Icc_self ht), add_sub_cancel_left]
    rfl
  constructor
  · intro right
    filter_upwards [along] with z diff mem ne
    rw [uIcc_of_le right.le] at mem
    exact ⟨_, div_pos (sub_pos.mpr (mem.1.lt_of_ne ne.symm)) pos, diff⟩
  · intro left
    filter_upwards [along] with z diff mem ne
    rw [uIcc_of_ge left.le] at mem
    have neg : (z : ℝ) - t < 0 := sub_neg.mpr (mem.2.lt_of_ne ne)
    refine ⟨-(((z : ℝ) - t) / den), neg_pos.mpr (div_neg_of_neg_of_pos neg pos), ?_⟩
    rwa [neg_smul_neg]

private theorem opposite_cycle (p q : Plane) : CycleCW p q (-p) ↔ det p q < 0 := by
  have same : det q (-p) = det p q := by simp [det]; ring
  have collinear : det (-p) p = 0 := by simp [det]; ring
  simp [CycleCW, same, collinear]

theorem sign_of_turn (A : PlaneFamily P) (h : ExactArcs T) {ε : ℝ} {R : Redraw P}
    (rep : A.Represents h R ε) {D : PlanarDrawing R.edges}
    (paths : D.path = R.F) (C : CrossBlocks D)
    (e d : Fin G.numEdges) (hc : G.mustCross e d = true) (hd : G.mustCross d e = true)
    (i j k : (A.system h).Arm)
    (ei : i.gap.e = e) (ej : j.gap.e = d) (ek : k.gap.e = e)
    (ti : i.start = P.crossingParameter e d hc)
    (tj : j.start = P.crossingParameter d e hd)
    (tk : k.start = P.crossingParameter e d hc)
    (ri : i.start < i.stop) (rj : j.start < j.stop) (lk : k.stop < k.start)
    (a : Tripod (i.path A.path) (j.path A.path) (k.path A.path)) :
    C.frames.sign e d = false ↔ 0 < a.turn := by
  obtain ⟨b, preserved⟩ := rep.turns i j k a
  have di : StartsToward (i.path R.F) 0 1 (C.frames.ray e d) := by
    apply i.toward
    rw [← paths, ei]
    exact (block_directions C e d hc _ _ (ti.trans (R.crossingParameter e d hc).symm)).1 ri
  have dj : StartsToward (j.path R.F) 0 1 (C.frames.ray d e) := by
    apply j.toward
    rw [← paths, ej]
    exact (block_directions C d e hd _ _ (tj.trans (R.crossingParameter d e hd).symm)).1 rj
  have dk : StartsToward (k.path R.F) 0 1 (-C.frames.ray e d) := by
    apply k.toward
    rw [← paths, ek]
    exact (block_directions C e d hc _ _ (tk.trans (R.crossingParameter e d hc).symm)).2 lk
  have eq : b.turn = a.turn := preserved
  rw [← eq, b.germ_turn di dj dk, opposite_cycle, Frames.sign, decide_eq_false_iff_not,
    not_lt]
  exact ⟨fun le => le.lt_of_ne (C.frames.transverse e d hc), LT.lt.le⟩

/-- The canonical three arms of a mandatory crossing determine its sign
before the replacement is chosen. -/
theorem sign_of_crossing (A : PlaneFamily P) (h : ExactArcs T) {ε : ℝ} {R : Redraw P}
    (rep : A.Represents h R ε) {D : PlanarDrawing R.edges}
    (paths : D.path = R.F) (C : CrossBlocks D)
    (e d : Fin G.numEdges) (hc : G.mustCross e d = true) :
    C.frames.sign e d = false ↔
      0 < (A.crossing_tripod h e d hc false 0 1 2 (by decide) (by decide)).turn := by
  have hd := (G.mustCross_symm d e).trans hc
  have i := A.crossingArm_spec h e d hc true
  have j := A.crossingArm_spec h d e hd true
  have k := A.crossingArm_spec h e d hc false
  exact A.sign_of_turn h rep paths C e d hc hd
    (A.crossingArm h e d hc true) (A.crossingArm h d e hd true) (A.crossingArm h e d hc false)
    i.1 j.1 k.1 i.2.1 j.2.1 k.2.1
    (by rw [i.2.1]; exact i.2.2.2) (by rw [j.2.1]; exact j.2.2.2)
    (by rw [k.2.1]; exact k.2.2.2)
    (A.crossing_tripod h e d hc false 0 1 2 (by decide) (by decide))

end Db666.D2Geometry.PlaneFamily

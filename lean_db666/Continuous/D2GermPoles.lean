import D2PolygonTheta

/-!
# Local pole tests for Θ(2,6,10)

Use the same positive parameter distance from each incident terminal.
The resulting test depends only on the endpoint germs of the paths. On
a polygonal drawing each short chord is a positive multiple of the chord
of its terminal affine block, so both tests give the same pole orders.
-/

open Set Filter Topology
open scoped unitInterval

namespace Db666.D2Geometry

open D2Plane ContinuousCrossingOrder

noncomputable def shortChord (f : Fin 18 → I → Plane) (v : Fin 17) (e : Fin 18)
    (t : I) : Plane :=
  if terminalTime theta2610SimpleGraph v e = 0 then f e t - f e 0
  else f e (unitInterval.symm t) - f e 1

def LocalPoles (mirror : Bool) (f : Fin 18 → I → Plane) : Prop :=
  ∀ᶠ t in 𝓝[>] (0 : I),
    PoleOrder mirror (shortChord f 0 0 t) (shortChord f 0 2 t) (shortChord f 0 8 t) ∧
    PoleOrder mirror (shortChord f 1 1 t) (shortChord f 1 17 t) (shortChord f 1 7 t)

theorem LocalPoles.congr {m : Bool} {f g : Fin 18 → I → Plane} (h : LocalPoles m f)
    (h₀ : ∀ e, f e =ᶠ[𝓝 (0 : I)] g e) (h₁ : ∀ e, f e =ᶠ[𝓝 (1 : I)] g e) :
    LocalPoles m g := by
  have reverse : Tendsto unitInterval.symm (𝓝[>] (0 : I)) (𝓝 (1 : I)) := by
    rw [← unitInterval.symm_zero]
    exact tendsto_nhdsWithin_of_tendsto_nhds (unitInterval.continuous_symm.tendsto _)
  have same : ∀ᶠ t in 𝓝[>] (0 : I), ∀ v e, shortChord f v e t = shortChord g v e t := by
    refine eventually_all.mpr fun v => eventually_all.mpr fun e => ?_
    filter_upwards [(h₀ e).filter_mono nhdsWithin_le_nhds, (h₁ e).comp_tendsto reverse]
      with t ht hs
    unfold shortChord
    rw [ht, (h₀ e).eq_of_nhds, (h₁ e).eq_of_nhds]
    rw [Function.comp_apply, Function.comp_apply] at hs
    rw [hs]
  filter_upwards [same, h] with t eq poles
  simpa only [eq] using poles

theorem PoleOrder.scale {m : Bool} {p q w : Plane} (h : PoleOrder m p q w)
    {a b d : ℝ} (ha : 0 < a) (hb : 0 < b) (hd : 0 < d) :
    PoleOrder m (a • p) (b • q) (d • w) := by
  cases m
  · exact CycleCW.scale (show CycleCW p w q from h) ha hd hb
  · exact CycleCW.scale (show CycleCW p q w from h) ha hb hd

theorem PoleOrder.scale_iff {m : Bool} {p q w : Plane} {a b d : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hd : 0 < d) :
    PoleOrder m (a • p) (b • q) (d • w) ↔ PoleOrder m p q w := by
  refine ⟨fun h => ?_, fun h => h.scale ha hb hd⟩
  simpa only [inv_smul_smul₀ ha.ne', inv_smul_smul₀ hb.ne', inv_smul_smul₀ hd.ne'] using
    h.scale (inv_pos.mpr ha) (inv_pos.mpr hb) (inv_pos.mpr hd)

namespace PlanarDrawing

variable {S : S2JordanSchoenfliesModel} [TopologicalSpace S.Point]
variable {T : TopologicalS2Thrackle S theta2610SimpleGraph} {P : ParameterizedEdges T}
variable (D : PlanarDrawing P)

theorem shortChord_scale (v : Fin 17) (e : Fin 18) :
    ∀ᶠ t in 𝓝[>] (0 : I), ∃ a : ℝ, 0 < a ∧ shortChord D.path v e t = a • D.thetaChord v e := by
  rcases D.near_block v e with ⟨first, hw, block⟩ | ⟨last, hw, block⟩
  · have line : LinearOn (D.path e) 0 (D.near v e) := (D.poly e).linear _ block
    filter_upwards [Ioo_mem_nhdsGT hw] with t ht
    have eq := line.slope hw (Ioo_subset_Icc_self ht) (left_mem_Icc.mpr hw.le)
    have num : 0 < (t : ℝ) - ((0 : I) : ℝ) := sub_pos.mpr ht.1
    have den : 0 < (D.near v e : ℝ) - ((0 : I) : ℝ) := sub_pos.mpr hw
    refine ⟨_, div_pos num den, ?_⟩
    unfold shortChord thetaChord chord
    rw [first, ite_eq_left rfl, eq, add_sub_cancel_left]
  · have line : LinearOn (D.path e) (D.near v e) 1 := (D.poly e).linear _ block
    have pos : 0 < unitInterval.symm (D.near v e) := by
      simpa using unitInterval.symm_lt_symm.mpr hw
    filter_upwards [Ioo_mem_nhdsGT pos] with t ht
    have lo : D.near v e < unitInterval.symm t := by
      simpa using unitInterval.symm_lt_symm.mpr ht.2
    have hi : unitInterval.symm t < 1 := by
      simpa using unitInterval.symm_lt_symm.mpr ht.1
    have eq := line.slope hw (show unitInterval.symm t ∈ Icc (D.near v e) 1
      from ⟨lo.le, hi.le⟩) (right_mem_Icc.mpr hw.le)
    have num : (unitInterval.symm t : ℝ) - ((1 : I) : ℝ) < 0 := sub_neg.mpr hi
    have den : 0 < ((1 : I) : ℝ) - (D.near v e : ℝ) := sub_pos.mpr hw
    refine ⟨_, neg_pos.mpr (div_neg_of_neg_of_pos num den), ?_⟩
    unfold shortChord thetaChord chord
    rw [last, ite_eq_right one_ne_zero, eq, add_sub_cancel_left, neg_smul, ← smul_neg, neg_sub]

theorem local_poles_iff : LocalPoles (extractTheta2610PoleBits T).1 D.path ↔ D.Poles := by
  let m := (extractTheta2610PoleBits T).1
  have scale := eventually_all.mpr fun v => eventually_all.mpr fun e => D.shortChord_scale v e
  have cmp : ∀ᶠ t in 𝓝[>] (0 : I), ∀ v e i j,
      PoleOrder m (shortChord D.path v e t) (shortChord D.path v i t) (shortChord D.path v j t) ↔
      PoleOrder m (D.thetaChord v e) (D.thetaChord v i) (D.thetaChord v j) := by
    filter_upwards [scale] with t h v e i j
    obtain ⟨a, ha, p⟩ := h v e
    obtain ⟨b, hb, q⟩ := h v i
    obtain ⟨d, hd, w⟩ := h v j
    rw [p, q, w, PoleOrder.scale_iff ha hb hd]
  constructor
  · intro h
    let _ := nhdsGT_neBot_of_exists_gt (a := (0 : I)) ⟨1, zero_lt_one⟩
    obtain ⟨t, test, both⟩ := (cmp.and h).exists
    exact ⟨(test 0 0 2 8).mp both.1, (test 1 1 17 7).mp both.2⟩
  · intro h
    filter_upwards [cmp] with t test
    exact ⟨(test 0 0 2 8).mpr h.1, (test 1 1 17 7).mpr h.2⟩

theorem poles_of_local (h : LocalPoles (extractTheta2610PoleBits T).1 D.path) : D.Poles :=
  D.local_poles_iff.mp h

theorem local_of_poles (h : D.Poles) : LocalPoles (extractTheta2610PoleBits T).1 D.path :=
  D.local_poles_iff.mpr h

end PlanarDrawing
end Db666.D2Geometry

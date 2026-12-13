import ContinuousCrossingOrder
import D2Inversion
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# One plane chart for finitely many embedded arcs

If the image of an arc contained an open disk, on a small circle we could
continuously assign each point its time along the arc. The difference of
the times at opposite points changes sign in half a turn. A zero would
identify two distinct points. Thus finitely many such images leave a
point free, which translation and inversion can move to infinity.
-/

open Set Filter Topology OnePoint Real
open scoped unitInterval

namespace Db666.D2Geometry

open D2Plane ContinuousCrossingOrder

private theorem antipodal_times (u : ℝ → I) (hc : Continuous u)
    (period : u (π + π) = u 0) : ∃ t, u t = u (t + π) := by
  let d (t : ℝ) := (u t : ℝ) - u (t + π)
  have h := continuous_subtype_val.comp hc
  have cd : Continuous d := h.sub (h.comp (continuous_id.add continuous_const))
  have swap : d π = -d 0 := by simp [d, period]
  have between : 0 ∈ uIcc (d 0) (d π) := by
    rw [swap, mem_uIcc]
    exact (le_total (d 0) 0).imp (fun l => ⟨l, neg_nonneg.mpr l⟩)
      (fun l => ⟨neg_nonpos.mpr l, l⟩)
  obtain ⟨t, _, eq⟩ := intermediate_value_uIcc cd.continuousOn between
  exact ⟨t, Subtype.ext (sub_eq_zero.mp eq)⟩

/-- Viewed in the affine chart, the image of an embedded interval is
nowhere dense, even if the arc passes through infinity. -/
theorem arc_nowhere_dense {g : I → Sphere} (hc : Continuous g) (hi : Function.Injective g) :
    IsNowhereDense (((↑) : Plane → Sphere) ⁻¹' range g) := by
  have closed := (isCompact_range hc).isClosed.preimage OnePoint.continuous_coe
  apply closed.isNowhereDense_iff.mpr
  apply eq_empty_iff_forall_notMem.mpr
  intro p inside
  obtain ⟨r, hr, sub⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp inside)
  let v (t : ℝ) : Plane := (cos t, sin t)
  let circle (t : ℝ) := p + (r / 2) • v t
  have on (t : ℝ) : (circle t : Sphere) ∈ range g := by
    apply sub
    have norm : ‖v t‖ ≤ 1 := by
      rw [Prod.norm_def]
      exact max_le (abs_cos_le_one _) (abs_sin_le_one _)
    dsimp only [circle]
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg (half_pos hr).le]
    exact (mul_le_of_le_one_right (half_pos hr).le norm).trans_lt (half_lt_self hr)
  choose u hit using on
  have cu : Continuous u := by
    apply (hc.isClosedEmbedding hi).isEmbedding.continuous_iff.mpr
    have eq : g ∘ u = OnePoint.some ∘ circle := funext hit
    rw [eq]
    apply OnePoint.continuous_coe.comp
    unfold circle v
    fun_prop
  have period : u (π + π) = u 0 := by
    apply hi
    rw [hit, hit]
    simp [circle, v, cos_add_pi, sin_add_pi]
  obtain ⟨t, eq⟩ := antipodal_times u cu period
  have same := OnePoint.coe_injective ((hit t).symm.trans ((congrArg g eq).trans (hit _)))
  have reverse : v (t + π) = -v t := Prod.ext (cos_add_pi t) (sin_add_pi t)
  have zero : v t = 0 := by
    have h : v t = v (t + π) := (smul_right_inj (half_pos hr).ne').mp (add_left_cancel same)
    exact neg_eq_self.mp (reverse.symm.trans h.symm)
  have norm : (v t).1 ^ 2 + (v t).2 ^ 2 = 1 := cos_sq_add_sin_sq t
  simp [zero] at norm

theorem arcs_avoid {ι : Type} [Finite ι] (g : ι → I → Sphere)
    (hc : ∀ i, Continuous (g i)) (hi : ∀ i, Function.Injective (g i)) :
    ∃ p : Plane, ∀ i t, g i t ≠ (p : Sphere) := by
  let K (i : ι) := ((↑) : Plane → Sphere) ⁻¹' range (g i)
  have thin : IsNowhereDense (⋃ i, K i) :=
    IsNowhereDense.iUnion fun i => arc_nowhere_dense (hc i) (hi i)
  have ne : (⋃ i, K i) ≠ univ := by
    intro full
    simp [IsNowhereDense, full] at thin
  obtain ⟨p, hp⟩ := (ne_univ_iff_exists_notMem _).mp ne
  exact ⟨p, fun i t eq => hp (mem_iUnion.mpr ⟨i, t, eq⟩)⟩

private noncomputable def sphereInvert (z : Sphere) : Sphere :=
  z.elim ((0 : Plane) : Sphere) outward

private theorem sphereInvert_twice : Function.Involutive sphereInvert := by
  intro z
  induction z using OnePoint.rec with
  | infty => exact outward_zero
  | coe x =>
    change sphereInvert (outward x) = (x : Sphere)
    by_cases hx : x = 0
    · rw [hx, outward_zero]
      rfl
    have ne : invert x ≠ 0 := fun h => hx
      (invert_involutive.injective (h.trans (by simp [invert])))
    rw [outward, ite_eq_right hx]
    change outward (invert x) = (x : Sphere)
    rw [outward, ite_eq_right ne, invert_involutive x]

private theorem continuous_sphereInvert : Continuous sphereInvert := by
  apply continuous_iff_continuousAt.mpr
  intro z
  induction z using OnePoint.rec with
  | coe x => exact OnePoint.continuousAt_coe.mpr continuous_outward.continuousAt
  | infty =>
    apply OnePoint.continuousAt_infty'.mpr
    rw [coclosedCompact_eq_cocompact]
    have tends : Tendsto invert (cocompact Plane) (𝓝 0) := by
      rw [← Metric.cobounded_eq_cocompact, tendsto_zero_iff_norm_tendsto_zero]
      simp only [norm_invert]
      exact tendsto_inv_atTop_zero.comp
        ((tendsto_norm_atTop_iff_cobounded (f := id)).mpr tendsto_id)
    apply (OnePoint.continuous_coe.continuousAt.tendsto.comp tends).congr'
    filter_upwards [(isCompact_singleton (x := (0 : Plane))).compl_mem_cocompact] with x hx
    exact (ite_eq_right (show x ≠ 0 from hx)).symm

/-- Inversion for the maximum norm on the compactified plane. -/
noncomputable def squareInversion : Sphere ≃ₜ Sphere :=
  ⟨⟨sphereInvert, sphereInvert, sphereInvert_twice, sphereInvert_twice⟩,
    continuous_sphereInvert, continuous_sphereInvert⟩

theorem squareInversion_coe (x : Plane) : squareInversion x = outward x := rfl

theorem chart_pole (p : Plane) : ∃ H : Sphere ≃ₜ Sphere, H p = ∞ := by
  let J := squareInversion
  refine ⟨(Homeomorph.subRight p).onePointCongr.trans J, ?_⟩
  rw [Homeomorph.trans_apply, Homeomorph.onePointCongr_apply, OnePoint.map_some,
    Homeomorph.subRight_apply, sub_self]
  exact outward_zero

variable {S : S2JordanSchoenfliesModel} {G : SimpleGraphFin}
variable [TopologicalSpace S.Point] {T : TopologicalS2Thrackle S G}

/-- A single change of chart puts all edge images in the finite plane. -/
theorem sphere_chart (P : ParameterizedEdges T) (ψ : S.Point ≃ₜ Sphere) :
    ∃ ψ' : S.Point ≃ₜ Sphere, ∃ f : Fin G.numEdges → I → Plane,
      ∀ e t, ψ' (P.edgePath e t) = (f e t : Sphere) := by
  obtain ⟨p, avoid⟩ := arcs_avoid (fun e => ψ ∘ P.edgePath e)
    (fun e => ψ.continuous.comp (P.edgePath e).continuous)
    (fun e => ψ.injective.comp (P.injective e))
  obtain ⟨J, pole⟩ := chart_pole p
  have ne (e : Fin G.numEdges) (t : I) : (ψ.trans J) (P.edgePath e t) ≠ ∞ :=
    fun eq => avoid e t (J.injective (eq.trans pole.symm))
  choose f h using fun e t => OnePoint.ne_infty_iff_exists.mp (ne e t)
  exact ⟨ψ.trans J, f, fun e t => (h e t).symm⟩

end Db666.D2Geometry

import R3Extensions
import R3Pole
import R3Center
import D2AxesChart

/-!
# Global plane coordinates at a crossing

Move the puncture away from the crossing by conjugating an interior
motion of the unit square by scaled inversion. The resulting plane
chart agrees with the given sphere chart near the crossing.
-/

open Set Filter Topology OnePoint

namespace Db666.R3

open D2Plane D2Geometry SphereReduction Theta2610Encoder

private theorem fix_near_infty (H : Plane ≃ₜ Plane)
    (fix : ∀ x : Plane, 1 ≤ ‖x‖ → H x = x) :
    ∀ᶠ z : Sphere in 𝓝 ∞, H.symm.onePointCongr z = z := by
  have outside : ∀ᶠ z : Sphere in 𝓝 ∞,
      z ∉ ((↑) : Plane → Sphere) '' Metric.closedBall (0 : Plane) 1 :=
    ((isCompact_closedBall (0 : Plane) 1).image OnePoint.continuous_coe).isClosed.isOpen_compl.mem_nhds
      OnePoint.infty_notMem_image_coe
  filter_upwards [outside] with z hz
  induction z using OnePoint.rec with
  | infty => rfl
  | coe x =>
    have big : 1 ≤ ‖x‖ := le_of_not_gt fun lt =>
      hz ⟨x, by simpa using lt.le, rfl⟩
    rw [Homeomorph.onePointCongr_apply, map_some, H.symm_apply_eq.mpr (fix x big).symm]

/-- Realize a sphere chart centered at zero by a plane homeomorphism on
a neighborhood of the center. -/
theorem plane_germ (G : Sphere ≃ₜ Sphere) {p : Plane}
    (center : G p = ((0 : Plane) : Sphere)) :
    ∃ H : Plane ≃ₜ Plane, H p = 0 ∧ ∀ᶠ z : Plane in 𝓝 p, (H z : Sphere) = G z := by
  have notPole : squareInversion (G ∞) ≠ ∞ := by
    intro he
    have eq : squareInversion (G p) = ∞ := by rw [center, squareInversion_coe, outward_zero]
    exact coe_ne_infty p (G.injective (squareInversion.injective (eq.trans he.symm)))
  obtain ⟨x, hx⟩ := ne_infty_iff_exists.mp notPole
  let R := ‖x‖ + 1
  have pos : 0 < R := by unfold R; positivity
  let S : Plane ≃ₜ Plane := Homeomorph.smulOfNeZero R⁻¹ (inv_ne_zero pos.ne')
  have small : ‖S x‖ < 1 := by
    change ‖R⁻¹ • x‖ < 1
    rw [norm_smul, Real.norm_of_nonneg (inv_pos.mpr pos).le, inv_mul_lt_iff₀ pos, mul_one]
    exact lt_add_one _
  let K := squareInversion.trans S.onePointCongr
  have kZero : K ((0 : Plane) : Sphere) = ∞ := by
    rw [show K _ = S.onePointCongr (squareInversion ((0 : Plane) : Sphere)) from rfl,
      squareInversion_coe, outward_zero]
    rfl
  have kPole : K ∞ = ((0 : Plane) : Sphere) := by
    change ((R⁻¹ • (0 : Plane) : Plane) : Sphere) = _
    rw [smul_zero]
  obtain ⟨M, mv, fix⟩ := move_center small
  let J := ((G.trans K).trans M.symm.onePointCongr).trans K.symm
  have jp : J ∞ = ∞ := by
    have v : K (G ∞) = (S x : Sphere) := by
      dsimp only [K, Homeomorph.trans_apply]
      rw [← hx]
      rfl
    simp only [J, Homeomorph.trans_apply, v, Homeomorph.onePointCongr_apply, map_some,
      M.symm_apply_eq.mpr mv.symm]
    exact K.symm_apply_eq.mpr kPole.symm
  obtain ⟨H, hj⟩ := plane_restriction J jp
  have f : ∀ᶠ z : Plane in 𝓝 p, (H z : Sphere) = G z := by
    have tends : Tendsto ((G.trans K) ∘ ((↑) : Plane → Sphere)) (𝓝 p) (𝓝 ∞) := by
      rw [← kZero, ← center]
      exact ((G.trans K).continuous.comp OnePoint.continuous_coe).continuousAt
    filter_upwards [tends.eventually (fix_near_infty M fix)] with z hz
    rw [hj, show J z = K.symm (M.symm.onePointCongr (((G.trans K) ∘ OnePoint.some) z)) from rfl,
      hz, Function.comp_apply, Homeomorph.trans_apply, Homeomorph.symm_apply_apply]
  exact ⟨H, coe_injective (f.self_of_nhds.trans center), f⟩

theorem plane_axes {U : Drawing} (A : Chart U) {e f : Edge} (hc : Cross e f) :
    let p := A.path e ((Concrete.parameters U).crossingParameter e f hc)
    ∃ H : Plane ≃ₜ Plane, H p = 0 ∧ ∀ᶠ z in 𝓝 p,
      (z ∈ range (A.path e) ↔ (H z).2 = 0) ∧
      (z ∈ range (A.path f) ↔ (H z).1 = 0) := by
  let t := (Concrete.parameters U).crossingParameter e f hc
  let p := A.path e t
  have cross : Concrete.Crosses (U.edgeArc e) (U.edgeArc f)
      ((Concrete.parameters U).edgePath e t) :=
    (Concrete.parameters U).crossingParameter_spec e f hc
  obtain ⟨φ, center, δ, pos, axes⟩ := cross.2.2.elim id Concrete.Axes.symm
  have center' : (A.ψ.symm.trans φ) p = ((0 : Plane) : Sphere) := by
    rw [Homeomorph.trans_apply, show (p : Sphere) = _ from (A.realize e t).symm,
      Homeomorph.symm_apply_apply, center]
  obtain ⟨H, hp, matchH⟩ := plane_germ _ center'
  refine ⟨H, hp, ?_⟩
  have near : ∀ᶠ z in 𝓝 p, ‖H z‖ < δ :=
    H.continuous.norm.continuousAt.eventually (gt_mem_nhds (by simpa [hp] using pos))
  filter_upwards [near, matchH] with z hz h
  rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs, max_lt_iff] at hz
  have test := axes _ _ hz.1 hz.2
  have mem (g : Edge) : z ∈ range (A.path g) ↔
      φ.symm (H z : Sphere) ∈ range (U.edgeArc g).path := by
    rw [h, Homeomorph.trans_apply, Homeomorph.symm_apply_apply]
    constructor
    · rintro ⟨u, rfl⟩
      exact ⟨u, (A.ψ.symm_apply_eq.mpr (A.realize g u).symm).symm⟩
    · rintro ⟨u, hu⟩
      exact ⟨u, coe_injective ((A.realize g u).symm.trans
        (A.ψ.symm_apply_eq.mp hu.symm).symm)⟩
  exact ⟨(mem e).trans test.1, (mem f).trans test.2⟩

end Db666.R3

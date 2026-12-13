import D2Branch
import D2TurnSign

/-!
For two straight branches meeting only at their initial point, the
secants avoid the cut of the principal logarithm. The argument at the
far endpoint is the turn from the incoming ray to the outgoing ray,
independently of the two speeds.
-/

open scoped unitInterval

namespace Db666.D2Geometry

open D2Plane

variable {f g : I → Plane} {p q : Plane}

private theorem z_inj : Function.Injective planeZ := by
  intro x y h
  exact Prod.ext (congrArg Complex.re h) (congrArg Complex.im h)

private theorem z_scale (t : ℝ) (x : Plane) :
    planeZ (t • x) = (t : ℂ) * planeZ x := by
  apply Complex.ext <;> simp [planeZ]

private theorem z_sub (x y : Plane) : planeZ (x - y) = planeZ x - planeZ y := rfl

private def Ray (f : I → Plane) (p : Plane) : Prop :=
  ∀ t : I, t ≠ 0 → ∃ s : ℝ, 0 < s ∧ f t - f 0 = s • p

private theorem Ray.coeff (h : Ray f p) (t : I) :
    ∃ s : ℝ, 0 ≤ s ∧ f t - f 0 = s • p := by
  by_cases ht : t = 0
  · exact ⟨0, le_rfl, by simp [ht]⟩
  obtain ⟨s, hs, eq⟩ := h t ht
  exact ⟨s, hs.le, eq⟩

private theorem Ray.ne (h : Ray f p) (ht : f 1 ≠ f 0) : planeZ p ≠ 0 := by
  intro eq
  obtain ⟨s, _, hs⟩ := h 1 one_ne_zero
  have zero : p = 0 := z_inj eq
  exact ht (sub_eq_zero.mp (by simpa [zero] using hs))

/-- If the two rays agreed, at some time the two traversals would have
equal distance from the common centre, and hence would coincide. -/
private theorem distinct_rays (fr : Fork f g) (cf : Continuous f) (cg : Continuous g)
    (left : Ray f p) (right : Ray g q) {c : ℝ} (hc : 0 < c) : q ≠ c • p := by
  rintro rfl
  let d (t : I) := ‖g t - g 0‖ - ‖f (unitInterval.symm t) - f 0‖
  have cont : Continuous d := by unfold d; fun_prop
  have range : (0 : ℝ) ∈ Set.Icc (d 0) (d 1) := by
    simp [d, Set.mem_Icc]
  obtain ⟨t, eq⟩ := intermediate_value_univ 0 1 cont range
  obtain ⟨a, ha, u⟩ := left.coeff (unitInterval.symm t)
  obtain ⟨b, hb, v⟩ := right.coeff t
  rw [smul_smul] at v
  have nz : p ≠ 0 := by
    rintro rfl
    exact left.ne (fun h => one_ne_zero (fr.2 1 0 (h.trans fr.1)).1) rfl
  unfold d at eq
  rw [v, u, norm_smul, norm_smul, Real.norm_of_nonneg ha,
    Real.norm_of_nonneg (mul_nonneg hb hc.le)] at eq
  have same := mul_right_cancel₀ (norm_ne_zero_iff.mpr nz) (sub_eq_zero.mp eq)
  rw [same, ← u, fr.1] at v
  obtain ⟨l, rfl⟩ := fr.2 _ _ (sub_left_inj.mp v).symm
  exact one_ne_zero (unitInterval.symm_zero.symm.trans l)

private theorem ray_slit (fr : Fork f g) (cf : Continuous f) (cg : Continuous g)
    (left : Ray f p) (right : Ray g q) (hp : planeZ p ≠ 0) (hq : planeZ q ≠ 0) :
    planeZ q / (-planeZ p) ∈ Complex.slitPlane := by
  let z := planeZ q / (-planeZ p)
  have nz : z ≠ 0 := div_ne_zero hq (neg_ne_zero.mpr hp)
  change z ∈ Complex.slitPlane
  rw [Complex.mem_slitPlane_iff]
  by_contra! h
  have real : (z.re : ℂ) = z := Complex.ext rfl h.2.symm
  have neg : z.re < 0 := h.1.lt_of_ne fun eq => nz (real.symm.trans (by simp [eq]))
  apply distinct_rays fr cf cg left right (neg_pos.mpr neg)
  apply z_inj
  rw [z_scale, Complex.ofReal_neg, real, neg_mul, ← mul_neg]
  exact (div_mul_cancel₀ _ (neg_ne_zero.mpr hp)).symm

private theorem slit_step {z : ℂ} (hz : z ∈ Complex.slitPlane) {a b : ℝ}
    (ha : 0 < a) (hb : 0 ≤ b) : (a : ℂ) * z + b ∈ Complex.slitPlane := by
  simp only [Complex.mem_slitPlane_iff, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, Complex.add_im, Complex.mul_im, zero_mul, sub_zero, add_zero] at hz ⊢
  exact hz.imp (fun h => add_pos_of_pos_of_nonneg (mul_pos ha h) hb) (mul_ne_zero ha.ne')

theorem ray_secant (fr : Fork f g) (cf : Continuous f) (cg : Continuous g)
    (left : ∀ t : I, t ≠ 0 → ∃ s : ℝ, 0 < s ∧ f t - f 0 = s • p)
    (right : ∀ t : I, t ≠ 0 → ∃ s : ℝ, 0 < s ∧ g t - g 0 = s • q) :
    planeZ p ≠ 0 ∧ planeZ q ≠ 0 ∧ planeZ q / (-planeZ p) ∈ Complex.slitPlane ∧
      (∀ t, secant f g t ∈ Complex.slitPlane) ∧
      (secant f g 1).arg = (planeZ q / (-planeZ p)).arg := by
  have hp := Ray.ne left (fun h => one_ne_zero (fr.2 1 0 (h.trans fr.1)).1)
  have hq := Ray.ne right (fun h => one_ne_zero (fr.2 0 1 (fr.1.trans h.symm)).2)
  have slit := ray_slit fr cf cg left right hp hq
  obtain ⟨d, hd, den⟩ := left 1 one_ne_zero
  have nd : (d : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hd.ne'
  have base : planeZ (f 0 - f 1) = -((d : ℂ) * planeZ p) := by
    rw [← z_scale, ← den, z_sub, z_sub, neg_sub]
  have formula (t : I) {a b : ℝ} (ha : g t - g 0 = a • q)
      (hb : f (unitInterval.symm t) - f 0 = b • p) :
      secant f g t = ↑(a / d) * (planeZ q / (-planeZ p)) + ↑(b / d) := by
    have diff : g t - f (unitInterval.symm t) = a • q - b • p := by
      rw [← ha, ← hb, fr.1, sub_sub_sub_cancel_right]
    rw [secant, diff, base, z_sub, z_scale, z_scale, Complex.ofReal_div, Complex.ofReal_div]
    field_simp
    ring
  refine ⟨hp, hq, slit, fun t => ?_, ?_⟩
  · by_cases ht : t = 0
    · subst t
      rw [secant, unitInterval.symm_zero, ← fr.1, base, div_self (neg_ne_zero.mpr
        (mul_ne_zero nd hp))]
      simp [Complex.mem_slitPlane_iff]
    obtain ⟨a, ha, eq⟩ := right t ht
    obtain ⟨b, hb, eq'⟩ := Ray.coeff left (unitInterval.symm t)
    rw [formula t eq eq']
    exact slit_step slit (div_pos ha hd) (div_nonneg hb hd.le)
  · obtain ⟨a, ha, eq⟩ := right 1 one_ne_zero
    rw [formula 1 (b := 0) eq (by simp), zero_div, Complex.ofReal_zero, add_zero]
    exact Complex.arg_real_mul _ (div_pos ha hd)

end Db666.D2Geometry

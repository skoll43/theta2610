import R3ModelFace

/-!
# Squeezing the exterior of the triangular model

The three barycentric coordinates sum to one. Replacing negative
coordinates by zero and renormalizing gives a continuous retraction
onto the closed triangle. Scaling about this projection multiplies
all positive coordinates by a common factor, preserving the projection.
This gives the inverse scaling explicitly, even far from the triangle.
-/

namespace Db666.R3.Template

open D2Plane

noncomputable section

private def a (z : Plane) : ℝ := (z.2 - z.1) / 2
private def d (z : Plane) : ℝ := (z.2 + z.1) / 2
private def c (z : Plane) : ℝ := 1 - z.2

private theorem total (z : Plane) : a z + d z + c z = 1 := by
  unfold a d c
  ring

private theorem coordinates (z : Plane) :
    level true z ≤ 0 ↔ 0 ≤ a z ∧ 0 ≤ d z ∧ 0 ≤ c z := by
  simp only [level, phase, ↓reduceIte, one_mul, max_le_iff, sub_nonpos, abs_le, a, d, c]
  constructor
  · rintro ⟨⟨l,r⟩,h⟩
    exact ⟨by linarith, by linarith, by linarith⟩
  · rintro ⟨l,r,h⟩
    exact ⟨⟨by linarith, by linarith⟩, by linarith⟩

private def mass (z : Plane) : ℝ := max (a z) 0 + max (d z) 0 + max (c z) 0

private theorem mass_ge (z : Plane) : 1 ≤ mass z :=
  (total z).symm.trans_le (add_le_add
    (add_le_add (le_max_left _ _) (le_max_left _ _)) (le_max_left _ _))

private theorem mass_pos (z : Plane) : 0 < mass z := zero_lt_one.trans_le (mass_ge z)

/-- Projection to the model triangle with vertices (-1,1), (1,1), (0,0). -/
def project (z : Plane) : Plane :=
  (max (d z) 0 / mass z - max (a z) 0 / mass z,
   max (d z) 0 / mass z + max (a z) 0 / mass z)

private theorem project_a (z : Plane) : a (project z) = max (a z) 0 / mass z := by
  simp only [a,project]
  ring

private theorem project_d (z : Plane) : d (project z) = max (d z) 0 / mass z := by
  simp only [d,project]
  ring

private theorem project_c (z : Plane) : c (project z) = max (c z) 0 / mass z := by
  have h := total (project z)
  rw [project_a, project_d] at h
  have m : max (a z) 0 / mass z + max (d z) 0 / mass z + max (c z) 0 / mass z = 1 := by
    rw [← add_div, ← add_div]
    exact div_self (mass_pos z).ne'
  exact add_left_cancel (h.trans m.symm)

theorem project_mem (z : Plane) : level true (project z) ≤ 0 := by
  rw [coordinates, project_a, project_d, project_c]
  refine ⟨?_,?_,?_⟩ <;> exact div_nonneg (le_max_right ..) (mass_pos z).le

theorem project_fixed {z : Plane} (h : level true z ≤ 0) : project z = z := by
  obtain ⟨ha,hd,hc⟩ := (coordinates z).mp h
  have hm : mass z = 1 := by
    rw [mass, max_eq_left ha, max_eq_left hd, max_eq_left hc, total]
  apply Prod.ext <;> simp only [project, max_eq_left ha, max_eq_left hd, hm, div_one] <;>
    unfold a d <;> ring

theorem project_continuous : Continuous project := by
  have cm : Continuous mass := by
    unfold mass a d c
    fun_prop
  have cca : Continuous a := by unfold a; fun_prop
  have ccd : Continuous d := by unfold d; fun_prop
  have ca : Continuous (fun z => max (a z) 0 / mass z) :=
    (cca.max continuous_const).div cm (fun z => (mass_pos z).ne')
  have cd : Continuous (fun z => max (d z) 0 / mass z) :=
    (ccd.max continuous_const).div cm (fun z => (mass_pos z).ne')
  exact (cd.sub ca).prodMk (cd.add ca)

/-- The formula extends continuously to scale zero. -/
def squeezeMap (e : ℝ) (z : Plane) : Plane := project z + e • (z - project z)

theorem squeeze_continuous : Continuous (fun p : ℝ × Plane => squeezeMap p.1 p.2) :=
  (project_continuous.comp continuous_snd).add
    (continuous_fst.smul (continuous_snd.sub (project_continuous.comp continuous_snd)))

theorem squeeze_zero (z : Plane) : squeezeMap 0 z = project z := by
  simp [squeezeMap]

private def scaled (e m x : ℝ) : ℝ := max x 0 / m + e * (x - max x 0 / m)
private def factor (e m : ℝ) : ℝ := m⁻¹ + e * (1 - m⁻¹)

private theorem factor_pos {e m : ℝ} (he : 0 < e) (hm : 1 ≤ m) : 0 < factor e m :=
  add_pos_of_pos_of_nonneg (inv_pos.mpr (zero_lt_one.trans_le hm))
    (mul_nonneg he.le (sub_nonneg.mpr (inv_le_one_of_one_le₀ hm)))

private theorem scaled_nonneg {x : ℝ} (e m : ℝ) (hx : 0 ≤ x) :
    scaled e m x = x * factor e m := by
  simp only [scaled, max_eq_left hx, div_eq_mul_inv, factor]
  ring

private theorem scaled_nonpos {x : ℝ} (e m : ℝ) (hx : x ≤ 0) : scaled e m x = e * x := by
  simp only [scaled, max_eq_right hx, zero_div, sub_zero, zero_add]

private theorem scaled_part {e m : ℝ} (he : 0 < e) (hm : 1 ≤ m) (x : ℝ) :
    max (scaled e m x) 0 = max x 0 * factor e m := by
  rcases le_total 0 x with hx | hx
  · rw [scaled_nonneg e m hx, max_eq_left hx,
      max_eq_left (mul_nonneg hx (factor_pos he hm).le)]
  · rw [scaled_nonpos e m hx, max_eq_right hx,
      max_eq_right (mul_nonpos_of_nonneg_of_nonpos he.le hx), zero_mul]

private theorem scaled_zero {e m : ℝ} (he : 0 < e) (hm : 1 ≤ m) (x : ℝ) :
    scaled e m x = 0 ↔ x = 0 := by
  rcases le_total 0 x with hx | hx
  · rw [scaled_nonneg e m hx, mul_eq_zero, or_iff_left (factor_pos he hm).ne']
  · rw [scaled_nonpos e m hx, mul_eq_zero, or_iff_right he.ne']

private theorem squeeze_a (e : ℝ) (z : Plane) :
    a (squeezeMap e z) = scaled e (mass z) (a z) := by
  rw [scaled, ← project_a]
  simp only [squeezeMap, a, Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add,
    Prod.fst_sub, Prod.snd_sub, smul_eq_mul]
  ring

private theorem squeeze_d (e : ℝ) (z : Plane) :
    d (squeezeMap e z) = scaled e (mass z) (d z) := by
  rw [scaled, ← project_d]
  simp only [squeezeMap, d, Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add,
    Prod.fst_sub, Prod.snd_sub, smul_eq_mul]
  ring

private theorem squeeze_c (e : ℝ) (z : Plane) :
    c (squeezeMap e z) = scaled e (mass z) (c z) := by
  rw [scaled, ← project_c]
  simp only [squeezeMap, c, Prod.smul_snd, Prod.snd_add, Prod.snd_sub, smul_eq_mul]
  ring

private theorem mass_squeeze (e : ℝ) (he : 0 < e) (z : Plane) :
    mass (squeezeMap e z) = mass z * factor e (mass z) := by
  rw [mass, squeeze_a, squeeze_d, squeeze_c, scaled_part he (mass_ge z),
    scaled_part he (mass_ge z), scaled_part he (mass_ge z), ← add_mul, ← add_mul]
  rfl

theorem project_squeeze (e : ℝ) (he : 0 < e) (z : Plane) :
    project (squeezeMap e z) = project z := by
  simp only [project, squeeze_a, squeeze_d, scaled_part he (mass_ge z), mass_squeeze e he,
    mul_div_mul_right _ _ (factor_pos he (mass_ge z)).ne']

private theorem squeeze_inverse (e : ℝ) (he : 0 < e) (z : Plane) :
    squeezeMap e⁻¹ (squeezeMap e z) = z := by
  change project (squeezeMap e z) + e⁻¹ • (squeezeMap e z - project (squeezeMap e z)) = z
  rw [project_squeeze e he, squeezeMap, add_sub_cancel_left,
    inv_smul_smul₀ he.ne', add_sub_cancel]

theorem squeezeMap_continuous (e : ℝ) : Continuous (squeezeMap e) :=
  project_continuous.add ((continuous_const (y := e)).smul
    (continuous_id.sub project_continuous))

/-- The positive scale fixes the closed triangle and preserves all
three supporting lines, including the six exterior rays. -/
def squeeze (e : ℝ) (he : 0 < e) : Plane ≃ₜ Plane where
  toFun := squeezeMap e
  invFun := squeezeMap e⁻¹
  left_inv := squeeze_inverse e he
  right_inv z := by simpa only [inv_inv] using squeeze_inverse _ (inv_pos.mpr he) z
  continuous_toFun := squeezeMap_continuous e
  continuous_invFun := squeezeMap_continuous e⁻¹

theorem squeeze_apply (e : ℝ) (he : 0 < e) (z : Plane) :
    squeeze e he z = project z + e • (z - project z) := rfl

theorem squeeze_fixed (e : ℝ) (he : 0 < e) {z : Plane} (h : level true z ≤ 0) :
    squeeze e he z = z := by
  rw [squeeze_apply, project_fixed h, sub_self, smul_zero, add_zero]

theorem squeeze_axis (e : ℝ) (he : 0 < e) (z : Plane) :
    ((squeeze e he z).2 = (squeeze e he z).1 ↔ z.2 = z.1) ∧
    ((squeeze e he z).2 = -(squeeze e he z).1 ↔ z.2 = -z.1) ∧
    ((squeeze e he z).2 = 1 ↔ z.2 = 1) := by
  have up (x : Plane) : x.2 = x.1 ↔ a x = 0 := by
    rw [a, div_eq_zero_iff, or_iff_left two_ne_zero, sub_eq_zero]
  have down (x : Plane) : x.2 = -x.1 ↔ d x = 0 := by
    rw [d, div_eq_zero_iff, or_iff_left two_ne_zero, add_eq_zero_iff_eq_neg]
  have middle (x : Plane) : x.2 = 1 ↔ c x = 0 := by
    rw [c, sub_eq_zero, eq_comm]
  rw [up, up, down, down, middle, middle]
  change (a (squeezeMap e z) = 0 ↔ a z = 0) ∧ (d (squeezeMap e z) = 0 ↔ d z = 0) ∧
    (c (squeezeMap e z) = 0 ↔ c z = 0)
  simp only [squeeze_a, squeeze_d, squeeze_c, scaled_zero he (mass_ge z), and_self]

end
end Db666.R3.Template

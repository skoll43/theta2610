import R3Extensions

/-!
# A square model for the half-annulus

On a horizontal slice of the square the angular coordinate is the first
coordinate. The second coordinate parametrizes the radius in the taxicab
norm. Positive inner radius gives a unique angle even on the lower boundary.
-/

open Set Real

namespace Db666.R3.Strip

open D2Plane

def cap (z : Plane) : ℝ := |z.1| + |z.2|

def gauge (r R : ℝ) (z : Plane) : ℝ := max (-z.2) (max (cap z - R) (r - cap z))

private theorem max_boundary (a b c : ℝ) :
    max a b = c ↔ a ≤ c ∧ b ≤ c ∧ (a = c ∨ b = c) := by
  rw [max_eq_iff]
  grind

private theorem rim_iff (u w : ℝ) :
    (u, w) ∈ rim ↔ |u| ≤ 1 ∧ (-1 ≤ w ∧ w ≤ 1) ∧ (|u| = 1 ∨ w = 1 ∨ w = -1) := by
  rw [rim, Metric.mem_sphere, dist_zero_right, Prod.norm_def, norm_eq_abs, norm_eq_abs,
    max_boundary, abs_le (a := w), abs_eq (a := w) zero_le_one]

private theorem gauge_iff (r R : ℝ) (z : Plane) :
    gauge r R z = 0 ↔ 0 ≤ z.2 ∧ r ≤ cap z ∧ cap z ≤ R ∧
      (z.2 = 0 ∨ cap z = R ∨ cap z = r) := by
  rw [gauge, max_boundary, max_le_iff, max_boundary]
  grind

private noncomputable def radius (r R w : ℝ) : ℝ := (w+1) * (R-r) / 2 + r

private noncomputable def point (r R : ℝ) (z : Plane) : Plane :=
  (z.1 * radius r R z.2, (1 - |z.1|) * radius r R z.2)

private noncomputable def square (r R : ℝ) (z : Plane) : Plane :=
  (z.1 / cap z, 2 * (cap z - r) / (R-r) - 1)

variable {r R : ℝ}

private theorem radius_bounds (h : r < R) {w : ℝ} (hw : -1 ≤ w ∧ w ≤ 1) :
    r ≤ radius r R w ∧ radius r R w ≤ R := by
  unfold radius
  constructor
  · linarith [mul_nonneg (show 0 ≤ w+1 by linarith) (sub_nonneg.mpr h.le)]
  · linarith [mul_nonneg (sub_nonneg.mpr hw.2) (sub_nonneg.mpr h.le)]

private theorem point_properties (hr : 0 < r) (h : r < R) {z : Plane} (hz : z ∈ rim) :
    cap (point r R z) = radius r R z.2 ∧ gauge r R (point r R z) = 0 := by
  obtain ⟨hu, hw, edge⟩ := (rim_iff z.1 z.2).mp hz
  obtain ⟨low, high⟩ := radius_bounds h hw
  have pos := hr.trans_le low
  have top : 0 ≤ (point r R z).2 := mul_nonneg (sub_nonneg.mpr hu) pos.le
  have eq : cap (point r R z) = radius r R z.2 := by
    rw [cap, abs_of_nonneg top]
    dsimp only [point]
    rw [abs_mul, abs_of_pos pos]
    ring
  refine ⟨eq, (gauge_iff ..).mpr ⟨top, ?_⟩⟩
  rw [eq]
  refine ⟨low, high, ?_⟩
  rcases edge with first | upper | lower
  · exact .inl (by simp [point, first])
  · exact .inr (.inl (by rw [radius, upper]; ring))
  · exact .inr (.inr (by simp [radius, lower]))

private theorem square_point (hr : 0 < r) (h : r < R) {z : Plane} (hz : z ∈ rim) :
    square r R (point r R z) = z := by
  have hw := ((rim_iff z.1 z.2).mp hz).2.1
  have pos := hr.trans_le (radius_bounds h hw).1
  rw [square, (point_properties hr h hz).1]
  apply Prod.ext
  · exact mul_div_cancel_right₀ _ pos.ne'
  · dsimp only [radius]
    field_simp [(sub_pos.mpr h).ne']
    ring

private theorem square_properties (hr : 0 < r) (h : r < R) {z : Plane}
    (hz : gauge r R z = 0) :
    square r R z ∈ rim ∧ point r R (square r R z) = z := by
  obtain ⟨top, low, high, edge⟩ := (gauge_iff ..).mp hz
  have pos := hr.trans_le low
  have gap := sub_pos.mpr h
  have length : cap z = |z.1| + z.2 := by rw [cap, abs_of_nonneg top]
  have angle : |z.1 / cap z| = |z.1| / cap z := by rw [abs_div, abs_of_pos pos]
  have rad : radius r R (2 * (cap z - r) / (R-r) - 1) = cap z := by
    rw [radius, sub_add_cancel, div_mul_cancel₀ _ gap.ne']
    ring
  constructor
  · rw [square, rim_iff, angle]
    refine ⟨(div_le_iff₀ pos).mpr (by linarith), ⟨?_, ?_⟩, ?_⟩
    · linarith [div_nonneg (show 0 ≤ 2 * (cap z - r) by linarith) gap.le]
    · have upper : 2 * (cap z - r) / (R-r) ≤ 2 := (div_le_iff₀ gap).mpr (by linarith)
      linarith
    · rcases edge with bottom | outer | inner
      · exact .inl ((div_eq_iff pos.ne').mpr (by linarith))
      · refine .inr (.inl ?_)
        rw [outer, mul_div_cancel_right₀ _ gap.ne']
        norm_num
      · exact .inr (.inr (by simp [inner]))
  · dsimp only [point, square]
    rw [rad, angle, div_mul_cancel₀ _ pos.ne', sub_mul, one_mul, div_mul_cancel₀ _ pos.ne']
    exact Prod.ext rfl (show cap z - |z.1| = z.2 by linarith)

theorem circle (hr : 0 < r) (h : r < R) :
    Nonempty (UnitAddCircle ≃ₜ ↥{z : Plane | gauge r R z = 0}) := by
  let f : ↥rim → ↥{z : Plane | gauge r R z = 0} :=
    fun z => ⟨point r R z.val, (point_properties hr h z.property).2⟩
  let eq : ↥rim ≃ ↥{z : Plane | gauge r R z = 0} :=
    { toFun := f
      invFun := fun z => ⟨square r R z.val, (square_properties hr h z.property).1⟩
      left_inv := fun z => Subtype.ext (square_point hr h z.property)
      right_inv := fun z => Subtype.ext (square_properties hr h z.property).2 }
  have ct : Continuous (point r R) := by unfold point radius; fun_prop
  have c : Continuous eq := (ct.comp continuous_subtype_val).subtype_mk _
  obtain ⟨e⟩ := rim_circle
  exact ⟨e.trans c.homeoOfEquivCompactToT2⟩

end Db666.R3.Strip

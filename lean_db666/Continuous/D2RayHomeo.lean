import D2FiniteImage

/-!
# Ambient expansion along rays

A bounded positive multiplier can be discontinuous at the center.
The displacement still tends to zero there. Along any ray, strict
increase gives injectivity and the distance to the center takes every
nonnegative value. Expansion keeps preimages of bounded sets bounded.
-/

open Set Filter Topology

namespace Db666.D2Geometry

open D2Plane

noncomputable def push (p : Plane) (s : Plane → ℝ) (x : Plane) : Plane :=
  p + s x • (x - p)

variable {p : Plane} {s : Plane → ℝ}

@[simp] theorem push_center (p : Plane) (s : Plane → ℝ) : push p s p = p := by
  simp [push]

theorem push_dist (hs : ∀ x, 1 ≤ s x) (x : Plane) :
    dist (push p s x) p = s x * dist x p := by
  rw [dist_eq_norm, push, add_sub_cancel_left, norm_smul,
    Real.norm_of_nonneg (zero_le_one.trans (hs x)), dist_eq_norm]

theorem push_expands (hs : ∀ x, 1 ≤ s x) (x : Plane) :
    dist x p ≤ dist (push p s x) p := by
  rw [push_dist hs]
  exact le_mul_of_one_le_left dist_nonneg (hs x)

theorem push_continuous (hs : ∀ x, 1 ≤ s x) (bound : ∃ M : ℝ, ∀ x, s x ≤ M)
    (cont : ∀ x, x ≠ p → ContinuousAt s x) : Continuous (push p s) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  by_cases hx : x = p
  · subst x
    obtain ⟨M, upper⟩ := bound
    have pos : 0 < M := zero_lt_one.trans_le ((hs p).trans (upper p))
    refine Metric.continuousAt_iff.mpr fun ε hε => ⟨ε / M, div_pos hε pos, ?_⟩
    intro y hy
    rw [push_center, push_dist hs]
    exact (mul_le_mul_of_nonneg_right (upper y) dist_nonneg).trans_lt
      ((lt_div_iff₀' pos).mp hy)
  · exact continuousAt_const.add
      ((cont x hx).smul (continuousAt_id.sub continuousAt_const))

theorem push_injective (hs : ∀ x, 1 ≤ s x)
    (strict : ∀ x, x ≠ p →
      StrictMonoOn (fun t : ℝ => t * s (p + t • (x - p))) (Ioi 0)) :
    Function.Injective (push p s) := by
  intro x y eq
  have pos (z : Plane) : 0 < s z := zero_lt_one.trans_le (hs z)
  have same : s x • (x - p) = s y • (y - p) := add_left_cancel eq
  let a := s x / s y
  have ray : p + a • (x - p) = y := by
    rw [show a = (s y)⁻¹ * s x from div_eq_inv_mul .., mul_smul, same,
      inv_smul_smul₀ (pos y).ne', add_sub_cancel]
  by_cases hx : x = p
  · simpa [hx] using ray
  have one : a = 1 := by
    apply (strict x hx).injOn (show a ∈ Ioi 0 from div_pos (pos x) (pos y))
      (show (1 : ℝ) ∈ Ioi 0 from (zero_lt_one : (0 : ℝ) < 1))
    simp only [ray, one_smul, add_sub_cancel, one_mul]
    exact div_mul_cancel₀ _ (pos y).ne'
  rwa [one, one_smul, add_sub_cancel] at ray

theorem push_surjective (hs : ∀ x, 1 ≤ s x) (hc : Continuous (push p s)) :
    Function.Surjective (push p s) := by
  intro x
  by_cases hx : x = p
  · exact ⟨p, (push_center p s).trans hx.symm⟩
  let ray (t : ℝ) : Plane := p + t • (x - p)
  have ray_cont : Continuous ray := continuous_const.add (continuous_id.smul continuous_const)
  have rad := (hc.comp ray_cont).dist (continuous_const (y := p))
  have ends : dist x p ∈ Icc (dist (push p s (ray 0)) p) (dist (push p s (ray 1)) p) := by
    simpa only [mem_Icc, ray, zero_smul, add_zero, push_center, dist_self, one_smul, add_sub_cancel]
      using And.intro (dist_nonneg (x := x) (y := p)) (push_expands (p := p) hs x)
  obtain ⟨t, ht, eq⟩ := intermediate_value_Icc zero_le_one rad.continuousOn ends
  change dist (push p s (ray t)) p = dist x p at eq
  have amount : s (ray t) * t = 1 := by
    apply mul_right_cancel₀ (dist_ne_zero.mpr hx)
    rw [one_mul, mul_assoc]
    rw [push_dist hs, dist_eq_norm (ray t), show ray t - p = t • (x - p) from
      add_sub_cancel_left .., norm_smul, Real.norm_of_nonneg ht.1, ← dist_eq_norm] at eq
    exact eq
  refine ⟨ray t, ?_⟩
  rw [push, show ray t - p = t • (x - p) from add_sub_cancel_left ..,
    smul_smul, amount, one_smul, add_sub_cancel]

/-- Inside each open ball, the image of a closed set agrees with the image
of its compact truncation to the corresponding closed ball. -/
theorem push_closed (hs : ∀ x, 1 ≤ s x) (hc : Continuous (push p s)) :
    IsClosedMap (push p s) := by
  intro C hC
  apply closure_subset_iff_isClosed.mp
  intro y hy
  let R := dist y p + 1
  have inside : y ∈ Metric.ball p R := Metric.mem_ball.mpr (lt_add_one _)
  have sub : Metric.ball p R ∩ (push p s '' C) ⊆
      push p s '' (C ∩ Metric.closedBall p R) := by
    rintro _ ⟨hz, z, hCz, rfl⟩
    exact ⟨z, ⟨hCz, Metric.mem_closedBall.mpr
      ((push_expands hs z).trans (Metric.mem_ball.mp hz).le)⟩, rfl⟩
  have closed := (((isCompact_closedBall p R).inter_left hC).image hc).isClosed
  exact image_mono inter_subset_left
    (closure_minimal sub closed (Metric.isOpen_ball.inter_closure ⟨inside, hy⟩))

theorem push_homeo (hs : ∀ x, 1 ≤ s x) (bound : ∃ M : ℝ, ∀ x, s x ≤ M)
    (cont : ∀ x, x ≠ p → ContinuousAt s x)
    (strict : ∀ x, x ≠ p → StrictMonoOn (fun t : ℝ => t * s (p + t • (x - p))) (Ioi 0)) :
    ∃ H : Plane ≃ₜ Plane, ∀ x, H x = push p s x := by
  have hc := push_continuous hs bound cont
  let e := Equiv.ofBijective (push p s) ⟨push_injective hs strict, push_surjective hs hc⟩
  exact ⟨e.toHomeomorphOfContinuousClosed hc (push_closed hs hc), fun _ => rfl⟩

end Db666.D2Geometry

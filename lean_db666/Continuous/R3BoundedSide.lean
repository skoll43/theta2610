import D2Inversion

/-!
# Detecting the bounded side by a continuous defining function

If the zero set is the unit rim and the nonpositive set is compact,
a ray from an exterior point reaches positive values without crossing
zero. A single negative witness then determines the entire open disk.
-/

open Set

namespace Db666.R3

open D2Plane

theorem bounded_negative {g : Plane → ℝ} (ct : Continuous g)
    (rim : ∀ z, g z = 0 ↔ ‖z‖ = 1) (bound : IsCompact {z | g z ≤ 0})
    {x : Plane} (hx : g x < 0) : ‖x‖ < 1 := by
  by_contra! le
  have big := le.lt_of_ne fun eq => hx.ne ((rim _).mpr eq.symm)
  obtain ⟨M,hM⟩ := bound.isBounded.exists_norm_le
  have xm := hM x hx.le
  have m : 1 ≤ M+1 := by linarith
  have ray (a : ℝ) (ha : 1 ≤ a) : a < ‖a • x‖ := by
    have pos := zero_lt_one.trans_le ha
    rw [norm_smul, Real.norm_of_nonneg pos.le]
    exact lt_mul_of_one_lt_right pos big
  have finish : 0 < g ((M+1) • x) := lt_of_not_ge fun h =>
    (ray _ m).not_ge ((hM _ h).trans (by linarith))
  have line : Continuous (fun t : ℝ => g (t • x)) :=
    ct.comp (continuous_id.smul continuous_const)
  obtain ⟨a,ha,eq⟩ := intermediate_value_Icc m line.continuousOn
    (show 0 ∈ Icc (g ((1 : ℝ) • x)) (g ((M+1) • x)) from ⟨by simpa using hx.le,finish.le⟩)
  exact (ha.1.trans_lt (ray a ha.1)).ne' ((rim _).mp eq)

theorem bounded_side {g : Plane → ℝ} (ct : Continuous g)
    (rim : ∀ z, g z = 0 ↔ ‖z‖ = 1) (bound : IsCompact {z | g z ≤ 0})
    (w : ∃ z, g z < 0) (x : Plane) : g x < 0 ↔ ‖x‖ < 1 := by
  refine ⟨bounded_negative ct rim bound,fun h => lt_of_not_ge fun nonneg => ?_⟩
  obtain ⟨z,hz⟩ := w
  obtain ⟨y,hy,zero⟩ := (convex_ball (0 : Plane) 1).isPreconnected.intermediate_value
    (mem_ball_zero_iff.mpr (bounded_negative ct rim bound hz))
    (mem_ball_zero_iff.mpr h) ct.continuousOn ⟨hz.le,nonneg⟩
  exact (mem_ball_zero_iff.mp hy).ne ((rim _).mp zero)

end Db666.R3

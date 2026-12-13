import R3Wedge
import R3HalfSide

/-!
# Localizing a homeomorphism that fixes a pair of rays

Flatten the two rays into a line. The given witness determines the
preserved side near the origin. The two half-plane extensions then have
disjoint open supports and together reproduce the original germ.
-/

open Set Filter Topology

namespace Db666.R3

open D2Plane D2Geometry

def UpperPatch : Prop :=
  ∀ (H : Plane ≃ₜ Plane), H 0 = 0 →
    (∀ᶠ z in 𝓝 (0 : Plane), z.2 = 0 → H z = z) →
    (∀ᶠ z in 𝓝 (0 : Plane), (0 < (H z).2 ↔ 0 < z.2) ∧ ((H z).2 = 0 ↔ z.2 = 0)) →
    ∀ V : Set Plane, V ∈ 𝓝 (0 : Plane) →
      ∃ F : Plane ≃ₜ Plane, (∀ z, z ∉ V → F z = z) ∧
        (∀ z, z.2 ≤ 0 → F z = z) ∧ ∀ᶠ z in 𝓝 (0 : Plane), 0 ≤ z.2 → F z = H z

private theorem lower_patch (upper : UpperPatch) (H : Plane ≃ₜ Plane) (zero : H 0 = 0)
    (base : ∀ᶠ z in 𝓝 (0 : Plane), z.2 = 0 → H z = z)
    (pres : ∀ᶠ z in 𝓝 (0 : Plane), (0 < (H z).2 ↔ 0 < z.2) ∧ ((H z).2 = 0 ↔ z.2 = 0))
    (V : Set Plane) (nb : V ∈ 𝓝 (0 : Plane)) :
    ∃ G : Plane ≃ₜ Plane, (∀ z, z ∉ V → G z = z) ∧
      (∀ z, 0 ≤ z.2 → G z = z) ∧ ∀ᶠ z in 𝓝 (0 : Plane), z.2 ≤ 0 → G z = H z := by
  let K := M.trans (H.trans M)
  have m0 : M 0 = 0 := by simp [M_apply]
  have tend : Tendsto M (𝓝 (0 : Plane)) (𝓝 (0 : Plane)) := by
    simpa only [m0] using M.continuous.tendsto 0
  have k0 : K 0 = 0 := by simp [K, zero, m0]
  have kb : ∀ᶠ z in 𝓝 (0 : Plane), z.2 = 0 → K z = z := by
    filter_upwards [tend.eventually base] with z fix hz
    change M (H (M z)) = z
    rw [fix (by simp [M_apply, hz]), M_involutive]
  have ks : ∀ᶠ z in 𝓝 (0 : Plane),
      (0 < (K z).2 ↔ 0 < z.2) ∧ ((K z).2 = 0 ↔ z.2 = 0) := by
    filter_upwards [tend.eventually pres] with z side
    change (0 < -(H (M z)).2 ↔ 0 < z.2) ∧ (-(H (M z)).2 = 0 ↔ z.2 = 0)
    change (0 < (H (M z)).2 ↔ 0 < -z.2) ∧ ((H (M z)).2 = 0 ↔ -z.2 = 0) at side
    grind
  obtain ⟨F, outside, bottom, near⟩ := upper K k0 kb ks (M ⁻¹' V) (tend nb)
  refine ⟨M.trans (F.trans M), ?_, ?_, ?_⟩
  · intro z hz
    change M (F (M z)) = z
    rw [outside _ (by simpa only [mem_preimage, M_involutive] using hz), M_involutive]
  · intro z hz
    change M (F (M z)) = z
    rw [bottom _ (neg_nonpos.mpr hz), M_involutive]
  · filter_upwards [tend.eventually near] with z matchAt hz
    change M (F (M z)) = H z
    rw [matchAt (neg_nonneg.mpr hz)]
    simp only [K, Homeomorph.trans_apply, M_involutive]

private theorem both_sides_patch (upper : UpperPatch) (H : Plane ≃ₜ Plane) (zero : H 0 = 0)
    (base : ∀ᶠ z in 𝓝 (0 : Plane), z.2 = 0 → H z = z)
    (pres : ∀ᶠ z in 𝓝 (0 : Plane), (0 < (H z).2 ↔ 0 < z.2) ∧ ((H z).2 = 0 ↔ z.2 = 0))
    (V : Set Plane) (nb : V ∈ 𝓝 (0 : Plane)) :
    ∃ W : Plane ≃ₜ Plane, (∀ z, z ∉ V → W z = z) ∧
      (∀ z, z.2 = 0 → W z = z) ∧ W =ᶠ[𝓝 (0 : Plane)] H := by
  obtain ⟨F, fOut, fFix, fNear⟩ := upper H zero base pres V nb
  obtain ⟨G, gOut, gFix, gNear⟩ := lower_patch upper H zero base pres V nb
  refine ⟨F.trans G, ?_, ?_, ?_⟩
  · intro z hz
    rw [Homeomorph.trans_apply, fOut _ hz, gOut _ hz]
  · intro z hz
    rw [Homeomorph.trans_apply, fFix _ hz.le, gFix _ hz.ge]
  · filter_upwards [fNear, gNear, pres] with z f g side
    rw [Homeomorph.trans_apply]
    rcases le_or_gt z.2 0 with down | up
    · rw [fFix _ down, g down]
    · rw [f up.le, gFix _ (side.1.mpr up).le]

private theorem wedge_tends : Tendsto wedge (𝓝 (0 : Plane)) (𝓝 (0 : Plane)) := by
  simpa only [wedge_zero] using wedge.continuous.tendsto 0

private theorem flattened_side (H : Plane ≃ₜ Plane) (zero : H 0 = 0)
    (hor : ∀ᶠ s : ℝ in 𝓝[≥] 0, H (s,0) = (s,0))
    (vert : ∀ᶠ s : ℝ in 𝓝[≥] 0, H (0,s) = (0,s))
    (w : ∀ᶠ s : ℝ in 𝓝[<] 0, (H (s,0)).1 < 0 ∨ (H (s,0)).2 < 0) :
    ∀ᶠ z in 𝓝 (0 : Plane), (0 < (wedge (H (wedge.symm z))).2 ↔ 0 < z.2) ∧
      ((wedge (H (wedge.symm z))).2 = 0 ↔ z.2 = 0) :=
  half_side (wedge.symm.trans (H.trans wedge))
    (by simp only [Homeomorph.trans_apply, wedge_symm_zero, zero, wedge_zero])
    (wedge_germ H zero hor vert) (wedge_witness H zero w)

theorem wedge_preserves (H : Plane ≃ₜ Plane) (zero : H 0 = 0)
    (hor : ∀ᶠ s : ℝ in 𝓝[≥] 0, H (s,0) = (s,0))
    (vert : ∀ᶠ s : ℝ in 𝓝[≥] 0, H (0,s) = (0,s))
    (w : ∀ᶠ s : ℝ in 𝓝[<] 0, (H (s,0)).1 < 0 ∨ (H (s,0)).2 < 0) :
    ∀ᶠ z in 𝓝 (0 : Plane), (0 ≤ (H z).1 ∧ 0 ≤ (H z).2 ↔ 0 ≤ z.1 ∧ 0 ≤ z.2) := by
  filter_upwards [wedge_tends.eventually (flattened_side H zero hor vert w)] with z hz
  simpa only [Homeomorph.symm_apply_apply, wedge_pos, not_or, not_lt] using not_congr hz.1

theorem wedge_patch (upper : UpperPatch) (H : Plane ≃ₜ Plane) (zero : H 0 = 0)
    (hor : ∀ᶠ s : ℝ in 𝓝[≥] 0, H (s,0) = (s,0))
    (vert : ∀ᶠ s : ℝ in 𝓝[≥] 0, H (0,s) = (0,s))
    (w : ∀ᶠ s : ℝ in 𝓝[<] 0, (H (s,0)).1 < 0 ∨ (H (s,0)).2 < 0)
    (V : Set Plane) (nb : V ∈ 𝓝 (0 : Plane)) :
    ∃ F : Plane ≃ₜ Plane, (∀ z, z ∉ V → F z = z) ∧
      (∀ s : ℝ, 0 ≤ s → F (s,0) = (s,0) ∧ F (0,s) = (0,s)) ∧ F =ᶠ[𝓝 (0 : Plane)] H := by
  let K := wedge.symm.trans (H.trans wedge)
  have k0 : K 0 = 0 := by
    simp only [K, Homeomorph.trans_apply, wedge_symm_zero, zero, wedge_zero]
  have back : Tendsto wedge.symm (𝓝 (0 : Plane)) (𝓝 (0 : Plane)) := by
    simpa only [wedge_symm_zero] using wedge.symm.continuous.tendsto 0
  obtain ⟨W, outside, base, same⟩ := both_sides_patch upper K k0 (wedge_germ H zero hor vert)
    (flattened_side H zero hor vert w) (wedge.symm ⁻¹' V) (back nb)
  let F := wedge.trans (W.trans wedge.symm)
  have fix (z : Plane) (onAxis : (wedge z).2 = 0) : F z = z := by
    change wedge.symm (W (wedge z)) = z
    rw [base _ onAxis, Homeomorph.symm_apply_apply]
  refine ⟨F, ?_, ?_, ?_⟩
  · intro z hz
    change wedge.symm (W (wedge z)) = z
    rw [outside _ (by simpa only [mem_preimage, Homeomorph.symm_apply_apply] using hz),
      Homeomorph.symm_apply_apply]
  · intro s hs
    exact ⟨fix _ ((wedge_base _).mpr (.inl ⟨hs,rfl⟩)),
      fix _ ((wedge_base _).mpr (.inr ⟨rfl,hs⟩))⟩
  · filter_upwards [wedge_tends.eventually same] with z eq
    change wedge.symm (W (wedge z)) = H z
    rw [eq]
    simp only [K, Homeomorph.trans_apply, Homeomorph.symm_apply_apply]

end Db666.R3

import D2Rectangle
import D2Collar

/-!
# Radial branches in the straightened path chart

At an interior point of the horizontal segment an outgoing ray must have
nonzero vertical component. At an endpoint a horizontal continuation away
from the segment is also allowed. The two branches may use different rays
and speeds. Only continuity at the contact is needed to avoid the cap at 1.
-/

open Set Filter Topology
open scoped unitInterval

namespace Db666.D2Geometry

open Db666.D2Plane

def OffSegment (x dx dy : ℝ) : Prop :=
  dy ≠ 0 ∨ (x = 1 ∧ 0 < dx) ∨ (x = -1 ∧ dx < 0)

/-- A branch is required only on a side where there is parameter space. -/
def RadialBranch {α : Type} [Preorder α] (g : α → Sphere) (t : α) (x : ℝ) : Prop :=
  (∃ b, t < b) → ∃ w, t < w ∧ ∃ (dx dy : ℝ) (scale : α → ℝ),
    OffSegment x dx dy ∧ scale t = 0 ∧ StrictMonoOn scale (Icc t w) ∧
    ∀ z ∈ Icc t w, g z = ((x + scale z * dx, scale z * dy) : Plane)

def Radial (g : I → Sphere) (t : I) : Prop :=
  ContinuousAt g t ∧ ∃ x ∈ Icc (-1 : ℝ) 1, g t = ((x, (0 : ℝ)) : Plane) ∧
    RadialBranch g t x ∧ RadialBranch (α := Iᵒᵈ) g t x

theorem Radial.height_zero {g : I → Sphere} {t : I} (h : Radial g t) :
    height (g t) = 0 := by
  obtain ⟨_, x, hx, hgt, _⟩ := h
  exact (height_eq_zero _).mpr ⟨x, hx, hgt⟩

/-- Before capping, the distance to the segment increases strictly on the
entire ray. A horizontal contribution is either nonpositive or has already
passed an endpoint, in which case it increases strictly from there on. -/
theorem ray_growth {x dx dy a b : ℝ} (hx : x ∈ Icc (-1 : ℝ) 1)
    (hd : OffSegment x dx dy) (ha : 0 ≤ a) (hab : a < b) :
    max (|x + a * dx| - 1) |a * dy| < max (|x + b * dx| - 1) |b * dy| := by
  have hb := ha.trans_lt hab
  have hp : 0 < max (|x + b * dx| - 1) |b * dy| := by
    rcases hd with h | ⟨rfl, h⟩ | ⟨rfl, h⟩
    · exact lt_max_of_lt_right (abs_pos.mpr (mul_ne_zero hb.ne' h))
    · apply lt_max_of_lt_left
      linarith [le_abs_self (1 + b * dx), mul_pos hb h]
    · apply lt_max_of_lt_left
      linarith [neg_le_abs (-1 + b * dx), mul_neg_of_pos_of_neg hb h]
  refine max_lt_iff.mpr ⟨?_, ?_⟩
  · by_cases inside : |x + a * dx| ≤ 1
    · exact (sub_nonpos.mpr inside).trans_lt hp
    apply lt_max_of_lt_left
    apply sub_lt_sub_right
    rcases lt_abs.mp (lt_of_not_ge inside) with right | left
    · have hdpos : 0 < dx := by
        by_contra! hn
        linarith [hx.2, mul_nonpos_of_nonneg_of_nonpos ha hn]
      rw [abs_of_pos (zero_lt_one.trans right)]
      exact (add_lt_add_right (mul_lt_mul_of_pos_right hab hdpos) x).trans_le (le_abs_self _)
    · have hdneg : dx < 0 := by
        by_contra! hn
        linarith [hx.1, mul_nonneg ha hn]
      rw [abs_of_neg (by linarith : x + a * dx < 0)]
      exact (neg_lt_neg (add_lt_add_right (mul_lt_mul_of_neg_right hab hdneg) x)).trans_le
        (neg_le_abs _)
  · by_cases h : dy = 0
    · simpa [h] using hp
    apply lt_max_of_lt_right
    rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_pos hb]
    exact mul_lt_mul_of_pos_right hab (abs_pos.mpr h)

private theorem branch_rise {α : Type} [TopologicalSpace α] [LinearOrder α] [OrderTopology α]
    {g : α → Sphere} {t : α} {x : ℝ} (hx : x ∈ Icc (-1 : ℝ) 1)
    (hg : ContinuousAt g t) (hz : height (g t) = 0) (h : RadialBranch g t x) :
    Rising (height ∘ g) t := by
  intro b hb
  obtain ⟨u, hu, dx, dy, scale, hd, hzero, hmono, hcoords⟩ := h ⟨b, hb⟩
  have small : ∀ᶠ z in 𝓝 t, height (g z) < 1 :=
    (height_continuous.continuousAt.comp hg).eventually_lt continuousAt_const
      (show height (g t) < 1 by rw [hz]; exact zero_lt_one)
  obtain ⟨v, hv, hs⟩ := exists_Ico_subset_of_mem_nhds
    (s := {z | height (g z) < 1}) small ⟨b, hb⟩
  refine ⟨min b (min u v), ⟨lt_min hb (lt_min hu hv), min_le_left ..⟩, ?_⟩
  intro p hp q hq hpq
  have hqu : q ∈ Icc t u := ⟨hq.1, (hq.2.trans (min_le_right ..)).trans (min_le_left ..)⟩
  have hpu : p ∈ Icc t u := ⟨hp.1, hpq.le.trans hqu.2⟩
  have hqv : q ≤ v := (hq.2.trans (min_le_right ..)).trans (min_le_right ..)
  have cap : height (g p) < 1 := hs ⟨hp.1, hpq.trans_le hqv⟩
  have hscale : 0 ≤ scale p := hzero ▸ hmono.monotoneOn (left_mem_Icc.mpr hu.le) hpu hp.1
  rw [Function.comp_apply, Function.comp_apply, hcoords q hqu, height_coe]
  apply lt_min cap
  rw [hcoords p hpu, height_coe]
  exact lt_of_le_of_lt (min_le_right _ _)
    (ray_growth hx hd hscale (hmono hpu hqu hpq))

theorem radial_rise {g : I → Sphere} {t : I} (h : Radial g t) :
    LocalRise (height ∘ g) t := by
  have hz := h.height_zero
  obtain ⟨hg, x, hx, _, hr, hl⟩ := h
  exact ⟨branch_rise hx hg hz hr, branch_rise (α := Iᵒᵈ) hx hg hz hl⟩

end Db666.D2Geometry

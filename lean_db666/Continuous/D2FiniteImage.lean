import D2Word
import D2Polyline

/-!
A word of affine moves and hinges preserves the straight pieces of a
polyline when both endpoints of every block pass all the half-plane
tests. Agreement at the finitely many block ends then certifies agreement
with a prescribed affine parametrization on the whole interval.
-/

open Set
open scoped unitInterval

namespace Db666.D2Geometry

open D2Plane

variable {f g : I → Plane} {a b : I}

theorem LinearOn.slope (h : LinearOn f a b) (hab : a < b) {z t : I}
    (hz : z ∈ Icc a b) (ht : t ∈ Icc a b) :
    f z = f t + (((z : ℝ) - t) / ((b : ℝ) - a)) • (f b - f a) := by
  obtain ⟨p, v, eq⟩ := h
  rw [eq z hz, eq t ht, eq b (right_mem_Icc.mpr hab.le), eq a (left_mem_Icc.mpr hab.le)]
  have den : (b : ℝ) - a ≠ 0 := (sub_pos.mpr (show (a : ℝ) < b from hab)).ne'
  apply Prod.ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
    Prod.fst_sub, Prod.snd_sub, smul_eq_mul] <;> field_simp <;> ring

theorem LinearOn.blend_eq (h : LinearOn f a b) (hab : a < b) {z : I}
    (hz : z ∈ Icc a b) :
    f z = blend (f a) (f b) (((z : ℝ) - a) / ((b : ℝ) - a)) := by
  rw [h.slope hab hz (left_mem_Icc.mpr hab.le)]
  apply Prod.ext <;> simp [blend] <;> ring

private theorem ratio_mem {z : I} (hab : a < b) (hz : z ∈ Icc a b) :
    ((z : ℝ) - a) / ((b : ℝ) - a) ∈ Icc (0 : ℝ) 1 := by
  have pos : 0 < (b : ℝ) - a := sub_pos.mpr hab
  exact ⟨div_nonneg (sub_nonneg.mpr hz.1) pos.le,
    (div_le_one pos).mpr (sub_le_sub hz.2 le_rfl)⟩

/-- The image of one safe block is affine in the original parameter.
Degenerate blocks require no division by their length. -/
theorem LinearOn.image (h : LinearOn f a b) (W : Word) (safe : W.Safe (f a) (f b)) :
    LinearOn (W.eval ∘ f) a b := by
  by_cases hab : a < b
  · let v := ((b : ℝ) - a)⁻¹ • (W.eval (f b) - W.eval (f a))
    refine ⟨W.eval (f a) - (a : ℝ) • v, v, fun z hz => ?_⟩
    rw [Function.comp_apply, h.blend_eq hab hz, W.blend_eval safe (ratio_mem hab hz)]
    apply Prod.ext <;> simp [blend, v, div_eq_mul_inv] <;> ring
  · refine ⟨W.eval (f a), 0, fun z hz => ?_⟩
    have eq := le_antisymm (hz.2.trans (le_of_not_gt hab)) hz.1
    simp [eq]

namespace Polyline

def Safe (D : Polyline f) (W : Word) : Prop :=
  ∀ b ∈ D.blocks, W.Safe (f b.1) (f b.2)

def image (D : Polyline f) (W : Word) (h : D.Safe W) : Polyline (W.eval ∘ f) where
  blocks := D.blocks
  cover := D.cover
  linear := fun b hb => (D.linear b hb).image W (h b hb)

theorem nodes (D : Polyline f) (hg : LinearOn g 0 1)
    (test : ∀ b ∈ D.blocks, f b.1 = g b.1 ∧ f b.2 = g b.2) : f = g := by
  funext z
  obtain ⟨u, hu, hz⟩ := D.cover z
  obtain ⟨left, right⟩ := test u hu
  rcases (hz.1.trans hz.2).eq_or_lt with eq | lt
  · have same := le_antisymm (hz.2.trans eq.ge) hz.1
    exact same.symm ▸ left
  have sub : LinearOn g u.1 u.2 := by
    obtain ⟨p, v, line⟩ := hg
    exact ⟨p, v, fun t _ => line t ⟨unitInterval.nonneg', unitInterval.le_one'⟩⟩
  rw [(D.linear u hu).blend_eq lt hz, sub.blend_eq lt hz, left, right]

/-- Test a proposed straightening using the original blocks alone. -/
theorem image_nodes (D : Polyline f) (W : Word) (h : D.Safe W) (hg : LinearOn g 0 1)
    (test : ∀ b ∈ D.blocks, W.eval (f b.1) = g b.1 ∧ W.eval (f b.2) = g b.2) :
    W.eval ∘ f = g :=
  (D.image W h).nodes hg test

end Polyline
end Db666.D2Geometry

import D2RadialCuts

/-!
# Replacing the two ends of a gap by radii

Both end segments are parametrized from their marked centre towards
the corresponding cut point. Thus the right segment has decreasing
radial parameter as the original edge parameter increases.
-/

open Set
open scoped unitInterval

namespace Db666.D2Geometry.ArcSystem.RadialCut

open D2Plane

noncomputable section

private def chord (f : I → Plane) (a b t : I) : Plane :=
  f a + (((t : ℝ) - a) / ((b : ℝ) - a)) • (f b - f a)

private theorem chord_cont (f : I → Plane) (a b : I) : Continuous (chord f a b) := by
  unfold chord
  fun_prop

private theorem chord_start (f : I → Plane) (a b : I) : chord f a b a = f a := by
  simp [chord]

private theorem chord_end (f : I → Plane) {a b : I} (hne : a ≠ b) :
    chord f a b b = f b := by
  have den : (b : ℝ) - a ≠ 0 := sub_ne_zero.mpr (Subtype.coe_ne_coe.mpr hne.symm)
  rw [chord, div_self den, one_smul, add_sub_cancel]

private theorem chord_zero {a b : I} (hne : a ≠ b) (t : I) :
    ((t : ℝ) - a) / ((b : ℝ) - a) = 0 ↔ t = a := by
  have den : (b : ℝ) - a ≠ 0 := sub_ne_zero.mpr (Subtype.coe_ne_coe.mpr hne.symm)
  rw [div_eq_zero_iff, or_iff_left den, sub_eq_zero]
  exact Subtype.val_injective.eq_iff

private theorem chord_injective {f : I → Plane} {a b : I} (hne : a ≠ b) (sep : f b ≠ f a) :
    Function.Injective (chord f a b) := by
  have den : (b : ℝ) - a ≠ 0 := sub_ne_zero.mpr (Subtype.coe_ne_coe.mpr hne.symm)
  intro x y eq
  rw [chord, chord, add_right_inj, smul_left_inj (sub_ne_zero.mpr sep),
    div_left_inj₀ den, sub_left_inj] at eq
  exact Subtype.ext eq

private theorem chord_linear {f q : I → Plane} {a b l u : I}
    (eq : ∀ t ∈ Icc l u, q t = chord f a b t) : LinearOn q l u := by
  let v := ((b : ℝ) - a)⁻¹ • (f b - f a)
  refine ⟨f a - (a : ℝ) • v, v, fun t ht => ?_⟩
  rw [eq t ht]
  apply Prod.ext <;> simp only [v, chord, Prod.fst_sub, Prod.snd_sub, Prod.fst_add,
    Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, div_eq_mul_inv] <;> ring

variable {E : Type} {A : ArcSystem E} {i : A.Gap} {r : ℝ} (c : A.RadialCut i r)

def path (t : I) : Plane :=
  if t ≤ c.l then chord (A.f i.e) i.a c.l t
  else if t ≤ c.rgt then A.f i.e t else chord (A.f i.e) i.b c.rgt t

theorem continuous : Continuous c.path := by
  have second : Continuous (fun t => if t ≤ c.rgt then A.f i.e t
      else chord (A.f i.e) i.b c.rgt t) := by
    refine Continuous.if_le (A.cont i.e) (chord_cont _ _ _) continuous_id continuous_const ?_
    intro t ht
    change t = c.rgt at ht
    subst t
    exact (chord_end _ c.rb.ne').symm
  refine Continuous.if_le (chord_cont _ _ _) second continuous_id continuous_const ?_
  intro t ht
  change t = c.l at ht
  subst t
  rw [ite_eq_left c.lr.le, chord_end _ c.al.ne]

theorem cont : ContinuousOn c.path (Icc i.a i.b) := c.continuous.continuousOn

private theorem on_left {t : I} (ht : t ≤ c.l) :
    c.path t = chord (A.f i.e) i.a c.l t := ite_eq_left ht

theorem middle {t : I} (ht : t ∈ Icc c.l c.rgt) : c.path t = A.f i.e t := by
  rcases ht.1.eq_or_lt with rfl | lt
  · rw [c.on_left le_rfl, chord_end _ c.al.ne]
  · rw [path, ite_eq_right lt.not_ge, ite_eq_left ht.2]

private theorem on_right {t : I} (ht : c.rgt ≤ t) :
    c.path t = chord (A.f i.e) i.b c.rgt t := by
  rcases ht.eq_or_lt with rfl | lt
  · rw [c.middle (right_mem_Icc.mpr c.lr.le), chord_end _ c.rb.ne']
  · rw [path, ite_eq_right (c.lr.trans lt).not_ge, ite_eq_right lt.not_ge]

theorem start : c.path i.a = A.f i.e i.a := by
  rw [c.on_left c.al.le, chord_start]

theorem finish : c.path i.b = A.f i.e i.b := by
  rw [c.on_right c.rb.le, chord_start]

theorem affine_left : LinearOn c.path i.a c.l :=
  chord_linear (fun _ ht => c.on_left ht.2)

theorem affine_right : LinearOn c.path c.rgt i.b :=
  chord_linear (fun _ ht => c.on_right ht.1)

theorem head {t : I} (ht : t ∈ Ico i.a c.l) :
    ∃ s : ℝ, s ∈ Ico 0 1 ∧
      c.path t = A.f i.e i.a + s • (A.f i.e c.l - A.f i.e i.a) ∧ (s = 0 ↔ t = i.a) := by
  have den : 0 < (c.l : ℝ) - i.a := sub_pos.mpr c.al
  refine ⟨((t : ℝ) - i.a) / ((c.l : ℝ) - i.a), ?_, c.on_left ht.2.le, chord_zero c.al.ne t⟩
  exact ⟨div_nonneg (sub_nonneg.mpr ht.1) den.le, (div_lt_one den).mpr
    (sub_lt_sub_right (show (t : ℝ) < c.l from ht.2) _)⟩

theorem tail {t : I} (ht : t ∈ Ioc c.rgt i.b) :
    ∃ s : ℝ, s ∈ Ico 0 1 ∧
      c.path t = A.f i.e i.b + s • (A.f i.e c.rgt - A.f i.e i.b) ∧ (s = 0 ↔ t = i.b) := by
  have den : (c.rgt : ℝ) - i.b < 0 := sub_neg.mpr c.rb
  refine ⟨((t : ℝ) - i.b) / ((c.rgt : ℝ) - i.b), ?_, c.on_right ht.1.le, chord_zero c.rb.ne' t⟩
  refine ⟨div_nonneg_of_nonpos (sub_nonpos.mpr ht.2) den.le, ?_⟩
  rw [div_lt_iff_of_neg den, one_mul]
  exact sub_lt_sub_right (show (c.rgt : ℝ) < t from ht.1) _

theorem inj_head (hr : 0 < r) : InjOn c.path (Icc i.a c.l) := by
  intro t ht u hu eq
  rw [c.on_left ht.2, c.on_left hu.2] at eq
  exact chord_injective c.al.ne (dist_pos.mp (hr.trans_eq c.left.symm)) eq

theorem inj_tail (hr : 0 < r) : InjOn c.path (Icc c.rgt i.b) := by
  intro t ht u hu eq
  rw [c.on_right ht.1, c.on_right hu.1] at eq
  exact chord_injective c.rb.ne' (dist_pos.mp (hr.trans_eq c.right.symm)) eq

private theorem radial_dist {p q : Plane} {s : ℝ} (hr : 0 < r) (eq : dist q p = r)
    (hs : s ∈ Ico (0 : ℝ) 1) : dist (p + s • (q - p)) p < r := by
  rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg hs.1, ← dist_eq_norm, eq]
  exact mul_lt_of_lt_one_left hr hs.2

theorem head_dist (hr : 0 < r) {t : I} (ht : t ∈ Ico i.a c.l) :
    dist (c.path t) (A.f i.e i.a) < r := by
  obtain ⟨_, hs, eq, _⟩ := c.head ht
  rw [eq]
  exact radial_dist hr c.left hs

theorem tail_dist (hr : 0 < r) {t : I} (ht : t ∈ Ioc c.rgt i.b) :
    dist (c.path t) (A.f i.e i.b) < r := by
  obtain ⟨_, hs, eq, _⟩ := c.tail ht
  rw [eq]
  exact radial_dist hr c.right hs

end
end Db666.D2Geometry.ArcSystem.RadialCut

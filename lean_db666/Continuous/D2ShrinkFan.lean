import D2BandReadings

/-!
# Shrinking a fan of arcs to its radial segments

At scale s the original arc is compressed into the ball of radius s r,
and a straight segment joins its scaled endpoint to the original one.
The closed parameter triangles have compact parametrizations that avoid
division at scale zero. The radius separates their images except along
the joining sphere.
-/

open Set
open scoped unitInterval

namespace Db666.D2Geometry

open D2Plane

noncomputable def coneShrink (f : I → Plane) (s t : I) : Plane :=
  if h : (t : ℝ) < s then
    (s : ℝ) • f ⟨(t : ℝ) / s, div_nonneg t.2.1 s.2.1, (div_le_one (t.2.1.trans_lt h)).mpr h.le⟩
  else (t : ℝ) • f 1

theorem coneShrink_outer (f : I → Plane) {s t : I} (h : s ≤ t) :
    coneShrink f s t = (t : ℝ) • f 1 := by
  rw [coneShrink, dite_eq_right (not_lt.mpr (show (s : ℝ) ≤ t from h))]

@[simp] theorem coneShrink_zero (f : I → Plane) (t : I) :
    coneShrink f 0 t = (t : ℝ) • f 1 :=
  coneShrink_outer f unitInterval.nonneg'

theorem coneShrink_mul (f : I → Plane) (s u : I) :
    coneShrink f s (s * u) = (s : ℝ) • f u := by
  by_cases hs : s = 0
  · simp [hs]
  rcases (unitInterval.le_one u).eq_or_lt with hu | hu
  · have eq : u = 1 := Subtype.ext hu
    rw [eq, mul_one, coneShrink_outer f le_rfl]
  · have pos : 0 < (s : ℝ) := unitInterval.pos_iff_ne_zero.mpr hs
    have h : ((s * u : I) : ℝ) < s := mul_lt_of_lt_one_right pos hu
    rw [coneShrink, dite_eq_left h]
    apply congrArg (fun v : I => (s : ℝ) • f v)
    exact Subtype.ext (mul_div_cancel_left₀ (u : ℝ) pos.ne')

@[simp] theorem coneShrink_one (f : I → Plane) (t : I) : coneShrink f 1 t = f t := by
  simpa using coneShrink_mul f 1 t

theorem coneShrink_start (f : I → Plane) (s : I) :
    coneShrink f s 0 = (s : ℝ) • f 0 := by
  simpa using coneShrink_mul f s 0

@[simp] theorem coneShrink_end (f : I → Plane) (s : I) : coneShrink f s 1 = f 1 := by
  rw [coneShrink_outer f unitInterval.le_one']
  exact one_smul ℝ _

variable {f g : I → Plane}

theorem coneShrink_root (hf : f 0 = 0) (s : I) : coneShrink f s 0 = 0 := by
  rw [coneShrink_start, hf, smul_zero]

theorem coneShrink_common (same : f 0 = g 0) (s : I) :
    coneShrink f s 0 = coneShrink g s 0 := by
  rw [coneShrink_start, coneShrink_start, same]

private theorem exists_factor {t s : I} (h : t ≤ s) : ∃ u : I, t = s * u := by
  rcases h.eq_or_lt with rfl | lt
  · exact ⟨1, (mul_one _).symm⟩
  have pos : 0 < (s : ℝ) := t.2.1.trans_lt lt
  refine ⟨⟨(t : ℝ) / s, div_nonneg t.2.1 pos.le, (div_le_one pos).mpr h⟩, ?_⟩
  exact Subtype.ext (mul_div_cancel₀ (t : ℝ) pos.ne').symm

/-- Parametrize the lower triangle by (s,su) and the upper by (tu,t).
Each closed preimage is the union of two compact images, even where
the ratio t/s would be undefined. -/
theorem coneShrink_continuous (hf : Continuous f) :
    Continuous (fun u : I × I => coneShrink f u.1 u.2) := by
  let lower (z : I × I) := (z.1, z.1 * z.2)
  let upper (z : I × I) := (z.1 * z.2, z.1)
  let arc (z : I × I) := (z.1 : ℝ) • f z.2
  let ray (z : I × I) := (z.1 : ℝ) • f 1
  have hl : Continuous lower := continuous_fst.prodMk (continuous_fst.mul continuous_snd)
  have hu : Continuous upper := (continuous_fst.mul continuous_snd).prodMk continuous_fst
  have ha : Continuous arc := (continuous_subtype_val.comp continuous_fst).smul
    (hf.comp continuous_snd)
  have hr : Continuous ray := (continuous_subtype_val.comp continuous_fst).smul continuous_const
  apply continuous_iff_isClosed.mpr
  intro C hC
  have eq : (fun z : I × I => coneShrink f z.1 z.2) ⁻¹' C =
      lower '' (arc ⁻¹' C) ∪ upper '' (ray ⁻¹' C) := by
    ext ⟨s, t⟩
    change coneShrink f s t ∈ C ↔ _
    constructor
    · intro h
      rcases le_total t s with low | high
      · obtain ⟨u, rfl⟩ := exists_factor low
        rw [coneShrink_mul] at h
        exact .inl ⟨(s,u), h, rfl⟩
      · rw [coneShrink_outer f high] at h
        obtain ⟨u, rfl⟩ := exists_factor high
        exact .inr ⟨(t,u), h, rfl⟩
    · rintro (⟨⟨a,u⟩, h, eq⟩ | ⟨⟨a,u⟩, h, eq⟩)
      · change (a,a*u) = (s,t) at eq
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
        rw [coneShrink_mul]
        exact h
      · change (a*u,a) = (s,t) at eq
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
        rw [coneShrink_outer f unitInterval.mul_le_left]
        exact h
  rw [eq]
  exact (((hC.preimage ha).isCompact.image hl).union
    ((hC.preimage hr).isCompact.image hu)).isClosed

variable {r : ℝ}

private theorem scaled_le (hf : ∀ a, f a ∈ Metric.closedBall (0 : Plane) r) (s u : I) :
    ‖(s : ℝ) • f u‖ ≤ (s : ℝ) * r := by
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg s.2.1]
  have h := hf u
  rw [Metric.mem_closedBall, dist_zero_right] at h
  exact mul_le_mul_of_nonneg_left h s.2.1

theorem coneShrink_mem (hf : ∀ a, f a ∈ Metric.closedBall (0 : Plane) r) (s t : I) :
    coneShrink f s t ∈ Metric.closedBall (0 : Plane) r := by
  have hr := dist_nonneg.trans (Metric.mem_closedBall.mp (hf 1))
  rw [Metric.mem_closedBall, dist_zero_right]
  rcases le_total s t with h | h
  · rw [coneShrink_outer f h]
    exact (scaled_le hf t 1).trans (mul_le_of_le_one_left hr t.2.2)
  · obtain ⟨u, rfl⟩ := exists_factor h
    rw [coneShrink_mul]
    exact (scaled_le hf s u).trans (mul_le_of_le_one_left hr s.2.2)

theorem coneShrink_level (hr : 0 < r) (hf : ∀ a, f a ∈ Metric.closedBall (0 : Plane) r)
    (ef : ‖f 1‖ = r) (s t : I) : ‖coneShrink f s t‖ ≤ (s : ℝ) * r ↔ t ≤ s := by
  rcases le_total s t with h | h
  · rw [coneShrink_outer f h, norm_smul, Real.norm_eq_abs, abs_of_nonneg t.2.1, ef,
      mul_le_mul_iff_left₀ hr]
    exact Iff.rfl
  · refine iff_of_true ?_ h
    obtain ⟨u, rfl⟩ := exists_factor h
    rw [coneShrink_mul]
    exact scaled_le hf s u

private theorem coneShrink_meet (hr : 0 < r)
    (hf : ∀ a, f a ∈ Metric.closedBall (0 : Plane) r)
    (hg : ∀ b, g b ∈ Metric.closedBall (0 : Plane) r)
    (ef : ‖f 1‖ = r) (eg : ‖g 1‖ = r) {s a b : I}
    (eq : coneShrink f s a = coneShrink g s b) :
    (a = 0 ∧ b = 0) ∨ (a = b ∧ f 1 = g 1) ∨
      ∃ u v : I, a = s * u ∧ b = s * v ∧ f u = g v := by
  have both : a ≤ s ↔ b ≤ s := by
    rw [← coneShrink_level hr hf ef, ← coneShrink_level hr hg eg, eq]
  rcases le_or_gt a s with low | high
  · obtain ⟨u, au⟩ := exists_factor low
    obtain ⟨v, bv⟩ := exists_factor (both.mp low)
    by_cases hs : s = 0
    · exact .inl (by simp [au, bv, hs])
    rw [au, bv, coneShrink_mul, coneShrink_mul] at eq
    exact .inr (.inr ⟨u, v, au, bv, (smul_right_inj (unitInterval.coe_ne_zero.mpr hs)).mp eq⟩)
  · have hb : s < b := lt_of_not_ge (mt both.mpr high.not_ge)
    rw [coneShrink_outer f high.le, coneShrink_outer g hb.le] at eq
    have normEq := congrArg norm eq
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg a.2.1, abs_of_nonneg b.2.1, ef, eg] at normEq
    have same : a = b := Subtype.ext (mul_right_cancel₀ hr.ne' normEq)
    rw [← same] at eq
    have pos : 0 < (a : ℝ) := s.2.1.trans_lt high
    exact .inr (.inl ⟨same, (smul_right_inj pos.ne').mp eq⟩)

theorem coneShrink_injective (hr : 0 < r) (hf : ∀ a, f a ∈ Metric.closedBall (0 : Plane) r)
    (ef : ‖f 1‖ = r) (inj : Function.Injective f) (s : I) :
    Function.Injective (coneShrink f s) := by
  intro a b eq
  rcases coneShrink_meet hr hf hf ef ef eq with ⟨ha, hb⟩ | ⟨same, _⟩ | ⟨u, v, ha, hb, huv⟩
  · exact ha.trans hb.symm
  · exact same
  · rw [ha, hb, inj huv]

/-- Two arms meeting only at their common start still have this property
at every scale. No injectivity or continuity assumption is needed here. -/
theorem coneShrink_disjoint (hr : 0 < r)
    (hf : ∀ a, f a ∈ Metric.closedBall (0 : Plane) r)
    (hg : ∀ b, g b ∈ Metric.closedBall (0 : Plane) r)
    (ef : ‖f 1‖ = r) (eg : ‖g 1‖ = r)
    (disj : ∀ a b, f a = g b → a = 0 ∧ b = 0) (s a b : I) :
    coneShrink f s a = coneShrink g s b → a = 0 ∧ b = 0 := by
  intro eq
  rcases coneShrink_meet hr hf hg ef eg eq with h | ⟨_, same⟩ | ⟨u, v, ha, hb, huv⟩
  · exact h
  · exact (one_ne_zero (disj 1 1 same).1).elim
  · obtain ⟨hu, hv⟩ := disj u v huv
    simp [ha, hb, hu, hv]

end Db666.D2Geometry

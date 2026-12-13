import Mathlib.Topology.Path

/-!
D2-01. Small sublevels on a residual arc. The only local input is strict
increase of the height on a short outgoing piece of each branch at a zero.
No uniform width, separation from the rest of the drawing, or shape of the
full sublevel is assumed. Work in the order dual for the incoming branch.
-/

open Set Filter Topology
open scoped unitInterval

namespace Db666.D2Geometry

def Rising {α : Type} [Preorder α] (f : α → ℝ) (t : α) : Prop :=
  ∀ b, t < b → ∃ w ∈ Ioc t b, StrictMonoOn f (Icc t w)

def LocalRise (f : I → ℝ) (t : I) : Prop :=
  Rising f t ∧ Rising (α := Iᵒᵈ) f t

/-- On a branch with no other zeros, every sufficiently small positive
level has exactly one preimage. At a missing branch there is no port. -/
theorem arm {α : Type} [TopologicalSpace α] [ConditionallyCompleteLinearOrder α]
    [OrderTopology α] [DenselyOrdered α]
    {f : α → ℝ} (hf : Continuous f) {a b : α} (hab : a ≤ b) (hz : f a = 0)
    (pos : ∀ z ∈ Ioc a b, 0 < f z) (rise : Rising f a) :
    ∀ᶠ r : ℝ in 𝓝[>] 0, ∃ p, a ≤ p ∧ p ≤ b ∧
      (a < b → a < p ∧ p < b ∧ f p = r) ∧
      (∀ z ∈ Icc a b, f z ≤ r ↔ z ≤ p) ∧
      (∀ z ∈ Icc a b, f z = r ↔ z = p ∧ a < b) := by
  rcases hab.eq_or_lt with rfl | h
  · filter_upwards [self_mem_nhdsWithin] with r hr
    change 0 < r at hr
    exact ⟨a, le_rfl, le_rfl, by simp, by simp [hz, hr.le], by simp [hz, hr.ne]⟩
  obtain ⟨w, ⟨haw, hwb⟩, inc⟩ := rise b h
  obtain ⟨m, hm, hmin⟩ :=
    isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hwb) hf.continuousOn
  have hm0 := pos m ⟨haw.trans_le hm.1, hm.2⟩
  filter_upwards [Ioo_mem_nhdsGT hm0] with r hr
  have hw : r < f w := hr.2.trans_le (hmin (left_mem_Icc.mpr hwb))
  obtain ⟨p, hp, he⟩ := intermediate_value_Icc haw.le hf.continuousOn
    (show r ∈ Icc (f a) (f w) from ⟨hz.le.trans hr.1.le, hw.le⟩)
  have hap : a < p := hp.1.lt_of_ne fun e => hr.1.ne (hz.symm.trans ((congrArg f e).trans he))
  have hpw : p < w := hp.2.lt_of_ne fun e => hw.ne (he.symm.trans (congrArg f e))
  refine ⟨p, hp.1, hp.2.trans hwb, fun _ => ⟨hap, hpw.trans_le hwb, he⟩, ?_, ?_⟩
  · intro z hz'
    rcases le_total z w with hwz | hwz
    · rw [← he, inc.le_iff_le ⟨hz'.1, hwz⟩ hp]
    have hlt : r < f z := hr.2.trans_le (hmin ⟨hwz, hz'.2⟩)
    exact iff_of_false hlt.not_ge (hpw.trans_le hwz).not_ge
  · intro z hz'
    rw [and_iff_left h]
    rcases le_total z w with hwz | hwz
    · rw [← he, inc.eq_iff_eq ⟨hz'.1, hwz⟩ hp]
    have hlt : r < f z := hr.2.trans_le (hmin ⟨hwz, hz'.2⟩)
    exact iff_of_false hlt.ne' (hpw.trans_le hwz).ne'

/-- Intersection with a parameter block containing a single contact.
The end of the interval on a missing branch is the contact itself. -/
structure Window (f : I → ℝ) (r : ℝ) (a t b : I) where
  lo : I
  hi : I
  bounds : a ≤ lo ∧ lo ≤ t ∧ t ≤ hi ∧ hi ≤ b
  left : a < t → a < lo ∧ lo < t ∧ f lo = r
  right : t < b → t < hi ∧ hi < b ∧ f hi = r
  inside : ∀ z ∈ Icc a b, f z ≤ r ↔ z ∈ Icc lo hi
  ports : ∀ z ∈ Icc a b, f z = r ↔ (z = lo ∧ a < t) ∨ (z = hi ∧ t < b)

theorem window {f : I → ℝ} (hf : Continuous f) {a t b : I} (hat : a ≤ t)
    (htb : t ≤ b) (hz : f t = 0)
    (pos : ∀ z ∈ Icc a b, z ≠ t → 0 < f z) (rise : LocalRise f t) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), Nonempty (Window f r a t b) := by
  have R := arm hf htb hz
    (fun z h => pos z ⟨hat.trans h.1.le, h.2⟩ h.1.ne') rise.1
  have L := arm (α := Iᵒᵈ) (f := f) (a := t) (b := a) hf hat hz
    (fun z h => pos z ⟨h.2, le_trans (show OrderDual.ofDual z ≤ t from h.1.le) htb⟩ h.1.ne') rise.2
  filter_upwards [L, R] with r hl hr
  obtain ⟨l', hlt, hal, el, ml, pl⟩ := hl
  let l : I := OrderDual.ofDual l'
  obtain ⟨u, htu, hub, eu, mu, pu⟩ := hr
  change l ≤ t at hlt
  change a ≤ l at hal
  change a < t → l < t ∧ a < l ∧ f l = r at el
  refine ⟨⟨l, u, ⟨hal, hlt, htu, hub⟩,
    fun h => ⟨(el h).2.1, (el h).1, (el h).2.2⟩, eu, ?_, ?_⟩⟩
  · intro z hz'
    rcases le_total z t with h | h
    · exact (ml z ⟨h, hz'.1⟩).trans (and_iff_left (h.trans htu)).symm
    · exact (mu z ⟨h, hz'.2⟩).trans (and_iff_right (hlt.trans h)).symm
  · intro z hz'
    rcases le_total z t with h | h
    · refine (pl z ⟨h, hz'.1⟩).trans (or_iff_left ?_).symm
      rintro ⟨rfl, hb⟩
      exact (eu hb).1.not_ge h
    · refine (pu z ⟨h, hz'.2⟩).trans (or_iff_right ?_).symm
      rintro ⟨rfl, ha⟩
      exact (el ha).1.not_ge h

end Db666.D2Geometry

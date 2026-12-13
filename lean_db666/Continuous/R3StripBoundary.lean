import R3StripMark

/-!
# The prescribed map on the two rims of the interpolation strip

A point on the inner arc moves by H. Points on the outer arc and
the horizontal joins stay fixed. The two rules agree at their seams.
-/

open Set

namespace Db666.R3.Strip

open D2Plane

variable {H : Plane ≃ₜ Plane} {r R : ℝ}

open scoped Classical in
noncomputable def seam (H : Plane ≃ₜ Plane) (r : ℝ) (x : Plane) : Plane :=
  if x ∈ core r then H x else x

theorem inner_seam : EqOn (seam H r) H (core r) := fun _ h => ite_eq_left h

namespace Control

variable (c : Control H r R)
include c

theorem outer_seam : EqOn (seam H r) id (far R) := by
  intro x b
  by_cases a : x ∈ core r
  · exact (inner_seam a).trans (c.fixed a b)
  · exact ite_eq_right a

theorem seam_ct : ContinuousOn (seam H r) {z | gauge r R z = 0} := by
  have inner : ContinuousOn (seam H r) (core r) := H.continuous.continuousOn.congr inner_seam
  have outer : ContinuousOn (seam H r) (far R) := continuous_id.continuousOn.congr c.outer_seam
  exact (inner.union_of_isClosed outer (closed_core _) (closed_far _)).mono
    fun _ hz => (rim_source.mp hz).2

theorem target {y : Plane} (h : moved H r R y ≤ 0) (inCap : cap (H.symm y) ≤ r) :
    H.symm y ∈ core r := by
  refine ⟨(c.nonneg _ inCap).mp ?_,inCap⟩
  rw [Homeomorph.apply_symm_apply]
  exact (moved_le.mp h).1

theorem seam_bij : BijOn (seam H r) {x | gauge r R x = 0} {x | moved H r R x = 0} := by
  refine ⟨?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨mem,a|b⟩ := rim_source.mp hx
    · rw [inner_seam a]
      exact rim_target.mpr ⟨(c.on_core a).mpr mem, .inl (by rw [Homeomorph.symm_apply_apply]; exact a.2)⟩
    · rw [c.outer_seam b]
      exact rim_target.mpr ⟨(c.far_iff b).mpr mem, .inr b⟩
  · have mixed {x y : Plane} (a : x ∈ core r) (b : y ∈ far R)
        (eq : seam H r x = seam H r y) : x = y := by
      have hit := (inner_seam a).symm.trans (eq.trans (c.outer_seam b))
      change H x = y at hit
      exact (c.meet a (hit.symm ▸ b)).symm.trans hit
    intro x hx y hy eq
    rcases (rim_source.mp hx).2 with a|a <;> rcases (rim_source.mp hy).2 with b|b
    · exact H.injective ((inner_seam a).symm.trans (eq.trans (inner_seam b)))
    · exact mixed a b eq
    · exact (mixed b a eq.symm).symm
    · exact (c.outer_seam a).symm.trans (eq.trans (c.outer_seam b))
  · intro y hy
    obtain ⟨inside,a|b⟩ := rim_target.mp hy
    · have mem := c.target inside a
      exact ⟨H.symm y, rim_source.mpr ⟨(c.on_core mem).mp
        (by rwa [Homeomorph.apply_symm_apply]),.inl mem⟩,
        (inner_seam mem).trans (H.apply_symm_apply _)⟩
    · exact ⟨y,rim_source.mpr ⟨(c.far_iff b).mp inside,.inr b⟩,c.outer_seam b⟩

theorem interpolate (sf : RelativeSchoenflies) :
    ∃ G : Plane ≃ₜ Plane, EqOn G H (core r ∩ band r R) ∧
      EqOn G id (band r R ∩ far R) ∧ ∀ z, moved H r R (G z) ≤ 0 ↔ z ∈ band r R := by
  have compact : IsCompact {z | gauge r R z ≤ 0} :=
    (isCompact_closedBall (0 : Plane) R).of_isClosed_subset
      (isClosed_le (gauge_ct _ _) continuous_const) fun x hx =>
        mem_closedBall_zero_iff.mpr ((cap_bound _).trans (band_iff.mp hx).2.1)
  have compact' : IsCompact {z | moved H r R z ≤ 0} :=
    (isCompact_closedBall (0 : Plane) R).of_isClosed_subset
      (isClosed_le (moved_ct _ _ _) continuous_const) fun x hx =>
        mem_closedBall_zero_iff.mpr ((cap_bound _).trans (moved_le.mp hx).2.1)
  obtain ⟨G,h,eq⟩ := extend_fill sf (gauge_ct _ _) (moved_ct _ _ _) compact compact'
    c.exists_neg.1 c.exists_neg.2 (circle c.pos c.lt) _ c.seam_ct c.seam_bij
  exact ⟨G,fun _ a => (h (rim_source.mpr ⟨a.2,.inl a.1⟩)).trans (inner_seam a.1),
    fun _ a => (h (rim_source.mpr ⟨a.1,.inr a.2⟩)).trans (c.outer_seam a.2),eq⟩

end Control
end Db666.R3.Strip

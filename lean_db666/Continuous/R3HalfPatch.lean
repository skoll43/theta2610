import R3StripBoundary
import R3GlueThree
import R3WedgePatch

/-!
# Localization of the upper half of a plane homeomorphism

Glue the given map on the inner cap, the relative extension on the
intervening closed strip, and the identity elsewhere. The inverse
cover is checked on the deformed strip, without assuming the maps
agree on any open set.
-/

open Set Filter Topology

namespace Db666.R3

open D2Plane

namespace Strip.Control

variable {H : Plane ≃ₜ Plane} {r R : ℝ} (c : Control H r R)

include c in
theorem patch (sf : RelativeSchoenflies) :
    ∃ K : Plane ≃ₜ Plane, EqOn K H (core r) ∧ EqOn K id (far R) := by
  obtain ⟨G,ab,bc,maps⟩ := c.interpolate sf
  have cov (z : Plane) : z ∈ core r ∨ z ∈ band r R ∨ z ∈ far R := by
    by_cases out : z ∈ far R
    · exact .inr (.inr out)
    have up := not_le.mp (show ¬ z.2 ≤ 0 from fun h => out (.inl h))
    have low := not_le.mp (show ¬ R ≤ cap z from fun h => out (.inr h))
    rcases le_total (cap z) r with sm | bg
    · exact .inl ⟨up.le,sm⟩
    · exact .inr (.inl (band_iff.mpr ⟨up.le,low.le,bg⟩))
  let I := Homeomorph.refl Plane
  have gm {y} : y ∈ G '' band r R ↔ moved H r R y ≤ 0 := by
    constructor
    · rintro ⟨z,hz,rfl⟩
      exact (maps _).mpr hz
    · intro hy
      exact ⟨G.symm y,(maps _).mp (by rwa [Homeomorph.apply_symm_apply]),G.apply_symm_apply y⟩
  have cov' (z : Plane) : z ∈ H '' core r ∨ z ∈ G '' band r R ∨ z ∈ I '' far R := by
    by_cases out : z ∈ far R
    · exact .inr (.inr ⟨z,out,rfl⟩)
    have up := not_le.mp (show ¬ z.2 ≤ 0 from fun h => out (.inl h))
    have low := not_le.mp (show ¬ R ≤ cap z from fun h => out (.inr h))
    rcases le_total (cap (H.symm z)) r with sm | bg
    · have p := (c.nonneg _ sm).mp (show 0 ≤ (H (H.symm z)).2 from
        by rw [Homeomorph.apply_symm_apply]; exact up.le)
      exact .inl ⟨H.symm z,⟨p,sm⟩,H.apply_symm_apply z⟩
    · exact .inr (.inl (gm.mpr (moved_le.mpr ⟨up.le,low.le,bg⟩)))
  have invAB : EqOn H.symm G.symm ((H '' core r) ∩ (G '' band r R)) := by
    rintro _ ⟨⟨x,hx,rfl⟩,h⟩
    rw [Homeomorph.symm_apply_apply]
    exact (G.symm_apply_eq.mpr (ab ⟨hx,(c.on_core hx).mp (gm.mp h)⟩).symm).symm
  have invAC : EqOn H.symm I.symm ((H '' core r) ∩ (I '' far R)) := by
    rintro _ ⟨⟨x,hx,rfl⟩,y,hy,eq⟩
    rw [Homeomorph.symm_apply_apply]
    change x = H x
    change y = H x at eq
    exact (c.meet hx (eq ▸ hy)).symm
  have invBC : EqOn G.symm I.symm ((G '' band r R) ∩ (I '' far R)) := by
    rintro _ ⟨h,y,hy,rfl⟩
    change G.symm y = y
    exact G.symm_apply_eq.mpr (bc ⟨(c.far_iff hy).mp (gm.mp h),hy⟩).symm
  obtain ⟨K,ka,_,kc⟩ := glue_three _ _ _ (closed_core _)
    (show IsClosed (band r R) from isClosed_le (gauge_ct _ _) continuous_const)
    (closed_far _) cov H G I cov' (fun _ h => (ab h).symm)
    (fun _ h => c.fixed h.1 h.2) bc invAB invAC invBC
  exact ⟨K,ka,kc⟩

end Strip.Control

open Strip

theorem patch_upper (sf : RelativeSchoenflies) : UpperPatch := by
  intro H zero base pres V nb
  obtain ⟨R,hR,sub⟩ := Metric.mem_nhds_iff.mp nb
  have c0 : cap (H 0) = 0 := by simp [cap,zero]
  have small : ∀ᶠ x in 𝓝 (0:Plane), cap (H x) < R/2 :=
    ((cap_ct.comp H.continuous).tendsto _).eventually_lt_const (c0.trans_lt (half_pos hR))
  obtain ⟨d,hd,h⟩ := Metric.mem_nhds_iff.mp (small.and (base.and pres))
  let r := min d R / 3
  have pos : 0 < r := div_pos (lt_min hd hR) (by norm_num)
  have bounds {x : Plane} (hx : cap x ≤ r) : x ∈ Metric.ball (0:Plane) d := by
    rw [mem_ball_zero_iff]
    exact ((cap_bound x).trans hx).trans_lt (by unfold r; linarith [min_le_left d R])
  have ctrl : Control H r R := ⟨pos,by unfold r; linarith [min_le_right d R],
    fun _ le => (h (bounds le)).1, fun _ le => (h (bounds le)).2.1,
    fun _ le => (h (bounds le)).2.2.1, fun _ le => (h (bounds le)).2.2.2⟩
  obtain ⟨K,inner,outer⟩ := ctrl.patch sf
  refine ⟨K,fun z hz => outer (.inr (le_of_not_gt fun lt => hz
    (sub (mem_ball_zero_iff.mpr ((cap_bound z).trans_lt lt))))),fun _ le => outer (.inl le),?_⟩
  have around : ∀ᶠ z in 𝓝 (0:Plane), cap z < r :=
    (cap_ct.tendsto _).eventually_lt_const (by simpa [cap] using pos)
  filter_upwards [around] with z hz hy
  exact inner ⟨hy,hz.le⟩

end Db666.R3

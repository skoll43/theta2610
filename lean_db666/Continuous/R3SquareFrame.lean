import R3ModelFace
import D2Glue

/-!
# A square frame for the standard triangular region

Expand the closed triangular region onto the unit square from their common
interior point. The expansion fixes the square of radius four pointwise on
its boundary and hence preserves the whole closed outer square.
-/

open Set Metric

namespace Db666.R3.Template

open D2Plane D2Geometry

private def frameRegion : Set Plane := {z | level true z ≤ 0}

private theorem frame_mem (z : Plane) :
    z ∈ frameRegion ↔ |z.1| ≤ z.2 ∧ z.2 ≤ 1 := by
  simp [frameRegion,level,phase,max_le_iff]

private theorem frame_interior (z : Plane) :
    z ∈ interior frameRegion ↔ level true z < 0 := by
  constructor
  · intro hz
    obtain ⟨ε,pos,sub⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hz)
    have pert (d : ℝ) (hd : |d| < ε) : |z.1| ≤ z.2 + d ∧ z.2 + d ≤ 1 := by
      apply (frame_mem (z.1,z.2+d)).mp
      apply sub
      simpa [mem_ball,Prod.dist_eq,Real.dist_eq,max_lt_iff,pos] using hd
    have lo := (pert (-(ε/2)) (by rw [abs_neg,abs_of_pos (half_pos pos)]; linarith)).1
    have hi := (pert (ε/2) (by rw [abs_of_pos (half_pos pos)]; linarith)).2
    simp only [level_neg,phase,ite_true,one_mul]
    constructor <;> linarith
  · intro hz
    exact interior_maximal (s := frameRegion) (t := {x | level true x < 0})
        (fun x hx => (show level true x < 0 from hx).le) (isOpen_lt (level_continuous true) continuous_const) hz

private theorem frame_convex : Convex ℝ frameRegion := by
  intro x hx y hy a b ha hb hab
  obtain ⟨hx,hx'⟩ := (frame_mem _).mp hx
  obtain ⟨hy,hy'⟩ := (frame_mem _).mp hy
  rw [frame_mem,abs_le]
  change (-(a*x.2 + b*y.2) ≤ a*x.1 + b*y.1 ∧ a*x.1 + b*y.1 ≤ a*x.2 + b*y.2) ∧
    a*x.2 + b*y.2 ≤ 1
  rw [abs_le] at hx hy
  refine ⟨⟨?_,add_le_add (mul_le_mul_of_nonneg_left hx.2 ha)
      (mul_le_mul_of_nonneg_left hy.2 hb)⟩,?_⟩
  · linarith only [mul_le_mul_of_nonneg_left hx.1 ha, mul_le_mul_of_nonneg_left hy.1 hb]
  · linarith only [mul_le_mul_of_nonneg_left hx' ha, mul_le_mul_of_nonneg_left hy' hb, hab]

private theorem frame_subset : frameRegion ⊆ closedBall 0 1 := by
  intro x hx
  obtain ⟨h,k⟩ := (frame_mem x).mp hx
  rw [mem_closedBall_zero_iff,Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs,
      abs_of_nonneg ((abs_nonneg _).trans h)]
  exact max_le (h.trans k) k

private theorem frame_outer (H : Plane ≃ₜ Plane)
    (fixed : ∀ x, ‖x‖ = 4 → H x = x) (low : ‖H 0‖ ≤ 1)
    (x : Plane) (hx : ‖x‖ ≤ 4) : ‖H x‖ ≤ 4 := by
  rcases hx.eq_or_lt with he | hl
  · rw [fixed x he,he]
  by_contra! bad
  obtain ⟨y,hy,eq⟩ := (convex_ball (0:Plane) 4).isPreconnected.intermediate_value
    (mem_ball_self (by norm_num)) (mem_ball_zero_iff.mpr hl)
    H.continuous.norm.continuousOn (show (4:ℝ) ∈ Icc ‖H 0‖ ‖H x‖ from
      ⟨low.trans (by norm_num),bad.le⟩)
  change ‖H y‖ = 4 at eq
  have h : H y = y := H.injective (fixed (H y) eq)
  rw [h] at eq
  exact (mem_ball_zero_iff.mp hy).ne eq

theorem square_frame_isotopy : ∃ H : Plane ≃ₜ Plane,
    (∀ z, ‖H z‖ = 1 ↔ level true z = 0) ∧
    (∀ z, ‖H z‖ ≤ 4 ↔ ‖z‖ ≤ 4) ∧
    (∀ z, ‖z‖ = 4 → H z = z) ∧ IsotopicToId H := by
  let p : Plane := (0,1/2)
  have tri : Solid frameRegion p := by
    refine ⟨level_compact true,frame_convex,(frame_interior p).mpr ?_⟩
    norm_num [level_neg,phase,p]
  have sq : Solid (closedBall 0 1) p := by
    refine ⟨isCompact_closedBall _ _,convex_closedBall _ _,?_⟩
    rw [interior_closedBall _ one_ne_zero,mem_ball_zero_iff]
    norm_num [Prod.norm_def,p,Real.norm_eq_abs,max_lt_iff]
  have sep : Disjoint (sphere (0:Plane) 4) (closedBall 0 1) := by
    apply disjoint_left.mpr
    intro x hx hy
    rw [mem_sphere,dist_zero_right] at hx
    linarith [mem_closedBall_zero_iff.mp hy]
  obtain ⟨H,img,fixed,iso⟩ := attach_solid_isotopy tri sq (isCompact_sphere _ _) sep
  rw [union_eq_self_of_subset_left frame_subset] at img
  have fix : ∀ z, ‖z‖ = 4 → H z = z := by
    simpa only [mem_sphere,dist_zero_right] using fixed
  have mem (z : Plane) : ‖H z‖ ≤ 1 ↔ z ∈ frameRegion := by
    rw [← mem_closedBall_zero_iff,← img,H.injective.mem_set_image]
  refine ⟨H,?_,?_,fix,iso⟩
  · intro z
    have small : ‖H z‖ < 1 ↔ level true z < 0 := by
      rw [← mem_ball_zero_iff,← interior_closedBall (0 : Plane) one_ne_zero,← img,
          ← H.image_interior,H.injective.mem_set_image,frame_interior]
    have closed : ‖H z‖ ≤ 1 ↔ level true z ≤ 0 := mem z
    rw [le_iff_lt_or_eq] at closed
    exact ⟨fun h => ((closed.mp (.inr h)).eq_or_lt.resolve_right
      (fun lt => (small.mpr lt).ne h)),fun h => (closed.mpr h.le).resolve_left
      (fun lt => (small.mp lt).ne h)⟩
  · intro z
    have zero : ‖H 0‖ ≤ 1 := (mem 0).mpr (by norm_num [frame_mem])
    have inv : ‖H.symm 0‖ ≤ 1 := mem_closedBall_zero_iff.mp (frame_subset
      ((mem _).mp (by simp)))
    have fix' : ∀ x, ‖x‖ = 4 → H.symm x = x :=
      fun x hx => H.injective (by rw [H.apply_symm_apply,fix x hx])
    refine ⟨fun h => ?_,frame_outer H fix zero z⟩
    simpa using frame_outer H.symm fix' inv (H z) h

theorem square_frame : ∃ H : Plane ≃ₜ Plane,
    (∀ z, ‖H z‖ = 1 ↔ level true z = 0) ∧ ∀ z, ‖H z‖ ≤ 4 ↔ ‖z‖ ≤ 4 := by
  obtain ⟨H,rim,outer,_⟩ := square_frame_isotopy
  exact ⟨H,rim,outer⟩

end Db666.R3.Template

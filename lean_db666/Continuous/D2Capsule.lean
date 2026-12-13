import D2FiniteImage

/-!
# A band around one affine block

The union of equal closed balls along a segment is obtained by joining
the two endpoint balls. Both descriptions allow a segment of length zero.
The metric here is that of the product plane, with the maximum norm.
-/

open Set Metric
open scoped Pointwise unitInterval

namespace Db666.D2Geometry

open D2Plane

def thick (K : Set Plane) (r : ℝ) : Set Plane :=
  {q | ∃ p ∈ K, q ∈ closedBall p r}

def capsule (p q : Plane) (r : ℝ) : Set Plane :=
  {z | ∃ u ∈ closedBall p r, ∃ v ∈ closedBall q r, ∃ t ∈ Icc (0 : ℝ) 1,
    z = blend u v t}

private theorem offset_mem {p q : Plane} {r : ℝ} :
    q - p ∈ closedBall (0 : Plane) r ↔ q ∈ closedBall p r := by
  rw [mem_closedBall, dist_zero_right, mem_closedBall, dist_eq_norm]

private theorem translate_mem (p : Plane) {w : Plane} {r : ℝ}
    (hw : w ∈ closedBall (0 : Plane) r) : p + w ∈ closedBall p r := by
  rw [← offset_mem, add_sub_cancel_left]
  exact hw

theorem thick_eq_add (K : Set Plane) (r : ℝ) :
    thick K r = K + closedBall (0 : Plane) r := by
  ext z
  rw [Set.mem_add]
  constructor
  · rintro ⟨p, hp, hz⟩
    exact ⟨p, hp, z - p, offset_mem.mpr hz, add_sub_cancel p z⟩
  · rintro ⟨p, hp, w, hw, rfl⟩
    exact ⟨p, hp, translate_mem p hw⟩

theorem segment_eq_blend (p q : Plane) : segment ℝ p q = blend p q '' Icc 0 1 :=
  segment_eq_image ℝ p q

/-- Translating both endpoints by the same displacement gives one inclusion.
For the other, interpolate the endpoint displacements in the ball at zero. -/
theorem thick_segment (p q : Plane) (r : ℝ) :
    thick (segment ℝ p q) r = capsule p q r := by
  rw [thick_eq_add, segment_eq_blend]
  ext z
  rw [Set.mem_add]
  constructor
  · rintro ⟨_, ⟨t, ht, rfl⟩, w, hw, rfl⟩
    refine ⟨p + w, translate_mem p hw, q + w, translate_mem q hw, t, ht, ?_⟩
    apply Prod.ext <;> simp only [blend, Prod.fst_add, Prod.snd_add] <;> ring
  · rintro ⟨u, hu, v, hv, t, ht, rfl⟩
    refine ⟨blend p q t, ⟨t, ht, rfl⟩, blend (u - p) (v - q) t, ?_, ?_⟩
    · apply (convex_closedBall (0 : Plane) r).segment_subset (offset_mem.mpr hu)
        (offset_mem.mpr hv)
      rw [segment_eq_blend]
      exact ⟨t, ht, rfl⟩
    · apply Prod.ext <;> simp only [blend, Prod.fst_add, Prod.snd_add,
        Prod.fst_sub, Prod.snd_sub] <;> ring

theorem capsule_left (p q : Plane) (r : ℝ) : closedBall p r ⊆ capsule p q r := by
  rw [← thick_segment]
  exact fun _ hz => ⟨p, left_mem_segment ℝ p q, hz⟩

theorem capsule_right (p q : Plane) (r : ℝ) : closedBall q r ⊆ capsule p q r := by
  rw [← thick_segment]
  exact fun _ hz => ⟨q, right_mem_segment ℝ p q, hz⟩

theorem capsule_convex (p q : Plane) (r : ℝ) : Convex ℝ (capsule p q r) := by
  rw [← thick_segment, thick_eq_add]
  exact (convex_segment p q).add (convex_closedBall _ r)

theorem capsule_compact (p q : Plane) (r : ℝ) : IsCompact (capsule p q r) := by
  rw [← thick_segment, thick_eq_add, segment_eq_image]
  exact (isCompact_Icc.image (by fun_prop)).add (isCompact_closedBall _ r)

variable {f : I → Plane} {a b : I}

theorem LinearOn.image_eq_segment (h : LinearOn f a b) (hab : a ≤ b) :
    f '' Icc a b = segment ℝ (f a) (f b) := by
  rcases hab.eq_or_lt with rfl | lt
  · simp [segment_same]
  have den : 0 < (b : ℝ) - a := sub_pos.mpr lt
  rw [segment_eq_blend]
  ext p
  constructor
  · rintro ⟨z, hz, rfl⟩
    refine ⟨((z : ℝ) - a) / ((b : ℝ) - a), ?_, (h.blend_eq lt hz).symm⟩
    exact ⟨div_nonneg (sub_nonneg.mpr hz.1) den.le,
      (div_le_one den).mpr (sub_le_sub hz.2 le_rfl)⟩
  · rintro ⟨t, ht, rfl⟩
    have mem : (a : ℝ) + t * ((b : ℝ) - a) ∈ Icc (a : ℝ) (b : ℝ) :=
      ⟨le_add_of_nonneg_right (mul_nonneg ht.1 den.le), by
        have le := mul_le_of_le_one_left den.le ht.2
        linarith⟩
    let z : I := ⟨_, (Icc_subset_Icc a.2.1 b.2.2) mem⟩
    have hz : z ∈ Icc a b := mem
    refine ⟨z, hz, ?_⟩
    rw [h.blend_eq lt hz]
    dsimp [z]
    rw [add_sub_cancel_left, mul_div_cancel_right₀ _ den.ne']

theorem LinearOn.thick_eq (h : LinearOn f a b) (hab : a ≤ b) (r : ℝ) :
    thick (f '' Icc a b) r = capsule (f a) (f b) r := by
  rw [h.image_eq_segment hab, thick_segment]

end Db666.D2Geometry

import D2Locations

/-!
# Avoiding the seams of the eight perimeter stretches

Strict cone inequalities are needed only off the contact itself. Each
seam has horizontal coordinate at distance at least r from all three
vertices and vertical coordinate of absolute value r. Interior contacts
use the open-bank conclusion of piece_port instead.
-/

open Set Filter Topology
open scoped unitInterval

namespace Db666.D2Geometry

open D2Plane

structure StrictCones (g : I → Sphere) (t : I) : Prop where
  left : g t = ((-1, 0) : Plane) →
    ∀ᶠ z in 𝓝 t, z ≠ t → ∃ dx dy : ℝ, g z = ((-1 + dx, dy) : Plane) ∧ dx < |dy|
  right : g t = ((1, 0) : Plane) →
    ∀ᶠ z in 𝓝 t, z ≠ t → ∃ dx dy : ℝ, g z = ((1 + dx, dy) : Plane) ∧ -dx < |dy|
  hub : g t = ((0, 0) : Plane) →
    ∀ᶠ z in 𝓝 t, z ≠ t → ∃ dx dy : ℝ, g z = ((dx, dy) : Plane) ∧ |dx| < |dy|

theorem StrictCones.weak {g : I → Sphere} {t : I} (h : StrictCones g t) : Cones g t := by
  constructor
  · intro ht
    filter_upwards [h.left ht] with z hz
    by_cases he : z = t
    · exact ⟨0, 0, by simp [he, ht]⟩
    obtain ⟨dx, dy, hp, lt⟩ := hz he
    exact ⟨dx, dy, hp, lt.le⟩
  · intro ht
    filter_upwards [h.right ht] with z hz
    by_cases he : z = t
    · exact ⟨0, 0, by simp [he, ht]⟩
    obtain ⟨dx, dy, hp, lt⟩ := hz he
    exact ⟨dx, dy, hp, lt.le⟩
  · intro ht
    filter_upwards [h.hub ht] with z hz
    by_cases he : z = t
    · exact ⟨0, 0, by simp [he, ht]⟩
    obtain ⟨dx, dy, hp, lt⟩ := hz he
    exact ⟨dx, dy, hp, lt.le⟩

private theorem seam_coordinates {r x y : ℝ} (hr : 0 < r) (i : Fin 8)
    (h : ((x, y) : Plane) = breakPoint r i) :
    (x = -1 + r ∨ x = -r ∨ x = r ∨ x = 1 - r) ∧ |y| = r := by
  have cases8 : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by
    omega
  rcases cases8 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [breakPoint] at h <;> obtain ⟨rfl, rfl⟩ := h <;> simp [abs_of_pos hr]

private def InCone (p : Sphere) : Prop :=
  ∃ x y : ℝ, p = ((x, y) : Plane) ∧ (x + 1 < |y| ∨ 1 - x < |y| ∨ |x| < |y|)

private theorem InCone.avoids {p : Sphere} {r : ℝ} (h : InCone p)
    (hr : 0 < r) (hs : r < 1 / 2) (i : Fin 8) : p ≠ breakPoint r i := by
  obtain ⟨x, y, rfl, cone⟩ := h
  intro he
  obtain ⟨hx, hy⟩ := seam_coordinates hr i he
  rw [hy, abs_lt] at cone
  grind

theorem BankPort.avoids {x r q : ℝ} {p : Sphere} (h : BankPort x r q p)
    (hr : 0 < r) (i : Fin 8) : p ≠ breakPoint r i := by
  intro he
  unfold BankPort at h
  split at h <;> obtain ⟨⟨lo, hi⟩, ⟨rfl, _⟩ | ⟨rfl, _⟩⟩ := h
  all_goals
    have slots := (seam_coordinates hr i he).1
    grind

private theorem vertex_cone {g : I → Sphere} {t : I} {x : ℝ}
    (cone : StrictCones g t) (atVertex : x = -1 ∨ x = 1 ∨ x = 0)
    (ht : g t = ((x, (0 : ℝ)) : Plane)) :
    ∀ᶠ z in 𝓝 t, z ≠ t → InCone (g z) := by
  rcases atVertex with rfl | rfl | rfl
  · filter_upwards [cone.left ht] with z hz ne
    obtain ⟨dx, dy, he, lt⟩ := hz ne
    exact ⟨-1 + dx, dy, he, .inl (by linarith)⟩
  · filter_upwards [cone.right ht] with z hz ne
    obtain ⟨dx, dy, he, lt⟩ := hz ne
    exact ⟨1 + dx, dy, he, .inr (.inl (by linarith))⟩
  · filter_upwards [cone.hub ht] with z hz ne
    obtain ⟨x, y, he, lt⟩ := hz ne
    exact ⟨x, y, he, .inr (.inr lt)⟩

theorem no_seams {g : I → Sphere} {t : I} (rad : Radial g t) (cone : StrictCones g t) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ a b, Piece (height ∘ g) r t a b →
      ∀ z ∈ Icc a b, height (g z) = r → ∀ i : Fin 8, g z ≠ breakPoint r i := by
  have rise := radial_rise rad
  obtain ⟨x, hx, ht⟩ := (height_eq_zero _).mp rad.height_zero
  by_cases vertex : x = -1 ∨ x = 1 ∨ x = 0
  · have near := piece_near rise rad.height_zero (U := {z | z ≠ t → InCone (g z)})
      (vertex_cone cone vertex ht)
    filter_upwards [near, Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 2 by norm_num)]
      with r hn hr a b j z hz lev
    have ne : z ≠ t := by
      rintro rfl
      exact hr.1.ne (rad.height_zero.symm.trans lev)
    have h : InCone (g z) := by
      rcases (j.ports z hz).mp lev with ⟨rfl, _⟩ | ⟨rfl, _⟩
      · exact (hn _ _ j).1 ne
      · exact (hn _ _ j).2 ne
    exact h.avoids hr.1 hr.2
  have mid : x ∈ Ioo (-1 : ℝ) 0 ∪ Ioo 0 1 := by
    simp only [mem_union, mem_Ioo]
    obtain ⟨_, _⟩ := hx
    grind
  filter_upwards [piece_port rad.1 ht mid rise univ_mem, self_mem_nhdsWithin]
    with r h hr a b j z hz lev
  obtain ⟨_, _, port⟩ := h a b j z hz lev
  exact port.avoids hr

end Db666.D2Geometry

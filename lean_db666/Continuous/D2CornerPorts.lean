import D2Radial
import D2Perimeter
import D2Slices
import D2PortLimit

/-!
# D2-01. Ports at the three vertices of a straightened path

Near each vertex the incident branches stay in a prescribed cone. At
the two ends the cone includes the outward continuation of the path.
The inequalities are weak, so a port may coincide with a break point.
-/

open Set Filter Topology
open scoped unitInterval

namespace Db666.D2Geometry

open D2Plane

private theorem rectangle_level {x y r : ℝ} (hr : 0 < r) (hs : r < 1 / 2)
    (h : height ((x, y) : Plane) = r) :
    x ∈ Icc (-1 - r) (1 + r) ∧ y ∈ Icc (-r) r ∧
    (x = -1 - r ∨ x = 1 + r ∨ y = r ∨ y = -r) := by
  change min 1 (max (|x| - 1) |y|) = r at h
  have top (t : ℝ) : min 1 t = r ↔ t = r := by
    rw [min_eq_iff]
    grind
  have sides (a b : ℝ) : max a b = r ↔ a = r ∧ b ≤ r ∨ a ≤ r ∧ b = r := by
    rw [max_eq_iff]
    grind
  rw [top, sides, sub_eq_iff_eq_add, sub_le_iff_le_add, abs_le, abs_le,
    abs_eq (show 0 ≤ r + 1 by positivity), abs_eq hr.le] at h
  simp only [mem_Icc]
  grind

private theorem vertex_ports {g : I → Sphere} {t : I} {x : ℝ}
    (rise : LocalRise (height ∘ g) t) (hx : x ∈ Icc (-1 : ℝ) 1)
    (at_vertex : g t = ((x, (0 : ℝ)) : Plane))
    (C : ℝ → ℝ → Prop) (R : ℝ → Sphere → Prop)
    (germ : ∀ᶠ z in 𝓝 t, ∃ dx dy : ℝ, g z = ((x + dx, dy) : Plane) ∧ C dx dy)
    (level : ∀ {r dx dy : ℝ}, 0 < r → r < 1 / 2 → C dx dy →
      height ((x + dx, dy) : Plane) = r → R r ((x + dx, dy) : Plane)) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ a b, Piece (height ∘ g) r t a b →
      ∀ z ∈ Icc a b, height (g z) = r → R r (g z) := by
  have hz : (height ∘ g) t = 0 := (height_eq_zero _).mpr ⟨x, hx, at_vertex⟩
  let U := {z | ∃ dx dy : ℝ, g z = ((x + dx, dy) : Plane) ∧ C dx dy}
  have close := piece_near rise hz (U := U) germ
  filter_upwards [close, Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 2 by norm_num)]
    with r near hr a b j z hz' eq
  have hu : z ∈ U := by
    rcases (j.ports z hz').mp eq with ⟨rfl, _⟩ | ⟨rfl, _⟩
    · exact (near _ _ j).1
    · exact (near _ _ j).2
  obtain ⟨dx, dy, he, cone⟩ := hu
  rw [he] at eq ⊢
  exact level hr.1 hr.2 cone eq

/-- A left endpoint port belongs to the cap that closes the clockwise circuit. -/
theorem left_corner_ports {g : I → Sphere} {t : I}
    (rise : LocalRise (height ∘ g) t) (at_vertex : g t = ((-1, 0) : Plane))
    (germ : ∀ᶠ z in 𝓝 t, ∃ dx dy : ℝ, g z = ((-1 + dx, dy) : Plane) ∧ dx ≤ |dy|) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ a b, Piece (height ∘ g) r t a b →
      ∀ z ∈ Icc a b, height (g z) = r → g z ∈ stretch r 7 := by
  refine vertex_ports rise (x := -1) (by norm_num) at_vertex (fun dx dy => dx ≤ |dy|)
    (fun r p => p ∈ stretch r 7) germ ?_
  intro r dx dy hr hs cone level
  obtain ⟨hx, hy, boundary⟩ := rectangle_level hr hs level
  have bound : dx ≤ r := cone.trans (abs_le.mpr hy)
  have cap : -1 + dx ∈ Icc (-1 - r) (-1 + r) := ⟨hx.1, by linarith⟩
  refine ⟨(-1 + dx, dy), ?_, rfl⟩
  rcases boundary with h | h | h | h
  · exact Or.inl (Or.inr ⟨h, hy⟩)
  · linarith
  · exact Or.inr ⟨cap, h⟩
  · exact Or.inl (Or.inl ⟨cap, h⟩)

/-- The right endpoint cap runs from the top bank to the bottom bank. -/
theorem right_corner_ports {g : I → Sphere} {t : I}
    (rise : LocalRise (height ∘ g) t) (at_vertex : g t = ((1, 0) : Plane))
    (germ : ∀ᶠ z in 𝓝 t, ∃ dx dy : ℝ, g z = ((1 + dx, dy) : Plane) ∧ -dx ≤ |dy|) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ a b, Piece (height ∘ g) r t a b →
      ∀ z ∈ Icc a b, height (g z) = r → g z ∈ stretch r 3 := by
  refine vertex_ports rise (x := 1) (by norm_num) at_vertex (fun dx dy => -dx ≤ |dy|)
    (fun r p => p ∈ stretch r 3) germ ?_
  intro r dx dy hr hs cone level
  obtain ⟨hx, hy, boundary⟩ := rectangle_level hr hs level
  have bound : -dx ≤ r := cone.trans (abs_le.mpr hy)
  have cap : 1 + dx ∈ Icc (1 - r) (1 + r) := ⟨by linarith, hx.2⟩
  refine ⟨(1 + dx, dy), ?_, rfl⟩
  rcases boundary with h | h | h | h
  · linarith
  · exact Or.inl (Or.inr ⟨h, hy⟩)
  · exact Or.inl (Or.inl ⟨cap, h⟩)
  · exact Or.inr ⟨cap, h⟩

/-- At the hub the two sectors lie on opposite horizontal sides of the rectangle. -/
theorem hub_corner_ports {g : I → Sphere} {t : I}
    (rise : LocalRise (height ∘ g) t) (at_vertex : g t = ((0, 0) : Plane))
    (germ : ∀ᶠ z in 𝓝 t, ∃ dx dy : ℝ, g z = ((dx, dy) : Plane) ∧ |dx| ≤ |dy|) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ a b, Piece (height ∘ g) r t a b →
      ∀ z ∈ Icc a b, height (g z) = r → g z ∈ stretch r 1 ∨ g z ∈ stretch r 5 := by
  refine vertex_ports rise (x := 0) (by norm_num) at_vertex (fun dx dy => |dx| ≤ |dy|)
    (fun r p => p ∈ stretch r 1 ∨ p ∈ stretch r 5) (by simpa only [zero_add] using germ) ?_
  intro r dx dy hr hs cone level
  simp only [zero_add] at level ⊢
  obtain ⟨_, hy, boundary⟩ := rectangle_level hr hs level
  have cap : dx ∈ Icc (-r) r := abs_le.mp (cone.trans (abs_le.mpr hy))
  rcases boundary with h | h | h | h
  · linarith [cap.1]
  · linarith [cap.2]
  · exact Or.inl ⟨(dx, dy), ⟨cap, h⟩, rfl⟩
  · exact Or.inr ⟨(dx, dy), ⟨cap, h⟩, rfl⟩

end Db666.D2Geometry

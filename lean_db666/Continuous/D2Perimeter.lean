import D2Rectangle

/-!
# Eight stretches of the rectangular cut

The path is traversed from (-1, 0) to (1, 0) through the origin. In
clockwise order, the horizontal sides contain a forward and a returning
copy of each band, separated by the two sectors at the hub. Each end cap
includes the vertical side and the short horizontal pieces at its ends.
-/

namespace Db666.D2Plane

private def horizontal (lo hi y : ℝ) : Set Plane :=
  {p | p.1 ∈ Set.Icc lo hi ∧ p.2 = y}

private def vertical (x r : ℝ) : Set Plane :=
  {p | p.1 = x ∧ p.2 ∈ Set.Icc (-r) r}

def planeStretch (r : ℝ) (i : Fin 8) : Set Plane :=
  match i.val with
  | 0 => horizontal (-1 + r) (-r) r
  | 1 => horizontal (-r) r r
  | 2 => horizontal r (1 - r) r
  | 3 => horizontal (1 - r) (1 + r) r ∪ vertical (1 + r) r ∪
      horizontal (1 - r) (1 + r) (-r)
  | 4 => horizontal r (1 - r) (-r)
  | 5 => horizontal (-r) r (-r)
  | 6 => horizontal (-1 + r) (-r) (-r)
  | _ => horizontal (-1 - r) (-1 + r) (-r) ∪ vertical (-1 - r) r ∪
      horizontal (-1 - r) (-1 + r) r

def stretch (r : ℝ) (i : Fin 8) : Set Sphere :=
  ((↑) : Plane → Sphere) '' planeStretch r i

/-- The start of each stretch, so the endpoint of i is indexed by i + 1
in Fin 8, including the passage from the left cap back to the top bank. -/
noncomputable def breakPoint (r : ℝ) (i : Fin 8) : Sphere :=
  ((match i.val with
    | 0 => (-1 + r, r)
    | 1 => (-r, r)
    | 2 => (r, r)
    | 3 => (1 - r, r)
    | 4 => (1 - r, -r)
    | 5 => (r, -r)
    | 6 => (-r, -r)
    | _ => (-1 + r, -r)) : Plane)

private theorem coe_level (r : ℝ) (hr : 0 < r) (hr' : r < 1 / 2) (p : Plane) :
    height p = r ↔
      (p.1 = 1 + r ∨ p.1 = -1 - r) ∧ p.2 ∈ Set.Icc (-r) r ∨
      p.1 ∈ Set.Icc (-1 - r) (1 + r) ∧ (p.2 = r ∨ p.2 = -r) := by
  have top : ∀ t : ℝ, min 1 t = r ↔ t = r := by
    intro t
    rw [min_eq_iff]
    grind
  have sides (x y : ℝ) : max x y = r ↔ x = r ∧ y ≤ r ∨ x ≤ r ∧ y = r := by
    rw [max_eq_iff]
    grind
  rw [height_coe, top, sides, sub_eq_iff_eq_add, sub_le_iff_le_add, abs_le,
    abs_le, abs_eq (show 0 ≤ r + 1 by positivity), abs_eq hr.le]
  simp only [Set.mem_Icc]
  grind

private theorem indices (i : Fin 8) :
    i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by
  omega

theorem perimeter (r : ℝ) (hr : 0 < r) (hr' : r < 1 / 2) (x : Sphere) :
    height x = r ↔ ∃ i : Fin 8, x ∈ stretch r i := by
  induction x using OnePoint.rec with
  | infty =>
    have h : (1 : ℝ) ≠ r := by linarith
    simp [stretch, h]
  | coe p =>
    simp only [stretch, OnePoint.coe_injective.mem_set_image, coe_level r hr hr']
    constructor
    · rintro (⟨h | h, hy⟩ | ⟨hx, hy⟩)
      · exact ⟨3, Or.inl (Or.inr ⟨h, hy⟩)⟩
      · exact ⟨7, Or.inl (Or.inr ⟨h, hy⟩)⟩
      rcases le_total p.1 (-1 + r) with h₁ | h₁
      · rcases hy with h | h
        · exact ⟨7, Or.inr ⟨⟨hx.1, h₁⟩, h⟩⟩
        · exact ⟨7, Or.inl (Or.inl ⟨⟨hx.1, h₁⟩, h⟩)⟩
      rcases le_total p.1 (-r) with h₂ | h₂
      · rcases hy with h | h
        · exact ⟨0, ⟨h₁, h₂⟩, h⟩
        · exact ⟨6, ⟨h₁, h₂⟩, h⟩
      rcases le_total p.1 r with h₃ | h₃
      · rcases hy with h | h
        · exact ⟨1, ⟨h₂, h₃⟩, h⟩
        · exact ⟨5, ⟨h₂, h₃⟩, h⟩
      rcases le_total p.1 (1 - r) with h₄ | h₄
      · rcases hy with h | h
        · exact ⟨2, ⟨h₃, h₄⟩, h⟩
        · exact ⟨4, ⟨h₃, h₄⟩, h⟩
      rcases hy with h | h
      · exact ⟨3, Or.inl (Or.inl ⟨⟨h₄, hx.2⟩, h⟩)⟩
      · exact ⟨3, Or.inr ⟨⟨h₄, hx.2⟩, h⟩⟩
    · rintro ⟨i, hi⟩
      rcases indices i with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp [planeStretch, horizontal, vertical] at hi ⊢ <;> grind

theorem next_inter (r : ℝ) (hr : 0 < r) (hr' : r < 1 / 2) (i : Fin 8) :
    stretch r i ∩ stretch r (i + 1) = {breakPoint r (i + 1)} := by
  ext x
  induction x using OnePoint.rec with
  | infty => simp [stretch, breakPoint]
  | coe p =>
    simp only [Set.mem_inter_iff, Set.mem_singleton_iff, stretch,
      OnePoint.coe_injective.mem_set_image, breakPoint, OnePoint.coe_injective.eq_iff,
      Prod.ext_iff]
    rcases indices i with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      norm_num [planeStretch, horizontal, vertical, Fin.val_add] <;> grind

private theorem separated (r : ℝ) (hr : 0 < r) (hr' : r < 1 / 2)
    (i j : Fin 8) (h : i < j ∧ i + 1 ≠ j ∧ j + 1 ≠ i) :
    Disjoint (planeStretch r i) (planeStretch r j) := by
  apply Set.disjoint_left.mpr
  intro p hi hj
  rcases indices i with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases indices j with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals try exact absurd h (by decide)
  all_goals
    clear h
    simp [planeStretch, horizontal, vertical] at hi hj
    grind

theorem nonadjacent (r : ℝ) (hr : 0 < r) (hr' : r < 1 / 2) (i j : Fin 8)
    (hne : i ≠ j) (hnext : i + 1 ≠ j) (hprev : j + 1 ≠ i) :
    Disjoint (stretch r i) (stretch r j) := by
  apply Set.disjoint_image_of_injective OnePoint.coe_injective
  rcases lt_or_gt_of_ne hne with h | h
  · exact separated r hr hr' i j ⟨h, hnext, hprev⟩
  · exact (separated r hr hr' j i ⟨h, hprev, hnext⟩).symm

end Db666.D2Plane

import D2Branch

/-!
# Walking from a spine through a contact to a port

Each leg follows its original parametrization in either direction.
When the walk starts at the contact, the second leg occupies the full
interval. This keeps the initial germ nonconstant in the degenerate
case and prevents repeated visits to the starting point.
-/

open Set Filter Topology
open scoped unitInterval

namespace Db666.D2Geometry

open D2Plane

noncomputable section

private theorem slide_between (a b x : I) :
    AffineMap.lineMap (a : ℝ) (b : ℝ) (x : ℝ) ∈ uIcc (a : ℝ) (b : ℝ) := by
  rw [← segment_eq_uIcc]
  exact lineMap_mem_segment ℝ _ _ x.2

private def slide (a b x : I) : I :=
  ⟨AffineMap.lineMap (a : ℝ) (b : ℝ) (x : ℝ),
    uIcc_subset_Icc a.2 b.2 (slide_between a b x)⟩

private theorem slide_mem (a b x : I) : slide a b x ∈ uIcc a b := by
  rw [mem_uIcc]
  exact mem_uIcc.mp (slide_between a b x)

private theorem slide_continuous (a b : I) : Continuous (slide a b) :=
  (AffineMap.lineMap_continuous.comp continuous_subtype_val).subtype_mk _

private theorem slide_zero (a b : I) : slide a b 0 = a :=
  Subtype.ext (AffineMap.lineMap_apply_zero (k := ℝ) _ _)

private theorem slide_one (a b : I) : slide a b 1 = b :=
  Subtype.ext (AffineMap.lineMap_apply_one (k := ℝ) _ _)

private theorem slide_injective {a b : I} (hne : a ≠ b) : Function.Injective (slide a b) := by
  intro x y eq
  apply Subtype.ext
  exact AffineMap.lineMap_injective ℝ (Subtype.coe_ne_coe.mpr hne) (congrArg Subtype.val eq)

private theorem slide_ne {a b x : I} (hne : a ≠ b) (hx : x ≠ 0) : slide a b x ≠ a :=
  fun h => hx (slide_injective hne (h.trans (slide_zero a b).symm))

private def firstTime (x : I) : I := projIcc 0 1 zero_le_one (2 * (x : ℝ))
private def secondTime (x : I) : I := projIcc 0 1 zero_le_one (2 * (x : ℝ) - 1)

private theorem first_continuous : Continuous firstTime :=
  continuous_projIcc.comp (continuous_subtype_val.const_mul 2)

private theorem second_continuous : Continuous secondTime :=
  continuous_projIcc.comp ((continuous_subtype_val.const_mul 2).sub continuous_const)

private theorem first_zero : firstTime 0 = 0 :=
  projIcc_of_le_left zero_le_one (by norm_num)

private theorem second_one : secondTime 1 = 1 :=
  projIcc_of_right_le zero_le_one (by norm_num)

private theorem first_ne {x : I} (hx : x ≠ 0) : firstTime x ≠ 0 := by
  have pos : 0 < (x : ℝ) := unitInterval.pos_iff_ne_zero.mpr hx
  intro eq
  have le : 2 * (x : ℝ) ≤ 0 := (projIcc_eq_left zero_lt_one).mp eq
  linarith

/-- A walk along the spine s from m to i, followed by the arm f
from t to z. The first leg is omitted when m = i. -/
def walk (s : I → Plane) (m i : I) (f : I → Plane) (t z : I) : I → Plane :=
  if m = i then fun x => f (slide t z x)
  else fun x => if (x : ℝ) ≤ 1 / 2 then s (slide m i (firstTime x))
    else f (slide t z (secondTime x))

variable {s f : I → Plane} {m i t z : I} {d : Plane}

theorem walk_continuous (hs : Continuous s) (hf : Continuous f) (hit : s i = f t) :
    Continuous (walk s m i f t z) := by
  unfold walk
  split
  · exact hf.comp (slide_continuous t z)
  · refine Continuous.if_le
      (hs.comp ((slide_continuous m i).comp first_continuous))
      (hf.comp ((slide_continuous t z).comp second_continuous))
      continuous_subtype_val continuous_const ?_
    intro x hx
    have h₁ : firstTime x = 1 := projIcc_of_right_le zero_le_one (by linarith)
    have h₂ : secondTime x = 0 := projIcc_of_le_left zero_le_one (by linarith)
    simp only [h₁, h₂, slide_one, slide_zero, hit]

theorem walk_start (hit : s i = f t) : walk s m i f t z 0 = s m := by
  unfold walk
  split <;> dsimp only
  · rename_i same
    rw [slide_zero, same, hit]
  · rw [ite_eq_left (by norm_num), first_zero, slide_zero]

theorem walk_end (s : I → Plane) (m i : I) (f : I → Plane) (t z : I) :
    walk s m i f t z 1 = f z := by
  unfold walk
  split <;> dsimp only
  · rw [slide_one]
  · rw [ite_eq_right (by norm_num), second_one, slide_one]

theorem walk_range (s : I → Plane) (m i : I) (f : I → Plane) (t z : I) :
    range (walk s m i f t z) ⊆ s '' uIcc m i ∪ f '' uIcc t z := by
  apply range_subset_iff.mpr
  intro x
  unfold walk
  split
  · exact .inr ⟨_, slide_mem t z x, rfl⟩
  · dsimp only
    split
    · exact .inl ⟨_, slide_mem m i (firstTime x), rfl⟩
    · exact .inr ⟨_, slide_mem t z (secondTime x), rfl⟩

theorem walk_toward (htz : t ≠ z) (h₁ : m = i → StartsToward f t z d)
    (h₂ : m ≠ i → StartsToward s m i d) :
    StartsToward (walk s m i f t z) 0 1 d := by
  by_cases same : m = i
  · have tend : Tendsto (slide t z) (𝓝 0) (𝓝 t) := by
      simpa only [slide_zero] using (slide_continuous t z).tendsto 0
    filter_upwards [tend.eventually (h₁ same)] with x hx _ ne
    rw [walk, ite_eq_left same, slide_zero]
    exact hx (slide_mem t z x) (slide_ne htz ne)
  · have tend : Tendsto (slide m i ∘ firstTime) (𝓝 0) (𝓝 m) := by
      simpa only [Function.comp_apply, first_zero, slide_zero] using
        ((slide_continuous m i).comp first_continuous).tendsto 0
    have early : ∀ᶠ x : I in 𝓝 0, (x : ℝ) < 1 / 2 :=
      (continuous_subtype_val.tendsto (0 : I)).eventually_lt_const (by norm_num)
    filter_upwards [tend.eventually (h₂ same), early] with x hx he _ ne
    rw [walk, ite_eq_right same, ite_eq_left he.le, ite_eq_left (by norm_num),
      first_zero, slide_zero]
    exact hx (slide_mem m i (firstTime x)) (slide_ne same (first_ne ne))

theorem walk_root (hs : Function.Injective s) (hf : Function.Injective f)
    (htz : t ≠ z) (hit : s i = f t)
    (only : ∀ u ∈ uIcc m i, ∀ v ∈ uIcc t z, s u = f v → u = i ∧ v = t)
    {x : I} (hx : walk s m i f t z x = s m) : x = 0 := by
  by_contra ne
  by_cases same : m = i
  · rw [walk, ite_eq_left same, same, hit] at hx
    exact slide_ne htz ne (hf hx)
  · rw [walk, ite_eq_right same] at hx
    split at hx
    · exact slide_ne same (first_ne ne) (hs hx)
    · exact same (only m left_mem_uIcc _ (slide_mem t z (secondTime x)) hx.symm).1

end
end Db666.D2Geometry

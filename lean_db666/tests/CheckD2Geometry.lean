import D2Frames
import D2Scale
import D2CapOrder
import D2CapStar
import D2HubOrder
import D2Inversion

/-!
Concrete tests of D2-01 in the one-point compactification of the plane.
All points, rays and rotations are specified directly in the chart.
-/

open Set Filter Topology
open scoped unitInterval

namespace Db666.CheckD2Geometry

open D2Geometry D2Plane D2Corners

noncomputable section

def half : I := ⟨1 / 2, by norm_num⟩

def vertical (x v : ℝ) (z : I) : Sphere := ((x, ((z : ℝ) - half) * v) : Plane)

private theorem mid : 0 < half ∧ half < 1 := by
  change (0 : ℝ) < 1 / 2 ∧ (1 : ℝ) / 2 < 1
  norm_num

private theorem visits (x v : ℝ) (hv : v ≠ 0) : Alternates (vertical x v) half := by
  have before : ∃ᶠ z in 𝓝 half, (z : I).val - half < 0 := by
    apply frequently_iff.mpr
    intro U h
    obtain ⟨a, ha, sub⟩ := exists_Ioc_subset_of_mem_nhds h ⟨0, mid.1⟩
    obtain ⟨z, haz, hzt⟩ := exists_between ha
    exact ⟨z, sub ⟨haz, hzt.le⟩, sub_neg.mpr hzt⟩
  have after : ∃ᶠ z in 𝓝 half, 0 < (z : I).val - half := by
    apply frequently_iff.mpr
    intro U h
    obtain ⟨b, hb, sub⟩ := exists_Ico_subset_of_mem_nhds h ⟨1, mid.2⟩
    obtain ⟨z, htz, hzb⟩ := exists_between hb
    exact ⟨z, sub ⟨htz.le, hzb⟩, sub_pos.mpr htz⟩
  rcases lt_or_gt_of_ne hv with neg | pos
  · exact ⟨before.mono fun _ h => ⟨_, _, rfl, mul_pos_of_neg_of_neg h neg⟩,
      after.mono fun _ h => ⟨_, _, rfl, mul_neg_of_pos_of_neg h neg⟩⟩
  · exact ⟨after.mono fun _ h => ⟨_, _, rfl, mul_pos h pos⟩,
      before.mono fun _ h => ⟨_, _, rfl, mul_neg_of_neg_of_pos h pos⟩⟩

/-- The sign is read with the residual edge first. Each sufficiently small
radius admits an actual piece whose two ports meet the specified banks. -/
def Crossing (x v : ℝ) (s : Bool) (i j : Fin 8) : Prop :=
  Alternates (vertical x v) half ∧ Switch (vertical x v) half s ∧
  (0 < det (0, v) (1, 0) ↔ s = true) ∧
  (∀ᶠ r in 𝓝[>] (0 : ℝ), ∃ a b, Piece (height ∘ vertical x v) r half a b ∧
    vertical x v a ∈ stretch r i ∧ vertical x v b ∈ stretch r j)

private theorem check_vertical (x v : ℝ) (hx : x ∈ Ioo (-1) 0 ∪ Ioo 0 1) (hv : v ≠ 0) :
    Crossing x v (decide (v < 0)) (bankIndex x (decide (v < 0)))
      (bankIndex x (!decide (v < 0))) := by
  have cont : Continuous (vertical x v) :=
    OnePoint.continuous_coe.comp (continuous_const.prodMk
      ((continuous_subtype_val.sub continuous_const).mul continuous_const))
  have atHalf : vertical x v half = ((x, 0) : Plane) := by simp [vertical]
  have rad : Radial (vertical x v) half := by
    refine ⟨cont.continuousAt, x, ?_, atHalf, ?_, ?_⟩
    · rcases hx with h | h
      · exact ⟨h.1.le, h.2.le.trans zero_le_one⟩
      · exact ⟨neg_one_lt_zero.le.trans h.1.le, h.2.le⟩
    · intro _
      refine ⟨1, mid.2, 0, v, fun z => (z : ℝ) - half, Or.inl hv, sub_self _, ?_, ?_⟩
      · exact fun _ _ _ _ lt => sub_lt_sub_right (α := ℝ) lt _
      · intro z _
        simp [vertical]
    · intro _
      refine ⟨0, mid.1, 0, -v, fun z => (half : ℝ) - (z : I).val,
        Or.inl (neg_ne_zero.mpr hv), sub_self _, ?_, ?_⟩
      · exact fun _ _ _ _ lt => sub_lt_sub_left (α := ℝ) lt _
      · intro z _
        simp [vertical, ← neg_mul, neg_sub]
  have alt := visits x v hv
  obtain ⟨s, sw, _⟩ := switch_of_alternates rad atHalf hx mid alt
  have sign : s = decide (v < 0) := by
    unfold Switch at sw
    obtain ⟨a, ha, sub⟩ := exists_Ioc_subset_of_mem_nhds sw ⟨0, mid.1⟩
    obtain ⟨z, haz, hzt⟩ := exists_between ha
    have side := sub (show z ∈ Ioc a half from ⟨haz, hzt.le⟩) hzt.ne
    rw [ite_eq_left hzt, vertical, upper_coe_iff] at side
    have neg : (z : ℝ) - half < 0 := sub_neg.mpr hzt
    apply Bool.eq_iff_iff.mpr
    rw [← side, decide_eq_true_eq, mul_pos_iff]
    simp [neg, neg.not_gt]
  subst s
  have pos : ∀ z ∈ Icc (0 : I) 1, z ≠ half → 0 < height (vertical x v z) := by
    intro z _ ne
    rw [vertical, height_coe]
    exact lt_min zero_lt_one (lt_max_of_lt_right (abs_pos.mpr
      (mul_ne_zero (sub_ne_zero.mpr (fun e => ne (Subtype.ext e))) hv)))
  have pieces := window (height_continuous.comp cont) mid.1.le mid.2.le
    rad.height_zero pos (radial_rise rad)
  refine ⟨alt, sw, by simp [det], ?_⟩
  filter_upwards [pieces, switch_ports rad atHalf hx mid sw] with r win ports
  obtain ⟨w⟩ := win
  have j := w.piece id id
  exact ⟨_, _, j, ports _ _ j⟩

theorem opposite_crossings :
    Crossing (-1 / 2) 1 false 6 0 ∧ Crossing (1 / 2) (-1) true 2 4 := by
  constructor
  · have h := check_vertical (-1 / 2) 1 (by norm_num) (by norm_num)
    norm_num [bankIndex] at h ⊢
    exact h
  · have h := check_vertical (1 / 2) (-1) (by norm_num) (by norm_num)
    norm_num [bankIndex] at h ⊢
    exact h

#print axioms opposite_crossings

/-- An orientation-preserving shear and dilation multiply each determinant by three. -/
def frame : PositiveFrame := ⟨(3 / 2, -1 / 3), (0, 2), by norm_num [det]⟩

example :
    det (frame.map (0, 1)) (frame.map (1, 0)) = -3 ∧
    det (frame.map (0, -1)) (frame.map (1, 0)) = 3 ∧
    det (frame.map (1, 0)) (frame.map (0, 1)) = 3 ∧
    det (frame.map (1, 0)) (frame.map (0, -1)) = -3 := by
  simp only [PositiveFrame.det_map]
  norm_num [frame, det]

example : Switch (verticalScale 2 (by norm_num) ∘ vertical (-1 / 2) 1) half false :=
  opposite_crossings.1.2.1.scale 2 (by norm_num)

/-- The diagonal ray initially hits a shared endpoint. Doubling its vertical
coordinate moves the intersection at the same height inside the hub sector. -/
example :
    let p : Sphere := ((1 / 4, 1 / 4) : Plane)
    let q := verticalScale 2 (by norm_num) ((1 / 8, 1 / 8) : Plane)
    p = breakPoint (1 / 4) 2 ∧ p ∈ stretch (1 / 4) 1 ∧ p ∈ stretch (1 / 4) 2 ∧
    q ∈ stretch (1 / 4) 1 ∧ q ∉ stretch (1 / 4) 2 ∧
    ∀ i : Fin 8, q ≠ breakPoint (1 / 4) i := by
  dsimp only
  rw [verticalScale_coe, show (2 : ℝ) * (1 / 8) = 1 / 4 by norm_num]
  refine ⟨rfl, ⟨_, ⟨?_, rfl⟩, rfl⟩, ⟨_, ⟨?_, rfl⟩, rfl⟩, ⟨_, ⟨?_, rfl⟩, rfl⟩, ?_, ?_⟩
  · norm_num
  · norm_num
  · norm_num
  · rw [stretch, OnePoint.coe_injective.mem_set_image]
    exact fun h => (show ¬(1 / 4 : ℝ) ≤ 1 / 8 by norm_num) h.1.1
  · intro i
    have eq : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by
      omega
    rcases eq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num [breakPoint]

/-- The three cap sides occur in clockwise order. Swapping either comparison
fails, and a half-turn gives the same keys at the opposite endpoint. -/
example :
    let p : Plane := (1 / 2, -1)
    let q : Plane := (-1, 1 / 4)
    let u : Plane := (-1 / 3, 1)
    capKey p = 1 / 2 ∧ capKey q = 13 / 4 ∧ capKey u = 14 / 3 ∧
    RayCW p q ∧ RayCW q u ∧ ¬RayCW q p ∧ ¬RayCW u q ∧
    capKey (capFrame 1 (-p)) = capKey (capFrame (-1) p) := by
  intro p q u
  have hp : Cap p := by norm_num [Cap, p, max_def]
  have hq : Cap q := by norm_num [Cap, q, max_def]
  have hu : Cap u := by norm_num [Cap, u, max_def]
  rw [← capKey_lt_iff hp hq, ← capKey_lt_iff hq hu, ← capKey_lt_iff hq hp,
    ← capKey_lt_iff hu hq]
  norm_num [capFrame, capKey, p, q, u]

def rays : Nat → Plane
  | 0 => (-1, 0)
  | 1 => (-1 / 2, 1)
  | 2 => (1 / 2, 1)
  | 3 => (1, 0)
  | 4 => (1 / 2, -1)
  | _ => (-1 / 2, -1)

def rot : List Nat := [3, 2, 1, 0, 5, 4]

private theorem hub : HubRays rot 0 3 rays := by
  refine ⟨by decide, by decide, by decide, rfl, rfl, ?_, ?_, ?_⟩
  · intro i hi h₀ h₃
    simp [rot] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num [rays, max_def] at *
  · intro i hi h₀ h₃
    simp [rot] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num [rays] at *
  · change [5, 4, 3, 2, 1].Pairwise (fun i j => RayCW (-(rays j)) (-(rays i)))
    norm_num [List.pairwise_cons, rays, RayCW]

/-- The clockwise scan starts in the middle of the stored list. The top
sector has increasing abscissas, the bottom sector decreasing ones. -/
example :
    splitCornerU rot 0 3 = ([1, 2], [4, 5]) ∧
    splitCornerU rot 3 0 = ([4, 5], [1, 2]) ∧
    (rays 1).1 < (rays 2).1 ∧ (rays 5).1 < (rays 4).1 ∧
    ↑((1 / 4 : ℝ) • rays 1) ∈ stretch (1 / 4) 1 ∧
    ↑((1 / 4 : ℝ) • rays 4) ∈ stretch (1 / 4) 5 := by
  have top : [1, 2].Pairwise (fun i j => (rays i).1 < (rays j).1) := hub.top_order
  have bot : [4, 5].Pairwise (fun i j => (rays j).1 < (rays i).1) := hub.bottom_order
  have port (i : Nat) := hub.port_membership (r := 1 / 4) (i := i) (by norm_num)
  exact ⟨rfl, rfl, (List.pairwise_cons.mp top).1 2 (by decide),
    (List.pairwise_cons.mp bot).1 5 (by decide),
    (port 1 (by decide)).2.1.mp (by decide),
    (port 4 (by decide)).2.2.mp (by decide)⟩

/-- In the maximum norm, the interior point maps outside the square and
the next inversion returns to the original point. -/
example : invert (1 / 2, -1 / 4) = (2, -1) ∧ invert (2, -1) = (1 / 2, -1 / 4) ∧
    outward (1, -1 / 2) = ((1, -1 / 2) : Plane) := by
  have e : invert (1 / 2, -1 / 4) = (2, -1) := by
    ext <;> norm_num [invert, Prod.norm_def, Real.norm_eq_abs, max_def]
  refine ⟨e, e ▸ invert_involutive (1 / 2, -1 / 4), outward_unit ?_⟩
  norm_num [Prod.norm_def, Real.norm_eq_abs, max_def]

end
end Db666.CheckD2Geometry

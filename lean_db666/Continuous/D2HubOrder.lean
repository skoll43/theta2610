import D2NoSeams
import D2CapOrder
import Db666Verify.D2Corners

/-!
# The two sectors at the common vertex of the cut edges

The first cut edge points left from the hub, so a half-turn sends its ray
to the reference direction of RayCW. Reverse the counterclockwise rotation
after that edge, then split at the other cut edge. The determinant recovers
the order on the horizontal stretches of the shrinking rectangle.
-/

namespace Db666.D2Geometry

open D2Plane D2Corners

variable {α : Type} [DecidableEq α]

/-- The graph rotation and the normalized rays of an oriented hub chart.
The counterclockwise list starts just after the reference ray and wraps
around to the prefix that precedes it. -/
structure HubRays (rot : List α) (e₁ e₂ : α) (p : α → Plane) : Prop where
  nodup : rot.Nodup
  first : e₁ ∈ rot
  second : e₂ ∈ rot
  left : p e₁ = (-1, 0)
  right : p e₂ = (1, 0)
  unit : ∀ i ∈ rot, i ≠ e₁ → i ≠ e₂ → max |(p i).1| |(p i).2| = 1
  cone : ∀ i ∈ rot, i ≠ e₁ → i ≠ e₂ → |(p i).1| < |(p i).2|
  ccw : (rot.drop (rot.idxOf e₁ + 1) ++ rot.take (rot.idxOf e₁)).Pairwise
    (fun i j => RayCW (-(p j)) (-(p i)))

namespace HubRays

variable {rot : List α} {e₁ e₂ : α} {p : α → Plane}

theorem distinct (h : HubRays rot e₁ e₂ p) : e₁ ≠ e₂ := by
  rintro rfl
  have eq := congrArg Prod.fst (h.left.symm.trans h.right)
  norm_num at eq

theorem clockwise (h : HubRays rot e₁ e₂ p) :
    (cornerListCW rot e₁).Pairwise (fun i j => RayCW (-(p i)) (-(p j))) := by
  unfold cornerListCW
  rw [← List.reverse_append, List.pairwise_reverse]
  exact h.ccw

private theorem sectors (h : HubRays rot e₁ e₂ p) :
    (sector rot e₁ e₂ ++ e₂ :: sector rot e₂ e₁).Pairwise
      (fun i j => RayCW (-(p i)) (-(p j))) := by
  rw [← split_cycle h.nodup h.first h.second h.distinct]
  exact h.clockwise

theorem vertical (h : HubRays rot e₁ e₂ p) {i : α}
    (hi : i ∈ rot ∧ i ≠ e₁ ∧ i ≠ e₂) :
    |(p i).2| = 1 ∧ |(p i).1| < 1 := by
  obtain ⟨hi, ha, hb⟩ := hi
  have hu := h.unit i hi ha hb
  have hc := h.cone i hi ha hb
  rw [max_eq_right hc.le] at hu
  exact ⟨hu, hc.trans_eq hu⟩

private theorem before_right (q : Plane) :
    RayCW (-q) (-((1, 0) : Plane)) ↔ 0 < q.2 := by
  rcases q with ⟨x, y⟩
  change RayCW (-x, -y) (-1, -(0 : ℝ)) ↔ 0 < y
  simp [RayCW]

private theorem after_right (q : Plane) :
    RayCW (-((1, 0) : Plane)) (-q) ↔ q.2 < 0 := by
  rcases q with ⟨x, y⟩
  change RayCW (-1, -(0 : ℝ)) (-x, -y) ↔ y < 0
  simp [RayCW]
  grind

private theorem top_sign (h : HubRays rot e₁ e₂ p) {i : α} (hi : i ∈ sector rot e₁ e₂) :
    (p i).2 = 1 := by
  have prior := (List.pairwise_append.mp h.sectors).2.2 i hi e₂ (List.mem_cons_self ..)
  rw [h.right, before_right] at prior
  have hu := (h.vertical ((split_coverage h.nodup h.first h.second h.distinct).mp (.inl hi))).1
  rwa [abs_of_pos prior] at hu

private theorem bottom_sign (h : HubRays rot e₁ e₂ p) {i : α} (hi : i ∈ sector rot e₂ e₁) :
    (p i).2 = -1 := by
  have later := (List.pairwise_cons.mp (List.pairwise_append.mp h.sectors).2.1).1 i hi
  rw [h.right, after_right] at later
  have hu := (h.vertical ((split_coverage h.nodup h.first h.second h.distinct).mp (.inr hi))).1
  rw [abs_of_neg later] at hu
  exact neg_eq_iff_eq_neg.mp hu

theorem top_iff (h : HubRays rot e₁ e₂ p) (i : α) :
    i ∈ (splitCornerU rot e₁ e₂).1 ↔ i ∈ rot ∧ i ≠ e₁ ∧ i ≠ e₂ ∧ (p i).2 = 1 := by
  have all := split_coverage (e := i) h.nodup h.first h.second h.distinct
  constructor
  · intro hi
    obtain ⟨mem, a, b⟩ := all.mp (.inl hi)
    exact ⟨mem, a, b, h.top_sign hi⟩
  · rintro ⟨mem, a, b, hy⟩
    rcases all.mpr ⟨mem, a, b⟩ with up | low
    · exact up
    · linarith [h.bottom_sign low]

theorem bottom_iff (h : HubRays rot e₁ e₂ p) (i : α) :
    i ∈ (splitCornerU rot e₁ e₂).2 ↔ i ∈ rot ∧ i ≠ e₁ ∧ i ≠ e₂ ∧ (p i).2 = -1 := by
  have all := split_coverage (e := i) h.nodup h.first h.second h.distinct
  constructor
  · intro hi
    obtain ⟨mem, a, b⟩ := all.mp (.inr hi)
    exact ⟨mem, a, b, h.bottom_sign hi⟩
  · rintro ⟨mem, a, b, hy⟩
    rcases all.mpr ⟨mem, a, b⟩ with up | low
    · linarith [h.top_sign up]
    · exact low

/-- At radius r the normalized direction meets the open horizontal
interval of exactly the stretch selected by the corresponding scan. -/
theorem port_membership (h : HubRays rot e₁ e₂ p) {r : ℝ} (hr : 0 < r) {i : α}
    (hi : i ∈ rot ∧ i ≠ e₁ ∧ i ≠ e₂) :
    (r • p i).1 ∈ Set.Ioo (-r) r ∧
    (i ∈ (splitCornerU rot e₁ e₂).1 ↔ ↑(r • p i) ∈ stretch r 1) ∧
    (i ∈ (splitCornerU rot e₁ e₂).2 ↔ ↑(r • p i) ∈ stretch r 5) := by
  have hx : |(r • p i).1| < r := by
    rw [Prod.smul_fst, smul_eq_mul, abs_mul, abs_of_pos hr]
    exact mul_lt_of_lt_one_right hr (h.vertical hi).2
  have inside := Set.Ioo_subset_Icc_self (abs_lt.mp hx)
  refine ⟨abs_lt.mp hx, ?_, ?_⟩
  · rw [h.top_iff, stretch, OnePoint.coe_injective.mem_set_image]
    change _ ↔ (r • p i).1 ∈ Set.Icc (-r) r ∧ r * (p i).2 = r
    rw [and_iff_right hi.1, and_iff_right hi.2.1, and_iff_right hi.2.2,
      and_iff_right inside, mul_eq_left₀ hr.ne']
  · rw [h.bottom_iff, stretch, OnePoint.coe_injective.mem_set_image]
    change _ ↔ (r • p i).1 ∈ Set.Icc (-r) r ∧ r * (p i).2 = -r
    rw [and_iff_right hi.1, and_iff_right hi.2.1, and_iff_right hi.2.2,
      and_iff_right inside, ← mul_neg_one r, mul_right_inj' hr.ne']

private theorem det {x y : Plane} (h : RayCW (-x) (-y)) (same : x.2 = y.2) :
    x.1 * y.2 - x.2 * y.1 < 0 := by
  change (-x.2 < 0 ∧ 0 ≤ -y.2) ∨
    ((-x.2 < 0 ↔ -y.2 < 0) ∧ -x.1 * -y.2 - -x.2 * -y.1 < 0) at h
  rcases h with ⟨hx, hy⟩ | ⟨_, d⟩
  · exact False.elim ((not_lt_of_ge hy) (same ▸ hx))
  · simpa only [neg_mul_neg] using d

/-- On the upper sector, clockwise order is increasing horizontal coordinate. -/
theorem top_order (h : HubRays rot e₁ e₂ p) :
    (splitCornerU rot e₁ e₂).1.Pairwise (fun i j => (p i).1 < (p j).1) := by
  apply List.Pairwise.imp_of_mem _ (List.pairwise_append.mp h.sectors).1
  intro i j hi hj cw
  have d := det cw ((h.top_sign hi).trans (h.top_sign hj).symm)
  rw [h.top_sign hi, h.top_sign hj, mul_one, one_mul] at d
  exact sub_neg.mp d

/-- On the lower sector the traversal runs back towards the left. -/
theorem bottom_order (h : HubRays rot e₁ e₂ p) :
    (splitCornerU rot e₁ e₂).2.Pairwise (fun i j => (p j).1 < (p i).1) := by
  have low := (List.pairwise_cons.mp (List.pairwise_append.mp h.sectors).2.1).2
  apply List.Pairwise.imp_of_mem _ low
  intro i j hi hj cw
  have d := det cw ((h.bottom_sign hi).trans (h.bottom_sign hj).symm)
  rw [h.bottom_sign hi, h.bottom_sign hj] at d
  linarith

end HubRays
end Db666.D2Geometry

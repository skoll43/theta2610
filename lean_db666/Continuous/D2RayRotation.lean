import D2CapOrder
import Db666Verify.D2Corners
import D2Scale

/-!
# From the exterior rotation to the cap order

At either end use coordinates in which the reference ray points right.
The other directions are read counterclockwise after that ray. Scaling
the vertical coordinate and normalizing each ray to meet the cap preserve
the angular comparisons. The clockwise list therefore has increasing keys.
-/

namespace Db666.D2Geometry

open D2Plane D2Corners

/-- The sign of each ordinate is unchanged and the determinant gains a
single positive factor. -/
theorem rayCW_verticalScale {M : ℝ} (hm : 0 < M) (p q : Plane) :
    RayCW (p.1, M * p.2) (q.1, M * q.2) ↔ RayCW p q := by
  simp only [RayCW, (verticalScale_sign M hm p.2).2.2,
    (verticalScale_sign M hm q.2).2.2, mul_nonneg_iff_of_pos_left hm]
  rw [mul_left_comm p.1 M q.2, mul_assoc M p.2 q.1, ← mul_sub,
    (verticalScale_sign M hm _).2.2]

theorem capKey_scaled_lt_iff {M : ℝ} (hm : 0 < M) {p p' q q' : Plane}
    (hq : Cap q ∧ ∃ s : ℝ, 0 < s ∧ q = s • (p.1, M * p.2))
    (hq' : Cap q' ∧ ∃ s : ℝ, 0 < s ∧ q' = s • (p'.1, M * p'.2)) :
    capKey q < capKey q' ↔ RayCW p p' := by
  obtain ⟨hc, s, hs, rfl⟩ := hq
  obtain ⟨hc', t, ht, rfl⟩ := hq'
  rw [capKey_lt_iff hc hc', rayCW_scale hs ht, rayCW_verticalScale hm]

variable {α : Type} [DecidableEq α]

/-- Cut the counterclockwise cycle at the reference germ and omit it. -/
def afterRefCCW (rot : List α) (ref : α) : List α :=
  let i := rot.idxOf ref
  rot.drop (i + 1) ++ rot.take i

theorem afterRefCCW_reverse (rot : List α) (ref : α) :
    (afterRefCCW rot ref).reverse = cornerListCW rot ref := by
  simp only [afterRefCCW, List.reverse_append, cornerListCW]

variable {rot : List α} {ref : α} {p q : α → Plane} {M : ℝ}

theorem corner_capKey_pairwise (nd : rot.Nodup) (href : ref ∈ rot)
    (hrot : (afterRefCCW rot ref).Pairwise (fun i j => RayCW (p j) (p i)))
    (hm : 0 < M)
    (hq : ∀ i ∈ rot, i ≠ ref → Cap (q i) ∧
      ∃ s : ℝ, 0 < s ∧ q i = s • ((p i).1, M * (p i).2)) :
    (cornerListCW rot ref).Pairwise (fun i j => capKey (q i) < capKey (q j)) := by
  have hcw : (cornerListCW rot ref).Pairwise (fun i j => RayCW (p i) (p j)) := by
    rwa [← afterRefCCW_reverse, List.pairwise_reverse]
  apply hcw.imp_of_mem
  intro i j hi hj
  obtain ⟨hi', hir⟩ := (mem_corner_iff nd href).mp hi
  obtain ⟨hj', hjr⟩ := (mem_corner_iff nd href).mp hj
  exact (capKey_scaled_lt_iff hm (hq i hi' hir) (hq j hj' hjr)).mpr

theorem corner_capKey_lt_iff (nd : rot.Nodup) (href : ref ∈ rot)
    (hrot : (afterRefCCW rot ref).Pairwise (fun i j => RayCW (p j) (p i)))
    (hm : 0 < M)
    (hq : ∀ i ∈ rot, i ≠ ref → Cap (q i) ∧
      ∃ s : ℝ, 0 < s ∧ q i = s • ((p i).1, M * (p i).2))
    {i j : α} (hi : i ∈ cornerListCW rot ref) (hj : j ∈ cornerListCW rot ref) :
    capKey (q i) < capKey (q j) ↔
      (cornerListCW rot ref).idxOf i < (cornerListCW rot ref).idxOf j := by
  have h := List.pairwise_iff_getElem.mp (corner_capKey_pairwise nd href hrot hm hq)
  have step {a b : α} (ha : a ∈ cornerListCW rot ref) (hb : b ∈ cornerListCW rot ref)
      (hab : (cornerListCW rot ref).idxOf a < (cornerListCW rot ref).idxOf b) :
      capKey (q a) < capKey (q b) := by
    simpa only [List.getElem_idxOf] using
      h _ _ (List.idxOf_lt_length_iff.mpr ha) (List.idxOf_lt_length_iff.mpr hb) hab
  refine ⟨fun hlt => ?_, step hi hj⟩
  rcases lt_trichotomy ((cornerListCW rot ref).idxOf i) ((cornerListCW rot ref).idxOf j)
    with hlt' | heq | hgt
  · exact hlt'
  · obtain rfl := (List.idxOf_inj hi).mp heq
    exact (lt_irrefl _ hlt).elim
  · exact (hlt.asymm (step hj hi hgt)).elim

end Db666.D2Geometry

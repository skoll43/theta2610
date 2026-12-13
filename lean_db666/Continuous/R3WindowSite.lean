import R3Window
import R3SixEnds
import R3ArcMatch

/-!
# Gluing an exact square trace to its exterior

The two original crossings of each of the three marked edges already
belong to the central trace. Uniqueness of their contacts ensures that
the remaining six branches cannot intersect outside the square.
-/

open Set
open scoped unitInterval

namespace Db666.R3

open D2Geometry D2Plane SphereReduction Theta2610Encoder Template

variable {U : Drawing} {A : Chart U} {t : Triple} {J : Plane ≃ₜ Plane}

namespace Window

variable (W : Window A t J)

theorem cross_inside (ht : t.Valid) {i j : Strand} (ne : i ≠ j) :
    (Concrete.parameters U).crossingParameter _ _ (ht.cross ne) ∈ Icc (W.lo i) (W.hi i) := by
  let z := time true i j
  let p := J (strand true i z)
  have pi : p ∈ A.path (label t i) '' Icc (W.lo i) (W.hi i) := by
    rw [← W.central]
    exact ⟨_,mem_range_self z,rfl⟩
  have pj : p ∈ A.path (label t j) '' Icc (W.lo j) (W.hi j) := by
    rw [← W.central]
    exact ⟨_,mem_range_self z,
      congrArg J ((crossing_iff true ne z z).mpr ⟨rfl,rfl⟩).symm⟩
  obtain ⟨s,hs,es⟩ := pi
  obtain ⟨u,_,eu⟩ := pj
  rw [Patch.time_from_meet A (ht.cross ne) (es.trans eu.symm)]
  exact hs

private noncomputable def branchTime (i : Strand) (d : Bool) : I → I :=
  chordTime (if d then 1 else 0) (if d then W.hi i else W.lo i)

private theorem branch_left (i : Strand) {s : I} (hs : s < 1) :
    W.branchTime i false s < W.lo i :=
  ((chordTime_mono 0 (W.lo i)).mpr (W.left i) hs).trans_eq (chordTime_one ..)

private theorem branch_right (i : Strand) {s : I} (hs : s < 1) :
    W.hi i < W.branchTime i true s :=
  (chordTime_one 1 (W.hi i)).symm.trans_lt ((chordTime_anti 1 (W.hi i)).mpr (W.right i) hs)

private theorem outside_time (i : Strand) (d : Bool) {s : I} (hs : s < 1) :
    W.branchTime i d s ∉ Icc (W.lo i) (W.hi i) := by
  cases d
  · exact fun h => (W.branch_left i hs).not_ge h.1
  · exact fun h => (W.branch_right i hs).not_ge h.2

private theorem branch_only (i : Strand) (d q : Bool) {s u : I} (hs : s < 1) (hu : u < 1)
    (eq : W.branchTime i d s = W.branchTime i q u) : d = q ∧ s = u := by
  cases d <;> cases q
  · exact ⟨rfl, chordTime_injective (W.left i).ne eq⟩
  · exact (((W.branch_left i hs).trans ((W.ordered i).trans
      (W.branch_right i hu))).ne eq).elim
  · exact (((W.branch_left i hu).trans ((W.ordered i).trans
      (W.branch_right i hs))).ne' eq).elim
  · exact ⟨rfl, chordTime_injective (W.right i).ne' eq⟩

noncomputable def exterior (ht : t.Valid) : Exterior J where
  chart := J.continuous.continuousOn
  embedding := J.injective.injOn
  arm i d := A.path (label t i) ∘ W.branchTime i (W.π i d)
  continuous i d := (A.continuous _).comp (chordTime_continuous ..)
  ends i d := by
    rw [Function.comp_apply, branchTime, chordTime_one]
    exact W.ends i d
  outside i d s hs := fun mem =>
    W.outside_time i (W.π i d) hs ((W.inside i _).mp mem)
  separate i d s j q u hs hu eq := by
    have same : i = j := by
      by_contra ne
      have mid := W.cross_inside ht ne
      rw [Patch.time_from_meet A (ht.cross ne) (s := W.branchTime i (W.π i d) s)
        (u := W.branchTime j (W.π j q) u) eq] at mid
      exact W.outside_time i _ hs mid
    subst j
    obtain ⟨ds,su⟩ := W.branch_only i (W.π i d) (W.π i q) hs hu (A.injective _ eq)
    exact ⟨rfl,(W.π i).injective ds,su⟩

theorem exterior_range (ht : t.Valid) (i : Strand) :
    range (A.path (label t i)) = range ((W.exterior ht).path true i) := by
  let E := W.exterior ht
  have branch (d : Bool) : range (A.path (label t i) ∘ W.branchTime i d) ⊆
      range (E.path true i) := by
    rintro _ ⟨s,rfl⟩
    obtain ⟨q,rfl⟩ := (W.π i).surjective d
    exact ⟨_, E.path_side true i q s⟩
  apply Subset.antisymm
  · rintro _ ⟨s,rfl⟩
    rcases le_or_gt s (W.lo i) with left | left
    · apply branch false
      change A.path _ s ∈ range (A.path _ ∘ chordTime 0 (W.lo i))
      rw [range_comp, chordTime_range, uIcc_of_le unitInterval.nonneg']
      exact ⟨s,⟨unitInterval.nonneg',left⟩,rfl⟩
    rcases le_or_gt (W.hi i) s with right | right
    · apply branch true
      change A.path _ s ∈ range (A.path _ ∘ chordTime 1 (W.hi i))
      rw [range_comp, chordTime_range, uIcc_of_ge unitInterval.le_one']
      exact ⟨s,⟨right,unitInterval.le_one'⟩,rfl⟩
    have mem : A.path (label t i) s ∈ J '' range (strand true i) := by
      rw [W.central]
      exact ⟨s,⟨left.le,right.le⟩,rfl⟩
    obtain ⟨_,⟨u,rfl⟩,hit⟩ := mem
    exact ⟨_,(E.path_slot true i u).trans hit⟩
  · rintro _ ⟨s,rfl⟩
    rcases Exterior.slot_cases s with ⟨d,u,_,rfl⟩ | ⟨u,rfl⟩
    · rw [Exterior.path_side]
      exact ⟨W.branchTime i (W.π i d) u,rfl⟩
    rw [Exterior.path_slot]
    apply image_subset_range (A.path (label t i)) (Icc (W.lo i) (W.hi i))
    rw [← W.central]
    exact ⟨_,mem_range_self u,rfl⟩

include W in
theorem site (ht : t.Valid)
    (out : ∀ e : Edge, t.Outside e → Disjoint (range (A.path e)) (J '' Metric.ball 0 4)) :
    Nonempty (Site t A) :=
  site_of_ranges J (W.exterior ht) true (W.exterior_range ht) out

end Window

/-- The three trace equations determine the site without prescribed cut
times, port assignments or clocks. -/
theorem site_of_traces (A : Chart U) {t : Triple} (ht : t.Valid) (J : Plane ≃ₜ Plane)
    (traces : ∀ (i : Strand) (z : Plane), z ∈ Metric.closedBall (0 : Plane) 4 →
      (J z ∈ range (A.path (label t i)) ↔ z ∈ range (strand true i)))
    (out : ∀ e : Edge, t.Outside e → Disjoint (range (A.path e)) (J '' Metric.ball 0 4))
    (ends : ∀ e : Edge, ∀ s : I, s = 0 ∨ s = 1 →
      A.path e s ∉ J '' Metric.closedBall 0 4) :
    Nonempty (Site t A) := by
  obtain ⟨W⟩ := window_of_traces A J traces ends
  exact W.site ht out

end Db666.R3

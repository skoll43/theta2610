import D2MeetCases
import D2ChordPath

/-!
# D2-03. Testing membership in the open chord

At width 1/8 the two closed parameter intervals are [1/8,3/8] and
[5/8,7/8]. The two labels can be exchanged. Two perpendicular segments
then illustrate the directed tests with a common continuous height.
These are local models of the parameter and membership tests.
-/

open Set
open scoped unitInterval

namespace Db666.CheckD2MeetGeometry

open D2Geometry D2Plane

noncomputable section

def x : I := ⟨1/4, by norm_num⟩
def y : I := ⟨3/4, by norm_num⟩
def b : I := ⟨3/8, by norm_num⟩
def l : I := ⟨5/8, by norm_num⟩
def inside : I := ⟨5/16, by norm_num⟩
def middle : I := ⟨7/16, by norm_num⟩
def early : I := ⟨1/16, by norm_num⟩

def level (z : ℝ) : ℝ := min |z - 1/4| |z - 3/4|

def openChord (u v : I) : Set I := range (chordTime u v) \ {u, v}

theorem intervals (t : I) : level t ≤ 1/8 ↔
    (1/8 ≤ (t : ℝ) ∧ (t : ℝ) ≤ 3/8) ∨ (5/8 ≤ (t : ℝ) ∧ (t : ℝ) ≤ 7/8) := by
  rw [level, min_le_iff, abs_le, abs_le]
  norm_num [le_sub_iff_add_le, sub_le_iff_le_add]

theorem open_images : openChord b l = Ioo b l ∧ openChord l b = Ioo b l := by
  have bl : b ≤ l := show (3 : ℝ)/8 ≤ 5/8 by norm_num
  constructor
  · rw [openChord, chordTime_range, uIcc_of_le bl, Icc_sdiff_both]
  · rw [openChord, chordTime_range, uIcc_of_ge bl, pair_comm, Icc_sdiff_both]

/-- In this example one can characterize membership even without assuming
that the test parameter is external. -/
theorem exact_test (t : I) :
    t ∈ openChord b l ↔ BetweenContacts x t y ∧ 1/8 < level t := by
  rw [open_images.1, mem_Ioo, BetweenContacts, ← not_le (a := level t), intervals]
  change (3/8 < (t : ℝ) ∧ (t : ℝ) < 5/8) ↔
    ((1/4 < (t : ℝ) ∧ (t : ℝ) < 3/4) ∨ (3/4 < (t : ℝ) ∧ (t : ℝ) < 1/4)) ∧ _
  grind

def midQuery (u t v : I) : Bool :=
  meetsBy .mid (decide (u < t)) (decide (t < u)) (decide (v < t)) (decide (t < v))

private theorem xor_between (u t v : I) (hu : t ≠ u) (hv : t ≠ v) :
    midQuery u t v = true ↔ BetweenContacts u t v := by
  rcases lt_or_gt_of_ne hu with a | a <;> rcases lt_or_gt_of_ne hv with d | d <;>
    simp [midQuery, meetsBy, BetweenContacts, a, d, a.not_gt, d.not_gt]

theorem both_directions (t : I) (out : 1/8 < level t) :
    (BetweenContacts x t y ↔ t ∈ openChord b l) ∧
    (BetweenContacts y t x ↔ t ∈ openChord l b) ∧
    (midQuery x t y = true ↔ t ∈ openChord b l) ∧
    (midQuery y t x = true ↔ t ∈ openChord l b) := by
  have nx : t ≠ x := by rintro rfl; norm_num [level, x] at out
  have ny : t ≠ y := by rintro rfl; norm_num [level, y] at out
  have forward : BetweenContacts x t y ↔ t ∈ openChord b l := by
    rw [exact_test, and_iff_left out]
  have reverse : BetweenContacts y t x ↔ t ∈ openChord l b := by
    rw [open_images.2, ← open_images.1, ← forward, BetweenContacts, BetweenContacts, or_comm]
  exact ⟨forward, reverse, (xor_between x t y nx ny).trans forward,
    (xor_between y t x ny nx).trans reverse⟩

/-- Allowing equality at the threshold already gives a false positive. -/
theorem port_counterexample :
    level b = 1/8 ∧ b ∈ range (chordTime b l) ∧ BetweenContacts x b y ∧
    midQuery x b y = true ∧ b ∉ openChord b l := by
  have xb : x < b := show (1 : ℝ)/4 < 3/8 by norm_num
  have by' : b < y := show (3 : ℝ)/8 < 3/4 by norm_num
  have between : BetweenContacts x b y := .inl ⟨xb, by'⟩
  refine ⟨by norm_num [level, b], ⟨0, chordTime_zero _ _⟩, between,
    (xor_between x b y xb.ne' by'.ne).mpr between, ?_⟩
  simp [open_images.1]

/-- The interior point gives a false positive even for the closed chord.
The labels here are reversed. -/
theorem sublevel_counterexample :
    level inside < 1/8 ∧ BetweenContacts y inside x ∧ midQuery y inside x = true ∧
    inside ∉ range (chordTime l b) ∧ inside ∉ openChord l b := by
  have xi : x < inside := show (1 : ℝ)/4 < 5/16 by norm_num
  have ib : inside < b := show (5 : ℝ)/16 < 3/8 by norm_num
  have iy : inside < y := show (5 : ℝ)/16 < 3/4 by norm_num
  have between : BetweenContacts y inside x := .inr ⟨xi, iy⟩
  have miss : inside ∉ range (chordTime l b) := by
    have bl : b ≤ l := show (3 : ℝ)/8 ≤ 5/8 by norm_num
    rw [chordTime_range, uIcc_of_ge bl]
    exact fun h => ib.not_ge h.1
  exact ⟨by norm_num [inside, level], between, (xor_between y inside x iy.ne xi.ne').mpr between,
    miss, fun h => miss h.1⟩

def horizontal (t : I) : Plane := (t, 0)
def vertical (s t : I) : Plane := (middle, (t : ℝ) - s)
def height (s : I) (p : Plane) : ℝ := |level p.1 + level (p.2 + s) - 3/16|

/-- The unique intersection has parameter 7/16 on the horizontal
segment. On the vertical one the two choices 1/16 and 7/16 give,
respectively, a point on just one open chord and a point on both. -/
theorem directed (s : I) (hs : s = early ∨ s = middle) :
    Continuous (height s) ∧
    (∀ t, height s (horizontal t) = level t ∧ height s (vertical s t) = level t) ∧
    (∀ t u, horizontal t = vertical s u ↔ t = middle ∧ u = s) ∧
    1/8 < height s (horizontal middle) ∧
    horizontal middle ∈ horizontal '' openChord b l ∧
    (horizontal middle ∈ vertical s '' openChord l b ↔ s = middle) := by
  have hm : level middle = 3/16 := by norm_num [level, middle]
  have he : level s = 3/16 := by
    rcases hs with rfl | rfl
    · norm_num [level, early]
    · exact hm
  have profiles (t : I) : height s (horizontal t) = level t ∧
      height s (vertical s t) = level t := by
    have nonneg : 0 ≤ level t := le_min (abs_nonneg _) (abs_nonneg _)
    simp only [height, horizontal, vertical, zero_add, sub_add_cancel, he, hm]
    rw [add_sub_cancel_right, add_sub_cancel_left, abs_of_nonneg nonneg]
    exact ⟨rfl, rfl⟩
  have unique (t u : I) : horizontal t = vertical s u ↔ t = middle ∧ u = s := by
    simp only [horizontal, vertical, Prod.mk.injEq, eq_comm (a := (0 : ℝ)), sub_eq_zero,
      Subtype.coe_inj]
  have in_mid : middle ∈ Ioo b l := by
    change (3 : ℝ)/8 < 7/16 ∧ (7 : ℝ)/16 < 5/8
    norm_num
  refine ⟨by unfold height level; fun_prop, profiles, unique, ?_,
    ⟨middle, open_images.1.symm ▸ in_mid, rfl⟩, ?_⟩
  · rw [(profiles middle).1, hm]
    norm_num
  rw [open_images.2]
  constructor
  · rintro ⟨u, hu, eq⟩
    obtain rfl := ((unique _ _).mp eq.symm).2
    exact hs.resolve_left fun e => (show early < b from show (1 : ℝ)/16 < 3/8 by norm_num).not_ge
      (e ▸ hu.1.le)
  · intro eq
    exact ⟨middle, in_mid, ((unique _ _).mpr ⟨rfl, eq.symm⟩).symm⟩

end

/-! Use sixteenths as integer ranks for the same two examples. -/

def cut : D2Chord.Cut :=
  ⟨16, ⟨2, 4, 6, by decide, by decide⟩, ⟨10, 12, 14, by decide, by decide⟩,
    by decide, by decide, .inl (by decide)⟩

theorem ranked :
    D2Chord.External cut 7 ∧ D2Chord.External cut 1 ∧
    D2Chord.InChord cut 7 ∧ ¬ D2Chord.InChord cut 1 ∧
    D2Chord.meetsChord cut.mode 4 12 6 = true ∧ ¬ D2Chord.InChord cut 6 ∧
    D2Chord.meetsChord cut.mode 4 12 5 = true ∧ ¬ D2Chord.InChord cut 5 := by
  have m : D2Chord.External cut 7 :=
    ⟨by decide, by decide, .inr (by decide), .inl (by decide)⟩
  have e : D2Chord.External cut 1 :=
    ⟨by decide, by decide, .inl (by decide), .inl (by decide)⟩
  refine ⟨m, e, (D2Chord.meetsChord_iff m).mp rfl,
    fun h => Bool.false_ne_true ((D2Chord.meetsChord_iff e).mpr h), rfl, ?_, rfl, ?_⟩
  all_goals unfold D2Chord.InChord; decide

theorem cache_directions (s : ℕ) (hs : s = 1 ∨ s = 7) :
    let first := D2Chord.query (fun _ => none) true false cut 7
    let second := D2Chord.query first.2 false true cut s
    first.1 = true ∧ second.1 = decide (s = 7) ∧
    second.2 (true, false) = some true ∧ second.2 (false, true) = some (decide (s = 7)) ∧
    D2Chord.query second.2 true false cut 7 = (true, second.2) := by
  rcases hs with rfl | rfl <;> exact ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- Read the two cached answers at the same point of the two segments. -/
theorem cache_geometry (s : I) (n : ℕ)
    (hs : (s = early ∧ n = 1) ∨ (s = middle ∧ n = 7)) :
    let first := D2Chord.query (fun _ => none) true false cut 7
    let second := D2Chord.query first.2 false true cut n
    (second.2 (true, false) = some true ↔ horizontal middle ∈ horizontal '' openChord b l) ∧
    (second.2 (false, true) = some true ↔ horizontal middle ∈ vertical s '' openChord l b) := by
  obtain ⟨_, _, _, _, one, other⟩ := directed s (hs.imp And.left And.left)
  obtain ⟨_, _, first, second, _⟩ := cache_directions n (hs.imp And.right And.right)
  dsimp only
  rw [first, second, other]
  refine ⟨iff_of_true rfl one, ?_⟩
  have ne : early ≠ middle := (show early < middle from show (1 : ℝ)/16 < 7/16 by norm_num).ne
  rcases hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [ne]

#print axioms both_directions
#print axioms port_counterexample
#print axioms sublevel_counterexample
#print axioms directed
#print axioms ranked
#print axioms cache_directions
#print axioms cache_geometry

end Db666.CheckD2MeetGeometry

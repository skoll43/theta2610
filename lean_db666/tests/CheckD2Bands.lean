import D2TubeDisk

/-!
The three sides of a unit square form a simple U whose horizontal
segments run in opposite directions. No linear projection orders this
curve. For the maximum norm the two horizontal bands first touch at
radius 1/2. The strict and weak sublevels then cease to be an open and
a closed disk with the same frontier.
-/

open Set Filter Topology Metric
open scoped unitInterval

namespace Db666.CheckD2Bands

open D2Geometry D2Plane

noncomputable section

def a : I := ⟨1 / 3, by norm_num⟩
def b : I := ⟨2 / 3, by norm_num⟩

def curve (t : I) : Plane :=
  (min 1 (min (3 * (t : ℝ)) (3 - 3 * (t : ℝ))), min 1 (max 0 (3 * (t : ℝ) - 1)))

theorem curve_continuous : Continuous curve := by
  unfold curve
  fun_prop

private theorem bottom {t : I} (h : t ≤ a) : curve t = (3 * (t : ℝ), 0) := by
  change (t : ℝ) ≤ 1 / 3 at h
  rw [curve, min_eq_left (by linarith : 3 * (t : ℝ) ≤ 3 - 3 * (t : ℝ)),
    min_eq_right (by linarith), max_eq_left (by linarith), min_eq_right zero_le_one]

private theorem right {t : I} (h : a ≤ t) (k : t ≤ b) : curve t = (1, 3 * (t : ℝ) - 1) := by
  change (1 : ℝ) / 3 ≤ t at h
  change (t : ℝ) ≤ 2 / 3 at k
  rw [curve, min_eq_left (le_min (by linarith) (by linarith)),
    max_eq_right (by linarith), min_eq_right (by linarith)]

private theorem top {t : I} (h : b ≤ t) : curve t = (3 - 3 * (t : ℝ), 1) := by
  change (2 : ℝ) / 3 ≤ t at h
  rw [curve, min_eq_right (by linarith : 3 - 3 * (t : ℝ) ≤ 3 * (t : ℝ)),
    min_eq_right (by linarith), max_eq_right (by linarith), min_eq_left (by linarith)]

private theorem pieces (t : I) :
    curve t = (3 * (t : ℝ), 0) ∨ curve t = (1, 3 * (t : ℝ) - 1) ∨
      curve t = (3 - 3 * (t : ℝ), 1) := by
  rcases le_total t a with h | h
  · exact .inl (bottom h)
  exact .inr ((le_total t b).imp (right h) top)

theorem curve_injective : Function.Injective curve := by
  intro x y eq
  apply Subtype.ext
  rcases pieces x with p | p | p <;> rcases pieces y with q | q | q <;>
    rw [p, q, Prod.mk.injEq] at eq <;> linarith [eq.1, eq.2]

def path : Polyline curve where
  blocks := {(0, a), (a, b), (b, 1)}
  cover t := by
    rcases le_total t a with h | h
    · exact ⟨(0, a), by simp, unitInterval.nonneg', h⟩
    rcases le_total t b with k | k
    · exact ⟨(a, b), by simp, h, k⟩
    · exact ⟨(b, 1), by simp, k, unitInterval.le_one'⟩
  linear u hu := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with rfl | rfl | rfl
    · refine ⟨(0, 0), (3, 0), fun t ht => ?_⟩
      rw [bottom ht.2]
      apply Prod.ext <;> dsimp <;> ring
    · refine ⟨(1, -1), (0, 3), fun t ht => ?_⟩
      rw [right ht.1 ht.2]
      apply Prod.ext <;> dsimp <;> ring
    · refine ⟨(3, 1), (-3, 0), fun t ht => ?_⟩
      rw [top ht.1]
      apply Prod.ext <;> dsimp <;> ring

theorem no_increasing_projection (L : Plane →ₗ[ℝ] ℝ) : ¬ StrictMono (L ∘ curve) := by
  intro h
  have first := h (show (0 : I) < a from (show (0 : ℝ) < 1/3 by norm_num))
  have last := h (show b < (1 : I) from (show (2 : ℝ)/3 < 1 by norm_num))
  have start : curve 0 = 0 := by norm_num [curve, Prod.mk_zero_zero]
  have sum : curve b = curve a + curve 1 := by
    apply Prod.ext <;> norm_num [curve, a, b]
  simp only [Function.comp_apply, start, sum, map_add, map_zero] at first last
  linarith

theorem small_disks :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), DiskPair (tubeHeight (range curve)) r :=
  (path.tube_pair curve_continuous curve_injective (Homeomorph.refl Sphere)).mono
    fun _ h => h.1

def vertex : ℕ → Plane
  | 0 => (0, 0)
  | 1 => (1, 0)
  | 2 => (1, 1)
  | _ => (0, 1)

private theorem on_chain (p : Plane) :
    p ∈ range curve ↔ ∃ i < 3, p ∈ segment ℝ (vertex i) (vertex (i+1)) := by
  have lo : a ≤ b := show (1 : ℝ)/3 ≤ 2/3 by norm_num
  have fst := (path.linear (0, a) (by simp [path])).image_eq_segment unitInterval.nonneg'
  have snd := (path.linear (a, b) (by simp [path])).image_eq_segment lo
  have trd := (path.linear (b, 1) (by simp [path])).image_eq_segment unitInterval.le_one'
  have zero : curve 0 = vertex 0 := by norm_num [curve, vertex]
  have one : curve a = vertex 1 := by norm_num [curve, a, vertex]
  have two : curve b = vertex 2 := by norm_num [curve, b, vertex]
  have three : curve 1 = vertex 3 := by norm_num [curve, vertex]
  simp only [zero, one, two, three] at fst snd trd
  constructor
  · rintro ⟨t, rfl⟩
    rcases le_total t a with h | h
    · exact ⟨0, by decide, fst ▸ mem_image_of_mem curve
        (show t ∈ Icc (0 : I) a from ⟨unitInterval.nonneg', h⟩)⟩
    rcases le_total t b with k | k
    · exact ⟨1, by decide, snd ▸ mem_image_of_mem curve (show t ∈ Icc a b from ⟨h, k⟩)⟩
    · exact ⟨2, by decide, trd ▸ mem_image_of_mem curve
        (show t ∈ Icc b (1 : I) from ⟨k, unitInterval.le_one'⟩)⟩
  · rintro ⟨i, hi, hx⟩
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl | rfl | rfl
    · exact image_subset_range _ _ (fst.symm ▸ hx)
    · exact image_subset_range _ _ (snd.symm ▸ hx)
    · exact image_subset_range _ _ (trd.symm ▸ hx)

/-- The first and last segment lie on parallel lines at distance one. -/
theorem separated {r : ℝ} (hr : r < 1 / 2) (i j : ℕ) (gap : i + 1 < j) (last : j < 3) :
    Disjoint (capsule (vertex i) (vertex (i+1)) r) (capsule (vertex j) (vertex (j+1)) r) := by
  obtain rfl : i = 0 := by omega
  obtain rfl : j = 2 := by omega
  rw [← thick_segment, ← thick_segment, disjoint_left]
  rintro z ⟨p, hp, hpz⟩ ⟨q, hq, hqz⟩
  have bound : dist p q ≤ r + r :=
    (dist_triangle_left p q z).trans (add_le_add (mem_closedBall.mp hpz) (mem_closedBall.mp hqz))
  rw [segment_eq_blend] at hp hq
  obtain ⟨s, _, rfl⟩ := hp
  obtain ⟨t, _, rfl⟩ := hq
  rw [Prod.dist_eq, max_le_iff] at bound
  have far := bound.2
  norm_num [vertex, blend, Real.dist_eq] at far
  linarith

private theorem chain_level {H : Plane ≃ₜ Plane} {B : Plane → Set Plane}
    {C : Plane → Plane → Set Plane}
    (links : ∀ p q z, z ∈ C p q ↔ ∃ a ∈ segment ℝ p q, z ∈ B a)
    (cover : H '' B (vertex 0) =
      B (vertex 0) ∪ ⋃ i, ⋃ (_ : i < 3), C (vertex i) (vertex (i+1))) (x : Sphere) :
    (∃ p ∈ range curve, ∃ q ∈ B p, x = (q : Sphere)) ↔
      ∃ q ∈ B (vertex 0), x = (H q : Sphere) := by
  constructor
  · rintro ⟨p, hp, q, hq, rfl⟩
    obtain ⟨i, hi, mem⟩ := (on_chain p).mp hp
    have h : q ∈ H '' B (vertex 0) := by
      rw [cover]
      exact .inr (mem_iUnion₂.mpr ⟨i, hi, (links _ _ _).mpr ⟨p, mem, hq⟩⟩)
    obtain ⟨w, hw, rfl⟩ := h
    exact ⟨w, hw, rfl⟩
  · rintro ⟨q, hq, rfl⟩
    have h := mem_image_of_mem H hq
    rw [cover] at h
    rcases h with first | rest
    · exact ⟨vertex 0, (on_chain _).mpr ⟨0, by decide, left_mem_segment ..⟩, _, first, rfl⟩
    obtain ⟨i, hi, mem⟩ := mem_iUnion₂.mp rest
    obtain ⟨p, hp, hz⟩ := (links _ _ _).mp mem
    exact ⟨p, (on_chain p).mpr ⟨i, hi, hp⟩, _, hz, rfl⟩

/-- The full open range of radii below the first contact works. -/
theorem disks {r : ℝ} (hr : 0 < r) (small : r < 1 / 2) :
    DiskPair (tubeHeight (range curve)) r := by
  obtain ⟨H, closed⟩ := chain_disk vertex hr (separated small)
  have opened := congrArg interior closed
  rw [← H.image_interior, interior_closedBall _ hr.ne',
    chain_interior vertex hr (separated small)] at opened
  have compact := isCompact_range curve_continuous
  have lt : r < 1 := by linarith
  refine (band_boundary (p := vertex 0) (Homeomorph.refl Sphere) H hr small ?_ ?_).1
  · intro x
    rw [tubeHeight_le compact (range_nonempty _) lt]
    exact chain_level (B := fun p => closedBall p r) (C := fun p q => capsule p q r)
      (fun p q z => by rw [← thick_segment]; rfl) closed x
  · intro x
    rw [tubeHeight_lt compact (range_nonempty _) lt.le]
    exact chain_level (B := fun p => ball p r) (C := fun p q => interior (capsule p q r))
      (capsule_interior hr) opened x

def midpoint : Plane := (0, 1 / 2)

/-- The two closed endpoint balls together contain a neighbourhood of
the midpoint of the missing side of the square. -/
theorem midpoint_inside :
    (midpoint : Sphere) ∈ interior {x | tubeHeight (range curve) x ≤ 1/2} := by
  refine mem_interior.mpr ⟨((↑) : Plane → Sphere) '' ball midpoint (1/2), ?_,
    OnePoint.isOpenMap_coe _ isOpen_ball, ⟨midpoint, mem_ball_self (by norm_num), rfl⟩⟩
  rintro _ ⟨q, hq, rfl⟩
  apply (tubeHeight_le (isCompact_range curve_continuous) (range_nonempty _)
    (by norm_num : (1 : ℝ)/2 < 1) _).mpr
  simp only [mem_ball, Prod.dist_eq, max_lt_iff, Real.dist_eq, midpoint, abs_lt] at hq
  rcases le_total q.2 (1/2) with h | h
  · refine ⟨curve 0, mem_range_self _, q, ?_, rfl⟩
    rw [show curve 0 = ((0, 0) : Plane) by norm_num [curve]]
    simp only [mem_closedBall, Prod.dist_eq, max_le_iff, Real.dist_eq, abs_le]
    constructor <;> constructor <;> linarith [hq.1.1, hq.1.2, hq.2.1, hq.2.2]
  · refine ⟨curve 1, mem_range_self _, q, ?_, rfl⟩
    rw [show curve 1 = ((0, 1) : Plane) by norm_num [curve]]
    simp only [mem_closedBall, Prod.dist_eq, max_le_iff, Real.dist_eq, abs_le]
    constructor <;> constructor <;> linarith [hq.1.1, hq.1.2, hq.2.1, hq.2.2]

theorem midpoint_level : tubeHeight (range curve) midpoint = 1/2 := by
  refine le_antisymm (interior_subset midpoint_inside) (le_of_not_gt ?_)
  intro h
  obtain ⟨_, ⟨t, rfl⟩, q, hq, eq⟩ :=
    (tubeHeight_lt (isCompact_range curve_continuous) (range_nonempty _)
      (by norm_num : (1 : ℝ)/2 ≤ 1) _).mp h
  have same : midpoint = q := OnePoint.coe_injective eq
  subst q
  rcases pieces t with p | p | p <;>
    norm_num [mem_ball, Prod.dist_eq, max_lt_iff, Real.dist_eq, midpoint, p] at hq

/-- The equality of the interior and strict sublevel in DiskPair fails
at the first touching radius, even for this injective polygonal arc. -/
theorem fails_at_half : ¬ DiskPair (tubeHeight (range curve)) (1/2) := by
  intro h
  have inside := midpoint_inside
  rw [h.interior_in] at inside
  exact midpoint_level.not_lt inside

#print axioms no_increasing_projection
#print axioms small_disks
#print axioms disks
#print axioms fails_at_half

end
end Db666.CheckD2Bands

import D2TripodBoundary
import D2PortCode

/-!
# Regression tests for boundary order and port keys

The first arm of a tripod turns down at the midpoint of the positive
horizontal radius. Its initial direction is opposite the third arm.
We test the lifted turn at the germs and at the boundary of the square.
-/

open Set Filter Topology
open scoped unitInterval

namespace Db666.CheckD2Ports

open D2Geometry D2Plane

noncomputable section

def bent (t : I) : Plane := ((t : ℝ), -2 * max 0 ((t : ℝ) - 1/2))
def south (t : I) : Plane := (0, -(t : ℝ))
def west (t : I) : Plane := (-(t : ℝ), 0)

theorem tripod : Tripod bent south west := by
  refine ⟨by unfold bent; fun_prop, by unfold south; fun_prop, by unfold west; fun_prop,
    ⟨by norm_num [bent, south, max_def], ?_⟩, ⟨by simp [south, west], ?_⟩,
    ⟨by norm_num [bent, west, max_def], ?_⟩⟩
  · intro a b eq
    have ha : a = 0 := Subtype.ext (congrArg Prod.fst eq)
    subst a
    have hb := congrArg Prod.snd eq
    norm_num [bent, south, max_def] at hb
    exact ⟨rfl, hb⟩
  · intro a b eq
    simp [south, west] at eq
    exact ⟨eq.2, eq.1⟩
  · intro a b eq
    have sum : -(a : ℝ) = b := congrArg Prod.fst eq
    exact ⟨Subtype.ext (show (a : ℝ) = 0 by linarith [a.2.1, b.2.1]),
      Subtype.ext (show (b : ℝ) = 0 by linarith [a.2.1, b.2.1])⟩

private theorem reverse_fork {f g : I → Plane} (h : Fork f g) : Fork g f :=
  ⟨h.1.symm, fun i j eq => (h.2 j i eq.symm).symm⟩

theorem reversed : Tripod bent west south :=
  ⟨tripod.first, tripod.third, tripod.second, reverse_fork tripod.hf,
    reverse_fork tripod.gh, reverse_fork tripod.fg⟩

/-- At the root the horizontal arms are antiparallel, although their
endpoints and the root are not collinear. -/
theorem germ_positive : 0 < tripod.turn := by
  have east : StartsToward bent 0 1 (1, 0) := by
    filter_upwards [Iio_mem_nhds hubTime_pos] with t ht _ ne
    have small : (t : ℝ) < 1/2 := ht
    refine ⟨t, show (0 : I) < t from unitInterval.nonneg'.lt_of_ne ne.symm, ?_⟩
    simp [bent]
    simpa using small.le
  have down : StartsToward south 0 1 (0, -1) := by
    filter_upwards with t _ ne
    exact ⟨t, show (0 : I) < t from unitInterval.nonneg'.lt_of_ne ne.symm, by simp [south]⟩
  have left : StartsToward west 0 1 (-1, 0) := by
    filter_upwards with t _ ne
    exact ⟨t, show (0 : I) < t from unitInterval.nonneg'.lt_of_ne ne.symm, by simp [west]⟩
  rw [tripod.germ_turn east down left]
  norm_num [CycleCW, det]

private theorem square (t : I) :
    ‖bent t‖ ≤ 1 ∧ ‖south t‖ ≤ 1 ∧ ‖west t‖ ≤ 1 := by
  simp only [bent, south, west, Prod.norm_def, Real.norm_eq_abs, abs_neg, abs_zero,
    abs_of_nonneg t.2.1, max_le_iff, abs_le]
  have lo : (0 : ℝ) ≤ max 0 ((t : ℝ) - 1/2) := le_max_left ..
  have hi : max 0 ((t : ℝ) - 1/2) ≤ 1/2 := max_le (by norm_num) (by linarith [t.2.2])
  exact ⟨⟨t.2.2, by constructor <;> linarith⟩, ⟨zero_le_one, t.2.2⟩, t.2.2, zero_le_one⟩

private theorem ends : ‖bent 1‖ = 1 ∧ ‖south 1‖ = 1 ∧ ‖west 1‖ = 1 := by
  norm_num [bent, south, west, Prod.norm_def, Real.norm_eq_abs, max_def]

theorem square_positive : 0 < tripod.turn := by
  rw [tripod.square_turn zero_lt_one (fun t => (square t).1)
    (fun t => (square t).2.1) (fun t => (square t).2.2) ends.1 ends.2.1 ends.2.2]
  norm_num [CycleCW, det, bent, south, west, max_def]

/-- The lifted logarithm ends above −1. It cannot be real, since the
exponential of a real number is positive. -/
private theorem turn_nonzero {f g h : I → Plane} (a : Tripod f g h) : a.turn ≠ 0 := by
  let L := Complex.isCoveringMap_exp.liftPath a.product 0 a.base
  have exp : Complex.exp (L 1) = -1 :=
    (congrArg Subtype.val (congrFun
      (Complex.isCoveringMap_exp.liftPath_lifts a.product 0 a.base) 1)).trans a.product_end
  intro zero
  have real := congrArg Complex.re exp
  rw [Complex.exp_re, show (L 1).im = 0 from zero, Real.cos_zero, mul_one,
    Complex.neg_re, Complex.one_re] at real
  linarith [Real.exp_pos (L 1).re]

theorem square_negative : reversed.turn < 0 := by
  refine (le_of_not_gt ?_).lt_of_ne (turn_nonzero reversed)
  rw [reversed.square_turn zero_lt_one (fun t => (square t).1)
    (fun t => (square t).2.2) (fun t => (square t).2.1) ends.1 ends.2.2 ends.2.1]
  norm_num [CycleCW, det, bent, south, west, max_def]

def a : I := ⟨1/4, by norm_num⟩
def b : I := ⟨3/4, by norm_num⟩
def nearEnd : I := ⟨7/8, by norm_num⟩

def k₀ : PortKey := ⟨a, true, 0⟩
def k₁ : PortKey := ⟨hubTime, true, 0⟩
def k₂ : PortKey := ⟨b, true, 0⟩
def k₃ : PortKey := ⟨1, true, 0⟩
def k₄ : PortKey := ⟨b, false, 0⟩
def k₅ : PortKey := ⟨hubTime, false, 0⟩
def k₆ : PortKey := ⟨a, false, 0⟩
def k₇ : PortKey := ⟨0, false, 0⟩

def tour : List PortKey := [k₀, k₁, k₂, k₃, k₄, k₅, k₆, k₇]

theorem eight_slots : (∀ k ∈ tour, k.Valid) ∧
    tour.map PortKey.slot = [0,1,2,3,4,5,6,7] := by
  constructor
  · intro k hk
    simp only [tour, List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      norm_num [k₀, k₁, k₂, k₃, k₄, k₅, k₆, k₇, a, b, hubTime, PortKey.Valid, Subtype.ext_iff]
  · norm_num [tour, k₀, k₁, k₂, k₃, k₄, k₅, k₆, k₇, a, b, hubTime,
      PortKey.slot, Subtype.ext_iff, ← Subtype.coe_lt_coe]

theorem ordered : tour.Pairwise PortKey.lt := by
  have h : (tour.map PortKey.slot).Pairwise (· < ·) := by
    rw [eight_slots.2]
    decide
  exact (List.pairwise_map.mp h).imp_of_mem fun hx hy lt =>
    PortKey.slot_lt (eight_slots.1 _ hx) (eight_slots.1 _ hy) lt

theorem seam : k₇.cw k₀ k₁ ∧ ¬k₇.cw k₁ k₀ ∧ ¬k₇.lt k₀ := by
  have linear : k₀.lt k₁ ∧ k₁.lt k₇ ∧ k₀.lt k₇ := by
    norm_num [PortKey.lt, k₀, k₁, k₇, a, hubTime, Subtype.ext_iff, ← Subtype.coe_lt_coe]
  have cw : k₇.cw k₀ k₁ := .inr (.inl ⟨linear.1, linear.2.1⟩)
  exact ⟨cw, PortKey.cw_asymm cw, PortKey.lt_asymm linear.2.2⟩

/-- Increasing time on the upper bank and decreasing time on the
lower bank, with both comparisons strictly within one slot. -/
theorem bank_reversal :
    let top : PortKey := ⟨nearEnd, true, 0⟩
    let bot : PortKey := ⟨nearEnd, false, 0⟩
    k₂.slot = top.slot ∧ k₄.slot = bot.slot ∧
      k₂.lt top ∧ bot.lt k₄ ∧ ¬top.lt k₂ ∧ ¬k₄.lt bot := by
  norm_num [PortKey.slot, PortKey.lt, k₂, k₄, b, nearEnd, hubTime,
    Subtype.ext_iff, ← Subtype.coe_lt_coe]

/-- At equal times on the far cap, rank breaks the tie. At the hub
the two banks are distinguished even with equal ranks. -/
theorem ties :
    let next : PortKey := ⟨1, true, 1⟩
    k₃.lt next ∧ k₂.cw k₃ next ∧ ¬k₂.cw next k₃ ∧ k₀.cw k₁ k₅ := by
  intro next
  have before : k₂.time < k₃.time := by change (3:ℝ)/4 < 1; norm_num
  have cap := (PortKey.cw_second_tie (z := next) before rfl).mpr
    (.inr ⟨rfl, Nat.zero_lt_one⟩)
  have hub : k₀.time < k₁.time := by change (1:ℝ)/4 < 1/2; norm_num
  exact ⟨(PortKey.lt_of_time_eq (x := k₃) (y := next) rfl).mpr (.inr ⟨rfl, Nat.zero_lt_one⟩),
    cap, PortKey.cw_asymm cap, (PortKey.cw_second_tie (z := k₅) hub rfl).mpr (.inl ⟨rfl, rfl⟩)⟩

#print axioms germ_positive
#print axioms square_positive
#print axioms square_negative
#print axioms eight_slots
#print axioms ordered
#print axioms seam
#print axioms bank_reversal
#print axioms ties

end
end Db666.CheckD2Ports

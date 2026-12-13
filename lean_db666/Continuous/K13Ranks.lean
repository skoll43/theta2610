import K13Chords
import KCompare

/-!
# K₁,₃. The three contacts on every residual edge

Ranks are measured in the stored direction of the residual edge. The
open rank interval (0,20) contains all crossing ranks. A terminal contact
at a tip uses rank 0 or 20. Every residual edge has three distinct
contacts, even when a contact is at one end of the edge.
-/

namespace Db666.K13

open Theta2610Encoder KSignedSum

variable {p : Bool} {f g i j : Edge} {x y : Arm} {pat : Pattern} {a : Assign}

def crossRank (P : Pattern) {f g : Edge}
    (hc : theta2610SimpleGraph.mustCross f g = true) : Nat :=
  (D2Orientation.rankAlong P f true g hc).val + 1

def hitRank (P : Pattern) (p : Bool) (f : Edge) (k : Arm) : Nat :=
  if hc : theta2610SimpleGraph.mustCross f (spoke p k) = true then crossRank P hc
  else if tipOf p (KCompare.tail f) = some k then 0 else 20

theorem crossRank_bounds (P : Pattern) (hc : theta2610SimpleGraph.mustCross f g = true) :
    0 < crossRank P hc ∧ crossRank P hc < 20 := by
  unfold crossRank
  omega

theorem crossRank_ne (P : Pattern)
    (hi : theta2610SimpleGraph.mustCross f i = true)
    (hj : theta2610SimpleGraph.mustCross f j = true) (ne : i ≠ j) :
    crossRank P hi ≠ crossRank P hj := by
  have neq := D2Orientation.rankAlong_ne P true hi hj ne
  unfold crossRank
  omega

theorem ord_rank (keep : Agrees 1939 (primaryAssign pat) a) (s : Sides)
    (hi : theta2610SimpleGraph.mustCross f i = true)
    (hj : theta2610SimpleGraph.mustCross f j = true) (ne : i ≠ j) :
    (ord f i j).eval a s = decide (crossRank pat hi < crossRank pat hj) := by
  simp only [crossRank, Nat.add_lt_add_iff_right]
  exact D2Orientation.ordAlong_rank keep true hi hj ne

theorem hitRank_cross (P : Pattern) (hc : theta2610SimpleGraph.mustCross f (spoke p x) = true) :
    hitRank P p f x = crossRank P hc := by rw [hitRank, dite_eq_left hc]

theorem spoke_ne_of_ne (p : Bool) (ne : x ≠ y) : spoke p x ≠ spoke p y := by
  revert p x y
  decide

theorem residual_ne_spoke (hf : isSpoke p f = false) (k : Arm) : f ≠ spoke p k :=
  fun eq => Bool.noConfusion (hf.symm.trans ((isSpoke_iff p f).mpr ⟨k, eq⟩))

/-- No residual edge of Θ joins two tips of a claw. -/
theorem at_most_one_tip (p : Bool) (f : Edge) :
    tipOf p (KCompare.tail f) = none ∨ tipOf p (KCompare.head f) = none := by
  revert p f
  decide

theorem spoke_cross_iff (hf : isSpoke p f = false) (k : Arm) :
    theta2610SimpleGraph.mustCross f (spoke p k) = true ↔
      tipOf p (KCompare.tail f) ≠ some k ∧ tipOf p (KCompare.head f) ≠ some k := by
  revert k hf p f
  decide

theorem hitRank_ne (P : Pattern) (hf : isSpoke p f = false) (ne : x ≠ y) :
    hitRank P p f x ≠ hitRank P p f y := by
  by_cases hx : theta2610SimpleGraph.mustCross f (spoke p x) = true
  · rw [hitRank_cross P hx]
    by_cases hy : theta2610SimpleGraph.mustCross f (spoke p y) = true
    · rw [hitRank_cross P hy]
      exact crossRank_ne P hx hy (spoke_ne_of_ne p ne)
    · have bounds := crossRank_bounds P hx
      rw [hitRank, dite_eq_right hy]
      split <;> omega
  · by_cases hy : theta2610SimpleGraph.mustCross f (spoke p y) = true
    · have bounds := crossRank_bounds P hy
      rw [hitRank_cross P hy, hitRank, dite_eq_right hx]
      split <;> omega
    · rw [spoke_cross_iff hf x] at hx
      rw [spoke_cross_iff hf y] at hy
      rcases at_most_one_tip p f with h | h <;> grind

theorem hitRank_ne_crossRank (P : Pattern) (hg : isSpoke p g = false)
    (hc : theta2610SimpleGraph.mustCross f g = true) (k : Arm) :
    hitRank P p f k ≠ crossRank P hc := by
  unfold hitRank
  split
  · exact crossRank_ne P _ hc (residual_ne_spoke hg k).symm
  · have bounds := crossRank_bounds P hc
    split <;> omega

theorem hitRank_bounds (P : Pattern) (p : Bool) (f : Edge) (k : Arm) :
    hitRank P p f k ≤ 20 := by
  unfold hitRank
  split
  · exact (crossRank_bounds P _).2.le
  · split <;> decide

def StrictGap (i x j : Nat) : Prop := (i < x ∧ x < j) ∨ (j < x ∧ x < i)

theorem StrictGap.symm {i x j : Nat} (h : StrictGap i x j) : StrictGap j x i :=
  Or.symm h

theorem strictGap_comm (i x j : Nat) : StrictGap i x j ↔ StrictGap j x i :=
  ⟨StrictGap.symm, StrictGap.symm⟩

def Chord.Consecutive (c : Chord) (P : Pattern) (p : Bool) : Prop :=
  ∀ k : Arm, ¬ StrictGap (hitRank P p c.f c.x.k) (hitRank P p c.f k)
    (hitRank P p c.f c.y.k)

theorem Chord.consecutive_iff {c : Chord} (P : Pattern) (ne : c.x.k ≠ c.y.k) :
    c.Consecutive P p ↔
      ¬ StrictGap (hitRank P p c.f c.x.k) (hitRank P p c.f (third c.x.k c.y.k))
        (hitRank P p c.f c.y.k) := by
  refine ⟨fun h => h _, fun h k => ?_⟩
  by_cases x : k = c.x.k
  · rw [x, StrictGap]
    omega
  by_cases y : k = c.y.k
  · rw [y, StrictGap]
    omega
  rwa [(third_spec _ _ ne).2.2 k x y]

end Db666.K13

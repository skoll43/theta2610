import R3Outside
import SpherePoleChoice

/-!
# The two operations on a crossing sign

Reading both curves backwards amounts to starting halfway around the
same alternating list. Reflection of the plane negates the tripod turn.
No orientation is assumed for the local chart at the crossing.
-/

open scoped unitInterval

namespace Db666.ThetaSym

open D2Geometry D2Plane SphereReduction Theta2610Encoder R3

variable {U : Drawing} (A : Chart U) {e f : Edge}

theorem sign_iff (h : Cross e f) :
    (read A).sgn e f = false ↔
      0 < (A.crossing_tripod (Concrete.exactArcs U) e f h false 0 1 2
        (by decide) (by decide)).turn := by
  change A.turnSign (Concrete.exactArcs U) e f = false ↔ _
  unfold PlaneFamily.turnSign
  erw [dite_eq_left h,decide_eq_false_iff_not,not_not]

/-- Equivalently, use the arms in the order e+, e−, f−. Rotating this
triple gives e−, f−, e+, the test used after reversing both curves. -/
theorem sign_opposite (h : Cross e f) :
    (read A).sgn e f = false ↔
      0 < (A.crossing_tripod (Concrete.exactArcs U) e f h false 0 2 3
        (by decide) (by decide)).turn := by
  rw [sign_iff A h]
  obtain ⟨rev,good⟩ := Concrete.crossing_turns A e f h
  cases rev
  · exact iff_of_true (good 0 1 2 (by decide) (by decide))
      (good 0 2 3 (by decide) (by decide))
  · have a := A.crossing_tripod (Concrete.exactArcs U) e f h true 0 2 3 (by decide) (by decide)
    have b := A.crossing_tripod (Concrete.exactArcs U) e f h true 0 1 2 (by decide) (by decide)
    apply iff_of_false
    · exact ((a.swap_turn (A.crossing_tripod (Concrete.exactArcs U) e f h false 0 1 2
        (by decide) (by decide))).trans_lt
        (neg_neg_of_pos (good 0 2 3 (by decide) (by decide)))).not_gt
    · exact ((b.swap_turn (A.crossing_tripod (Concrete.exactArcs U) e f h false 0 2 3
        (by decide) (by decide))).trans_lt
        (neg_neg_of_pos (good 0 1 2 (by decide) (by decide)))).not_gt

private theorem reflected_arm (h : Cross e f) (out : Bool) :
    SharedStart ((A.reflect.crossingArm (Concrete.exactArcs U) e f h out).path A.reflect.path)
      (M ∘ (A.crossingArm (Concrete.exactArcs U) e f h out).path A.path) := by
  let i := A.reflect.crossingArm (Concrete.exactArcs U) e f h out
  let j := A.crossingArm (Concrete.exactArcs U) e f h out
  let k : (A.reflect.system (Concrete.exactArcs U)).Arm :=
    ⟨⟨j.gap.e,j.gap.a,j.gap.b,j.gap.seq⟩,j.side⟩
  have si := A.reflect.crossingArm_spec (Concrete.exactArcs U) e f h out
  have sj := A.crossingArm_spec (Concrete.exactArcs U) e f h out
  have edge : i.gap.e = k.gap.e := si.1.trans sj.1.symm
  exact Patch.arm_shared i k (si.2.1.trans sj.2.1.symm)
    (si.2.2.1.trans sj.2.2.1.symm) (congrArg A.reflect.path edge).eventuallyEq

theorem sign_reflect (h : Cross e f) : (read A.reflect).sgn e f = !((read A).sgn e f) := by
  have r := (theta2610SimpleGraph.mustCross_symm f e).trans h
  have a := A.crossing_tripod (Concrete.exactArcs U) e f h false 0 1 2 (by decide) (by decide)
  have b := A.reflect.crossing_tripod (Concrete.exactArcs U) e f h false 0 1 2
    (by decide) (by decide)
  have eq := b.same_initial a.mirror (reflected_arm A h true)
    (reflected_arm A r true) (reflected_arm A h false)
  rw [a.mirror_turn] at eq
  have neg_eq (u v : Bool) : u = (!v) ↔ (¬ u = false ↔ v = false) := by
    cases u <;> cases v <;> decide
  rw [neg_eq,sign_iff A.reflect h,sign_iff A h]
  change (¬ 0 < b.turn) ↔ 0 < a.turn
  rw [eq]
  exact ⟨fun hn => (not_lt.mp (mt neg_pos.mpr hn)).lt_of_ne a.turn_ne_zero.symm,
    fun hp => (neg_neg_of_pos hp).not_gt⟩

end Db666.ThetaSym

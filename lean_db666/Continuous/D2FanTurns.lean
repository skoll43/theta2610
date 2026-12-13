import D2FlipTurn
import D2RotatedAxes
import D2RetimedTurn

/-!
# Ordering four arms by their initial chart

Fix the first increasing arm, and choose which direction of the
second passage comes next. The choice depends on the orientation of
the chart and on which axes run along the increasing parameters.
-/

open Set
open scoped unitInterval

namespace Db666.D2Geometry

open D2Plane

def pairOrder (u v : Bool → I → Plane) (rev : Bool) : Fin 4 → I → Plane
  | 0 => u true
  | 1 => v (!rev)
  | 2 => u false
  | 3 => v rev

private def axisIndex (bu bv rev : Bool) : Fin 4 → Fin 4
  | 0 => if bu then 0 else 2
  | 1 => if bv = !rev then 1 else 3
  | 2 => if bu then 2 else 0
  | 3 => if bv = rev then 1 else 3

private theorem shared_axis {J : Plane → Plane} {u v : Bool → I → Plane} {bu bv : Bool}
    (u₀ : SharedStart (J ∘ axisRay 0) (u bu))
    (u₂ : SharedStart (J ∘ axisRay 2) (u (!bu)))
    (v₁ : SharedStart (J ∘ axisRay 1) (v bv))
    (v₃ : SharedStart (J ∘ axisRay 3) (v (!bv)))
    (rev : Bool) (i : Fin 4) :
    SharedStart (J ∘ axisRay (axisIndex bu bv rev i)) (pairOrder u v rev i) := by
  fin_cases i
  · cases bu <;> first | exact u₀ | exact u₂
  · cases bv <;> cases rev <;> first | exact v₁ | exact v₃
  · cases bu <;> first | exact u₀ | exact u₂
  · cases bv <;> cases rev <;> first | exact v₁ | exact v₃

/-- A cyclically ordered triple is a rotation of three consecutive axes. -/
private def AxisCycle (i j k : Fin 4) : Prop :=
  ∃ n : Fin 4, (i = n ∧ j = n + 1 ∧ k = n + 2) ∨
    (i = n + 1 ∧ j = n + 2 ∧ k = n) ∨
    (i = n + 2 ∧ j = n ∧ k = n + 1)

private instance (i j k : Fin 4) : Decidable (AxisCycle i j k) := by
  unfold AxisCycle
  infer_instance

private theorem choose_order (bu bv neg : Bool) :
    ∃ rev : Bool, ∀ i j k : Fin 4, i < j → j < k →
      let m := axisIndex bu bv rev
      (neg = true ∧ AxisCycle (m i) (m k) (m j)) ∨
      (neg = false ∧ AxisCycle (m i) (m j) (m k)) := by
  revert bu bv neg
  decide

variable (J : Plane → Plane) (cont : ContinuousOn J (Metric.closedBall 0 1))
    (inj : InjOn J (Metric.closedBall 0 1))

private theorem axis_cycle_turn {i j k : Fin 4} (h : AxisCycle i j k) :
    ∃ a : Tripod (J ∘ axisRay i) (J ∘ axisRay j) (J ∘ axisRay k),
      a.turn = (axes_tripod J cont inj 0 1 2 (by decide) (by decide) (by decide)).turn := by
  obtain ⟨n, order⟩ := h
  have ne : n ≠ n + 1 ∧ n + 1 ≠ n + 2 ∧ n + 2 ≠ n := by omega
  have a := axes_tripod J cont inj n (n + 1) (n + 2) ne.1 ne.2.1 ne.2.2
  have b := axes_tripod J cont inj (n + 1) (n + 2) n ne.2.1 ne.2.2 ne.1
  have c := axes_tripod J cont inj (n + 2) n (n + 1) ne.2.2 ne.1 ne.2.1
  have eq : a.turn = (axes_tripod J cont inj 0 1 2 (by decide) (by decide) (by decide)).turn := by
    have step := axes_turn J cont inj
    fin_cases n
    · rfl
    · exact (step 0).symm
    · exact ((step 0).trans (step 1)).symm
    · exact step 3
  rcases order with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · exact ⟨a, eq⟩
  · exact ⟨b, (a.rotate_turn b).trans eq⟩
  · exact ⟨c, (b.rotate_turn c).trans ((a.rotate_turn b).trans eq)⟩

private theorem flip_fork {f g : I → Plane} (h : Fork f g) : Fork g f :=
  ⟨h.1.symm, fun s t eq => (h.2 t s eq.symm).symm⟩

include cont inj in
/-- A chart carrying the axes onto the four initial arms fixes an
alternating order with positive turn for every increasing triple. -/
theorem fan_turns (u v : Bool → I → Plane)
    (su : ∃ b, SharedStart (J ∘ axisRay 0) (u b) ∧ SharedStart (J ∘ axisRay 2) (u (!b)))
    (sv : ∃ b, SharedStart (J ∘ axisRay 1) (v b) ∧ SharedStart (J ∘ axisRay 3) (v (!b))) :
    ∃ rev : Bool, ∀ i j k : Fin 4, i < j → j < k →
      ∀ a : Tripod (pairOrder u v rev i) (pairOrder u v rev j) (pairOrder u v rev k),
        0 < a.turn := by
  obtain ⟨bu, u₀, u₂⟩ := su
  obtain ⟨bv, v₁, v₃⟩ := sv
  have base := axes_tripod J cont inj 0 1 2 (by decide) (by decide) (by decide)
  obtain ⟨rev, h⟩ := choose_order bu bv (decide (base.turn < 0))
  have initial := shared_axis u₀ u₂ v₁ v₃ rev
  refine ⟨rev, ?_⟩
  intro i j k ij jk a
  rcases h i j k ij jk with ⟨neg, order⟩ | ⟨pos, order⟩
  · obtain ⟨b, eq⟩ := axis_cycle_turn J cont inj order
    have c : Tripod (pairOrder u v rev i) (pairOrder u v rev k) (pairOrder u v rev j) :=
      ⟨a.first, a.third, a.second, flip_fork a.hf, flip_fork a.gh, flip_fork a.fg⟩
    rw [c.swap_turn a, ← b.same_initial c (initial i) (initial k) (initial j), eq]
    exact neg_pos.mpr (of_decide_eq_true neg)
  · obtain ⟨b, eq⟩ := axis_cycle_turn J cont inj order
    rw [← b.same_initial a (initial i) (initial j) (initial k), eq]
    exact (le_of_not_gt (of_decide_eq_false pos)).lt_of_ne base.turn_ne_zero.symm

end Db666.D2Geometry

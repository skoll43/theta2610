import R3Outside
import R3Sphere

/-!
# Crossing germs under reversal of the edge parameters

The corresponding points have complementary crossing times. An arm
starting in one direction on the reversed edge follows the opposite
direction on the original edge, even if the two meshes differ.
-/

open Set Filter Topology
open scoped unitInterval

namespace Db666.ThetaSym

open D2Geometry SphereReduction Theta2610Encoder

variable {U V : Drawing} {A : R3.Chart U} {B : R3.Chart V} {e f g k : Edge}

theorem cross_time (h : R3.Cross e f) (h' : R3.Cross g k)
    (pe : ∀ s, B.path e s = A.path g (unitInterval.symm s))
    (pf : ∀ s, B.path f s = A.path k (unitInterval.symm s)) :
    unitInterval.symm ((Concrete.parameters V).crossingParameter e f h) =
      (Concrete.parameters U).crossingParameter g k h' := by
  have rev := (theta2610SimpleGraph.mustCross_symm f e).trans h
  symm
  apply R3.Patch.time_from_meet A h'
    (u := unitInterval.symm ((Concrete.parameters V).crossingParameter f e rev))
  rw [← pe, ← pf]
  exact B.crossing_center h

theorem arm_reverse {F G : ArcSystem Edge} (i : F.Arm) (j : G.Arm)
    (start : unitInterval.symm i.start = j.start) (side : i.side = !j.side)
    (paths : ∀ s, F.f i.gap.e s = G.f j.gap.e (unitInterval.symm s)) :
    SharedStart (i.path F.f) (j.path G.f) := by
  refine ⟨?_, (G.inj _).comp j.time_injective, ?_⟩
  · rw [i.path_zero, j.path_zero, paths, start]
  let a := unitInterval.symm ∘ i.time
  have root : a 0 = j.start := (congrArg unitInterval.symm i.time_zero).trans start
  have tend : Tendsto a (𝓝 0) (𝓝 j.start) := by
    rw [← root]
    exact (unitInterval.continuous_symm.comp i.time_continuous).tendsto _
  have inner := j.time_open (t := 1) one_ne_zero
  have near : ∀ᶠ u in 𝓝 (0 : I), a u ∈ uIcc (j.time 0) (j.time 1) := by
    rw [j.time_zero]
    cases sj : j.side
    · have lt : j.start < j.time 1 := by
        simpa only [ArcSystem.Arm.start, sj, Bool.false_eq_true, ↓reduceIte] using inner.1
      filter_upwards [tend.eventually_lt_const lt] with u hu
      have le : i.time u ≤ i.start := by
        simpa only [ArcSystem.Arm.start, side, sj, Bool.not_false, ↓reduceIte] using (i.time_gap u).2
      exact mem_uIcc.mpr (.inl ⟨start.symm.trans_le (unitInterval.symm_le_symm.mpr le),hu.le⟩)
    · have lt : j.time 1 < j.start := by
        simpa only [ArcSystem.Arm.start, sj, ↓reduceIte] using inner.2
      filter_upwards [tend.eventually_const_lt lt] with u hu
      have le : i.start ≤ i.time u := by
        simpa only [ArcSystem.Arm.start, side, sj, Bool.not_true, Bool.false_eq_true,
          ↓reduceIte] using (i.time_gap u).1
      exact mem_uIcc.mpr (.inr ⟨hu.le,(unitInterval.symm_le_symm.mpr le).trans_eq start⟩)
  filter_upwards [near] with u mem
  obtain ⟨v,_,eq⟩ := intermediate_value_uIcc j.time_continuous.continuousOn mem
  exact ⟨v,(congrArg (G.f j.gap.e) eq).trans (paths (i.time u)).symm⟩

theorem cross_shared (h : R3.Cross e f) (h' : R3.Cross g k)
    (pe : ∀ s, B.path e s = A.path g (unitInterval.symm s))
    (pf : ∀ s, B.path f s = A.path k (unitInterval.symm s)) (out : Bool) :
    SharedStart ((B.crossingArm (Concrete.exactArcs V) e f h out).path B.path)
      ((A.crossingArm (Concrete.exactArcs U) g k h' (!out)).path A.path) := by
  have i := B.crossingArm_spec (Concrete.exactArcs V) e f h out
  have j := A.crossingArm_spec (Concrete.exactArcs U) g k h' (!out)
  refine arm_reverse (B.crossingArm (Concrete.exactArcs V) e f h out)
    (A.crossingArm (Concrete.exactArcs U) g k h' (!out)) ?_ ?_ ?_
  · exact (congrArg unitInterval.symm i.2.1).trans ((cross_time h h' pe pf).trans j.2.1.symm)
  · rw [i.2.2.1, j.2.2.1, Bool.not_not]
  · erw [i.1, j.1]
    exact pe

end Db666.ThetaSym

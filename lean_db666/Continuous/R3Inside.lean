import R3InsideTurn
import R3PatchTimes

/-!
# Crossing signs inside a Reidemeister III patch

The time homeomorphisms may reverse each of the three strands
independently. Each direction selects a short branch of the model.
The corresponding crossing arm of the actual drawing has this initial
image. The turn of the three selected branches is invariant under
the translation in the chart.
-/

open Set Filter Topology
open scoped unitInterval

namespace Db666.R3.Patch

open D2Geometry D2Plane SphereReduction Theta2610Encoder Template Template.Exterior

variable {U V : Drawing} {A : Chart U} {B : Chart V} {t : Triple}

private theorem shared {f : I → Plane} {a : I → I} {e g : Edge}
    (C : Chart U) (hc : Cross e g) (out : Bool) (ca : Continuous a)
    (eq : ∀ z, C.path e (a z) = f z)
    (zero : a 0 = (Concrete.parameters U).crossingParameter e g hc)
    (dir : ∀ z, if out then a 0 ≤ a z else a z ≤ a 0) :
    SharedStart f ((C.crossingArm (Concrete.exactArcs U) e g hc out).path C.path) := by
  let m := C.crossingArm (Concrete.exactArcs U) e g hc out
  obtain ⟨edge,start,side,_⟩ := C.crossingArm_spec (Concrete.exactArcs U) e g hc out
  have root : m.time 0 = a 0 := m.time_zero.trans (start.trans zero.symm)
  have tip : if out then m.time 0 < m.time 1 else m.time 1 < m.time 0 := by
    have inner := m.time_open (t := 1) one_ne_zero
    change m.side = !out at side
    rw [m.time_zero, ArcSystem.Arm.start, side]
    cases out
    · exact inner.2
    · exact inner.1
  have near : ∀ᶠ z in 𝓝 (0 : I), a z ∈ uIcc (m.time 0) (m.time 1) := by
    rw [root] at tip ⊢
    split at tip
    · rename_i h
      filter_upwards [(ca.tendsto 0).eventually_lt_const tip] with z hz
      exact mem_uIcc.mpr (.inl ⟨by simpa only [ite_eq_left h] using dir z,hz.le⟩)
    · rename_i h
      filter_upwards [(ca.tendsto 0).eventually_const_lt tip] with z hz
      exact mem_uIcc.mpr (.inr ⟨hz.le,by simpa only [ite_eq_right h] using dir z⟩)
  change SharedStart f (m.path C.path)
  change m.gap.e = e at edge
  refine ⟨?_, (C.injective m.gap.e).comp m.time_injective, ?_⟩
  · rw [ArcSystem.Arm.path, edge, root, eq]
  filter_upwards [near] with z hz
  obtain ⟨u,_,hu⟩ := intermediate_value_uIcc m.time_continuous.continuousOn hz
  exact ⟨u, by rw [ArcSystem.Arm.path,edge,hu,eq]⟩

private theorem slot_cont : Continuous slot := by
  apply continuous_induced_rng.mpr
  change Continuous (fun z : I => ((z : ℝ)+1)/2/2)
  exact ((continuous_subtype_val.add continuous_const).div_const _).div_const _

private def Way (tick : I ≃ₜ I) (d : Bool) : Prop :=
  if d then StrictMono tick else StrictAnti tick

private theorem way_exists (W : Patch t A B) (i : Strand) : ∃ d, Way (W.tick i) d := by
  rcases W.direction i with h | h
  · exact ⟨true,h⟩
  · exact ⟨false,h⟩

variable {J : Plane → Plane} (E : Exterior J) (C : Chart U) (b : Bool)

private theorem ray_shared {i j : Strand} (hc : Cross (label t i) (label t j))
    (tick : I ≃ₜ I) (atChart : ∀ s, C.path (label t i) (tick s) = E.path b i s)
    (atClock : (Concrete.parameters U).crossingParameter _ _ hc = tick (Exterior.clock b i j))
    {d : Bool} (way : Way tick d) (out : Bool) :
    SharedStart (ray J b i j (if out then d else !d))
      ((C.crossingArm (Concrete.exactArcs U) _ _ hc out).path C.path) := by
  let side := if out then d else !d
  apply shared (a := tick ∘ slot ∘ step b i j side) C hc out
  · exact tick.continuous.comp (slot_cont.comp (step_continuous b i j side))
  · intro z
    rw [Function.comp_apply, Function.comp_apply, atChart, path_slot]
    rfl
  · rw [Function.comp_apply, Function.comp_apply, step_zero, atClock,Exterior.clock]
  · intro z
    rw [Function.comp_apply, Function.comp_apply, step_zero, Function.comp_apply,
      Function.comp_apply]
    have h := step_direction b i j side z
    cases d <;> cases out <;>
      simp only [side,Way,Bool.false_eq_true,↓reduceIte,Bool.not_true,Bool.not_false] at way h ⊢
    · exact way.antitone (slot_strict.monotone h)
    · exact way.antitone (slot_strict.monotone h)
    · exact way.monotone (slot_strict.monotone h)
    · exact way.monotone (slot_strict.monotone h)

private theorem signal {i j : Strand} (ne : i ≠ j) (hc : Cross (label t i) (label t j))
    (tick : Strand → I ≃ₜ I) (atChart : ∀ k s, C.path (label t k) (tick k s) = E.path b k s)
    (atClock : ∀ k l (h : Cross (label t k) (label t l)),
      (Concrete.parameters U).crossingParameter _ _ h = tick k (Exterior.clock b k l))
    {d e : Bool} (wi : Way (tick i) d) (wj : Way (tick j) e) :
    C.turnSign (Concrete.exactArcs U) (label t i) (label t j) =
      decide (¬ 0 < (E.ray_tripod b ne d e).turn) := by
  have rev : Cross (label t j) (label t i) :=
    (theta2610SimpleGraph.mustCross_symm _ _).trans hc
  have si := ray_shared E C b hc (tick i) (atChart i) (atClock i j hc) wi
  have sj := ray_shared E C b rev (tick j) (atChart j) (atClock j i rev) wj
  have eq := (E.ray_tripod b ne d e).same_initial
    (C.crossing_tripod (Concrete.exactArcs U) _ _ hc false 0 1 2 (by decide) (by decide))
    (si true) (sj true) (si false)
  unfold PlaneFamily.turnSign
  rw [dite_eq_left hc,eq]

/-- The same chart acts on a continuous family of embedded tripods.
No smoothness or orientation assumption on that chart is required. -/
theorem inside_sign (W : Patch t A B) (i j : Strand)
    (hc : Cross (label t i) (label t j)) :
    A.turnSign (Concrete.exactArcs U) (label t i) (label t j) =
      B.turnSign (Concrete.exactArcs V) (label t i) (label t j) := by
  have ne : i ≠ j := fun eq => cross_ne hc (congrArg (label t) eq)
  obtain ⟨d,wi⟩ := way_exists W i
  obtain ⟨e,wj⟩ := way_exists W j
  rw [signal W.E A W.b ne hc W.tick W.before W.clock_before wi wj,
    signal W.E B (!W.b) ne hc W.tick W.after W.clock_after wi wj,
    W.E.ray_turn W.b ne d e]

end Db666.R3.Patch

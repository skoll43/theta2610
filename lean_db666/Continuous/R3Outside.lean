import R3PatchTimes
import D2RetimedTurn

/-!
# Turns away from a Reidemeister III replacement

The region in parameter space where a path can change is contained in a
compact interval strictly inside the template. Thus the arms at exterior
contacts and original endpoints have unchanged initial images, even when
their half-gap lengths change.
-/

open Set Filter Topology
open scoped unitInterval

namespace Db666.R3.Patch

open D2Geometry D2Plane SphereReduction Theta2610Encoder Template Template.Exterior

variable {U V : Drawing} {A : Chart U} {B : Chart V} {t : Triple}
variable (W : Patch t A B) {e f : Edge}

private theorem clock_mid (i : Strand) {u : I} (mid : u ∈ Ioo (0 : I) 1) :
    W.tick i (slot u) ∈ Ioo (0 : I) 1 := by
  rcases W.direction i with inc | dec
  · exact ⟨unitInterval.nonneg'.trans_lt (inc (slot_strict mid.1)),
      (inc (slot_strict mid.2)).trans_le unitInterval.le_one'⟩
  · exact ⟨unitInterval.nonneg'.trans_lt (dec (slot_strict mid.2)),
      (dec (slot_strict mid.1)).trans_le unitInterval.le_one'⟩

theorem germ {s : I} (out : s = 0 ∨ s = 1 ∨ A.path e s ∉ W.J '' Metric.ball 0 4) :
    A.path e =ᶠ[𝓝 s] B.path e := by
  rcases label_cases t e with other | ⟨i,rfl⟩
  · exact (W.fixed _ other).eventuallyEq
  let K := {u : I | |abscissa u| ≤ 3}
  have cx : Continuous abscissa := (continuous_const.mul continuous_subtype_val).sub continuous_const
  have cs : Continuous slot := by
    apply continuous_induced_rng.mpr
    change Continuous (fun u : I => ((u : ℝ) + 1) / 2 / 2)
    exact ((continuous_subtype_val.add continuous_const).div_const _).div_const _
  have closed : IsClosed ((W.tick i ∘ slot) '' K) :=
    ((isClosed_le cx.abs continuous_const).isCompact.image ((W.tick i).continuous.comp cs)).isClosed
  have away : s ∉ (W.tick i ∘ slot) '' K := by
    rintro ⟨u, hu, rfl⟩
    change |abscissa u| ≤ 3 at hu
    have mid : u ∈ Ioo (0 : I) 1 := by
      refine ⟨unitInterval.pos_iff_ne_zero.mpr ?_, unitInterval.lt_one_iff_ne_one.mpr ?_⟩
      all_goals rintro rfl; norm_num [abscissa] at hu
    rcases out with zero | one | far
    · exact (W.clock_mid i mid).1.ne' zero
    · exact (W.clock_mid i mid).2.ne one
    · apply far
      exact ⟨_, mem_ball_zero_iff.mpr (strand_interior W.b i mid),
        ((W.before i (slot u)).trans (W.E.path_slot W.b i u)).symm⟩
  filter_upwards [closed.isOpen_compl.mem_nhds away] with z hz
  obtain ⟨w,rfl⟩ := (W.tick i).surjective z
  rw [W.before, W.after]
  rcases slot_cases w with ⟨q,u,_,rfl⟩ | ⟨u,rfl⟩
  · rw [path_side, path_side]
  have far : ¬ |abscissa u| ≤ 3 := fun hu => hz ⟨u, hu, rfl⟩
  rw [path_slot, path_slot, Template.fixed W.b i (lt_of_not_ge far).le]

private theorem arm_near {F G : ArcSystem Edge} (i : F.Arm) (j : G.Arm)
    (start : i.start = j.start) (side : i.side = j.side) :
    ∀ᶠ u in 𝓝 (0 : I), i.time u ∈ uIcc (j.time 0) (j.time 1) := by
  have inner := j.time_open (t := 1) one_ne_zero
  have tend : Tendsto i.time (𝓝 0) (𝓝 j.start) := by
    rw [← start, ← i.time_zero]
    exact i.time_continuous.tendsto _
  rw [j.time_zero]
  cases sj : j.side
  · have lt : j.start < j.time 1 := by simpa only [ArcSystem.Arm.start, sj,
      Bool.false_eq_true, ↓reduceIte] using inner.1
    filter_upwards [tend.eventually_lt_const lt] with u hu
    have inc : i.start < i.stop := by
      simpa only [ArcSystem.Arm.start, ArcSystem.Arm.stop, side, sj, Bool.false_eq_true,
        ↓reduceIte] using i.gap.lt
    have mu := i.time_mem u
    rw [uIcc_of_le inc.le, start] at mu
    exact mem_uIcc.mpr (.inl ⟨mu.1, hu.le⟩)
  · have lt : j.time 1 < j.start := by
      simpa only [ArcSystem.Arm.start, sj, ↓reduceIte] using inner.2
    filter_upwards [tend.eventually_const_lt lt] with u hu
    have dec : i.stop < i.start := by
      simpa only [ArcSystem.Arm.start, ArcSystem.Arm.stop, side, sj, ↓reduceIte] using i.gap.lt
    have mu := i.time_mem u
    rw [uIcc_of_ge dec.le, start] at mu
    exact mem_uIcc.mpr (.inr ⟨hu.le, mu.2⟩)

theorem arm_shared {F G : ArcSystem Edge} (i : F.Arm) (j : G.Arm)
    (start : i.start = j.start) (side : i.side = j.side)
    (near : F.f i.gap.e =ᶠ[𝓝 i.start] G.f j.gap.e) :
    SharedStart (i.path F.f) (j.path G.f) := by
  have tend : Tendsto i.time (𝓝 0) (𝓝 i.start) := by
    rw [← i.time_zero]
    exact i.time_continuous.tendsto _
  refine ⟨?_, (G.inj j.gap.e).comp j.time_injective, ?_⟩
  · rw [i.path_zero, j.path_zero, ← start]
    exact near.eq_of_nhds
  filter_upwards [arm_near i j start side, tend.eventually near] with u mem same
  obtain ⟨v, _, hv⟩ := intermediate_value_uIcc j.time_continuous.continuousOn mem
  exact ⟨v, (congrArg (G.f j.gap.e) hv).trans same.symm⟩

theorem crossing_shared (hf : Cross e f)
    (same : (Concrete.parameters V).crossingParameter e f hf =
      (Concrete.parameters U).crossingParameter e f hf)
    (near : A.path e =ᶠ[𝓝 ((Concrete.parameters U).crossingParameter e f hf)] B.path e)
    (out : Bool) :
    SharedStart ((A.crossingArm (Concrete.exactArcs U) e f hf out).path A.path)
      ((B.crossingArm (Concrete.exactArcs V) e f hf out).path B.path) := by
  have a := A.crossingArm_spec (Concrete.exactArcs U) e f hf out
  have b := B.crossingArm_spec (Concrete.exactArcs V) e f hf out
  apply arm_shared _ _ (a.2.1.trans (b.2.1.trans same).symm)
    (a.2.2.1.trans b.2.2.1.symm)
  erw [a.1, b.1, a.2.1]
  exact near

private theorem turnSign_iff {U : Drawing} (A : Chart U) {e f : Fin theta2610SimpleGraph.numEdges}
    (hf : theta2610SimpleGraph.mustCross e f = true) :
    A.turnSign (Concrete.exactArcs U) e f = true ↔
      ¬ 0 < (A.crossing_tripod (Concrete.exactArcs U) e f hf false 0 1 2
        (by decide) (by decide)).turn := by
  unfold PlaneFamily.turnSign
  rw [dite_eq_left hf, decide_eq_true_iff]

include W

theorem outside_sign (he : t.Outside e) (hf : Cross e f) :
    A.turnSign (Concrete.exactArcs U) e f = B.turnSign (Concrete.exactArcs V) e f := by
  have rev := (theta2610SimpleGraph.mustCross_symm f e).trans hf
  have near := crossing_shared hf (W.outside_time he hf) (W.fixed _ he).eventuallyEq
  have out : A.path f ((Concrete.parameters U).crossingParameter f e rev) ∉
      W.J '' Metric.ball 0 4 :=
    disjoint_left.mp (W.avoids e he) ⟨_, A.crossing_center hf⟩
  have second := crossing_shared rev (W.off_time he rev) (W.germ (.inr (.inr out))) true
  have a := A.crossing_tripod (Concrete.exactArcs U) e f hf false 0 1 2 (by decide) (by decide)
  have b := B.crossing_tripod (Concrete.exactArcs V) e f hf false 0 1 2 (by decide) (by decide)
  have turns := a.same_initial b (near true) second (near false)
  exact Bool.eq_iff_iff.mpr ((turnSign_iff A hf).trans
    ((not_congr (iff_of_eq (congrArg (fun z : ℝ => 0 < z) turns))).trans (turnSign_iff B hf).symm))

omit W in
private theorem terminal_side (F : ArcSystem Edge) (v : Fin 17) (e : Edge) :
    (F.terminalArm v e).side = true ↔ terminalTime theta2610SimpleGraph v e = 1 := by
  let i := F.terminalArm v e
  have s : i.start = terminalTime theta2610SimpleGraph v e := F.terminalArm_start v e
  change i.side = true ↔ _
  rcases terminalTime_end theta2610SimpleGraph v e with a | a
  · rw [a] at s ⊢
    simp only [zero_ne_one, iff_false]
    intro side
    rw [ArcSystem.Arm.start, side, ite_eq_left rfl] at s
    exact i.gap.lt.not_ge (s.trans_le unitInterval.nonneg')
  · rw [a] at s ⊢
    simp only [iff_true]
    by_contra side
    rw [ArcSystem.Arm.start, ite_eq_right side] at s
    exact i.gap.lt.not_ge (unitInterval.le_one'.trans_eq s.symm)

theorem terminal_shared (v : Fin 17) (e : Edge) :
    SharedStart (((A.system (Concrete.exactArcs U)).terminalArm v e).path A.path)
      (((B.system (Concrete.exactArcs V)).terminalArm v e).path B.path) := by
  let F : ArcSystem Edge := A.system (Concrete.exactArcs U)
  let G : ArcSystem Edge := B.system (Concrete.exactArcs V)
  refine arm_shared (F.terminalArm v e) (G.terminalArm v e)
    ((F.terminalArm_start v e).trans (G.terminalArm_start v e).symm)
    (Bool.eq_iff_iff.mpr ((terminal_side F v e).trans (terminal_side G v e).symm)) ?_
  rw [F.terminalArm_edge, G.terminalArm_edge, F.terminalArm_start]
  exact W.germ ((terminalTime_end theta2610SimpleGraph v e).imp_right Or.inl)

theorem oriented (h : Oriented A) : Oriented B := by
  obtain ⟨a, pos⟩ := h
  let G : ArcSystem Edge := B.system (Concrete.exactArcs V)
  have x := W.terminal_shared 0 0
  have y := W.terminal_shared 0 8
  have z := W.terminal_shared 0 2
  have b := G.terminal_tripod 0 0 8 2 (by decide) (by decide) (by decide)
    (by rw [← G.terminalArm_root, ← G.terminalArm_root]
        exact x.1.symm.trans (a.fg.1.trans y.1))
    (by rw [← G.terminalArm_root, ← G.terminalArm_root]
        exact y.1.symm.trans (a.gh.1.trans z.1))
  exact ⟨b, pos.trans_eq (a.same_initial b x y z)⟩

end Db666.R3.Patch

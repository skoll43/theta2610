import KEvents
import KBank
import KMeets
import D2PairCrossRays

/-!
# K2. Directions at an interior chord crossing

The first leg is traversed toward the exterior vertex and the second
away from it. Each leg is parametrized from its incident vertex, which
can be either end of the stored edge.
-/

open Set Filter Topology
open scoped unitInterval

namespace Db666.D2Geometry.KChord

open D2Plane D2Incidence ContinuousCrossingOrder Theta2610Encoder

variable {S : S2JordanSchoenfliesModel} [TopologicalSpace S.Point]
variable {T : TopologicalS2Thrackle S theta2610SimpleGraph} {P : ParameterizedEdges T}
variable {D : PlanarDrawing P} {e : Edge} {r : ℝ}
variable (L M : KChord D e r)

/-- True when increasing chord time follows the stored edge orientation. -/
def along (b : Bool) : Bool :=
  if b then !KCompare.atTail (L.pick b).label else KCompare.atTail (L.pick b).label

noncomputable def direction (C : CrossBlocks D) (s : Bool × Bool) : Plane :=
  orientRay (L.along s.1) (C.frames.ray (L.pick s.1).f (M.pick s.2).f)

private noncomputable def legTime (t : I) : I :=
  ⟨|2 * (t : ℝ) - 1|, abs_nonneg _, abs_le.mpr
    ⟨by linarith [t.2.1], by linarith [t.2.2]⟩⟩

private noncomputable def half (b : Bool) : Set I :=
  if b then Iio hubTime else Ioi hubTime

private theorem legTime_left (t : I) (ht : t ≤ hubTime) :
    (legTime t : ℝ) = 1 - 2 * (t : ℝ) := by
  change (t : ℝ) ≤ 1 / 2 at ht
  rw [legTime]
  dsimp
  rw [abs_of_nonpos (by linarith : 2 * (t : ℝ) - 1 ≤ 0)]
  ring

private theorem legTime_right (t : I) (ht : hubTime < t) :
    (legTime t : ℝ) = 2 * (t : ℝ) - 1 := by
  change 1 / 2 < (t : ℝ) at ht
  exact abs_of_pos (by linarith : 0 < 2 * (t : ℝ) - 1)

private theorem path_left {t : I} (ht : t ≤ hubTime) :
    L.path t = L.first.leg.path (legTime t) := by
  unfold path
  rw [Path.trans_apply, dite_eq_left (show (t : ℝ) ≤ 1 / 2 from ht),
    Path.symm_apply, Function.comp_apply]
  exact congrArg L.first.leg.path (Subtype.ext (legTime_left t ht).symm)

private theorem path_right {t : I} (ht : hubTime < t) :
    L.path t = L.last.leg.path (legTime t) := by
  unfold path
  rw [Path.trans_apply, dite_eq_right (show ¬(t : ℝ) ≤ 1 / 2 from ht.not_ge)]
  exact congrArg L.last.leg.path (Subtype.ext (legTime_right t ht).symm)

private theorem in_half (ex : ExactArcs T) {b : Bool} {i w : I}
    (hw : w ∈ Ioo (0 : I) 1) (eq : (L.pick b).leg.path w = L.path i) :
    i ∈ half b := by
  cases b
  · change hubTime < i
    by_contra! h
    exact hw.1.ne' ((L.fork ex).2 _ _ ((L.path_left h).symm.trans eq.symm)).2
  · change i < hubTime
    rcases lt_trichotomy i hubTime with lt | h | gt
    · exact lt
    · subst i
      have same := L.first.leg.path_injective (eq.trans (L.path_left le_rfl))
      have zero : legTime hubTime = 0 := Subtype.ext (by
        rw [legTime_left _ le_rfl]
        norm_num [hubTime])
      exact (hw.1.ne' (same.trans zero)).elim
    · exact (hw.1.ne' ((L.fork ex).2 _ _ (eq.trans (L.path_right gt))).1).elim

/-- The local parameter in the original edge is continuous on the entire
interval. It represents the chord on the selected open half. -/
private theorem retime (b : Bool) :
    ∃ u : I → I, Continuous u ∧
      (if L.along b then StrictMonoOn u (half b) else StrictAntiOn u (half b)) ∧
      ∀ t ∈ half b, L.path t = D.path (L.pick b).f (u t) := by
  have rev : StrictAntiOn legTime (half true) := by
    intro t ht s hs lt
    change t < hubTime at ht
    change s < hubTime at hs
    change (legTime s : ℝ) < legTime t
    rw [legTime_left t ht.le, legTime_left s hs.le]
    linarith [show (t : ℝ) < s from lt]
  have inc : StrictMonoOn legTime (half false) := by
    intro t ht s hs lt
    change (legTime t : ℝ) < legTime s
    rw [legTime_right t ht, legTime_right s hs]
    linarith [show (t : ℝ) < s from lt]
  let x := L.pick b
  let a := terminalTime theta2610SimpleGraph x.v x.f
  have ct : Continuous legTime :=
    ((continuous_const.mul continuous_subtype_val).sub continuous_const).abs.subtype_mk _
  refine ⟨chordTime a x.z ∘ legTime, (chordTime_continuous _ _).comp ct, ?_, ?_⟩
  · change if (if b then !KCompare.atTail x.label else KCompare.atTail x.label) then
      StrictMonoOn _ _ else StrictAntiOn _ _
    rcases x.side with ⟨tail, _⟩ | ⟨head, _⟩
    · have mono := (chordTime_mono a x.z).mpr (lt_of_le_of_ne
        (show a ≤ x.z by rw [show a = 0 from tail]; exact unitInterval.nonneg') x.leg.ne)
      rw [x.atTail_iff.mpr tail]
      cases b
      · exact mono.comp_strictMonoOn inc
      · exact mono.comp_strictAntiOn rev
    · have anti := (chordTime_anti a x.z).mpr (lt_of_le_of_ne
        (show x.z ≤ a by rw [show a = 1 from head]; exact unitInterval.le_one') x.leg.ne.symm)
      rw [Bool.eq_false_iff.mpr (mt x.atTail_iff.mp (head.trans_ne one_ne_zero))]
      cases b
      · exact anti.comp_strictMonoOn inc
      · exact anti.comp_strictAntiOn rev
  · intro t h
    cases b
    · exact L.path_right h
    · exact L.path_left (le_of_lt h)

private theorem transfer {f g : I → Plane} {u : I → I} {i : I} {V : Set I}
    {d : Plane} {forward : Bool} (ct : Continuous u) (near : V ∈ 𝓝 i)
    (order : if forward then StrictMonoOn u V else StrictAntiOn u V)
    (trace : ∀ t ∈ V, f t = g (u t))
    (back : StartsToward g (u i) 0 (-d)) (next : StartsToward g (u i) 1 d) :
    (∀ {j : I}, j < i → StartsToward f i j (-(orientRay forward d))) ∧
    ∀ {j : I}, i < j → StartsToward f i j (orientRay forward d) := by
  have hi := mem_of_mem_nhds near
  have left : ∀ᶠ t in 𝓝 i, u t < u i → ∃ a : ℝ, 0 < a ∧ f t - f i = a • (-d) := by
    filter_upwards [near, (ct.tendsto i).eventually back] with t ht h lt
    rw [trace t ht, trace i hi]
    exact h (mem_uIcc.mpr (.inr ⟨unitInterval.nonneg', lt.le⟩)) lt.ne
  have right : ∀ᶠ t in 𝓝 i, u i < u t → ∃ a : ℝ, 0 < a ∧ f t - f i = a • d := by
    filter_upwards [near, (ct.tendsto i).eventually next] with t ht h lt
    rw [trace t ht, trace i hi]
    exact h (mem_uIcc.mpr (.inl ⟨lt.le, unitInterval.le_one'⟩)) lt.ne'
  constructor
  · intro j ji
    filter_upwards [near, left, right] with t ht l r mem ne
    rw [uIcc_of_ge ji.le] at mem
    have ti := mem.2.lt_of_ne ne
    cases forward
    · simpa only [orientRay, Bool.false_eq_true, ↓reduceIte, neg_neg] using
        r ((show StrictAntiOn u V from order) ht hi ti)
    · exact l ((show StrictMonoOn u V from order) ht hi ti)
  · intro j ij
    filter_upwards [near, left, right] with t ht l r mem ne
    rw [uIcc_of_le ij.le] at mem
    have it := mem.1.lt_of_ne ne.symm
    cases forward
    · exact l ((show StrictAntiOn u V from order) hi ht it)
    · exact r ((show StrictMonoOn u V from order) hi ht it)

theorem directions (B : D.KAdapted e r) (ex : ExactArcs T) (C : CrossBlocks D)
    {s : Bool × Bool} {i : I}
    (hc : theta2610SimpleGraph.mustCross (L.pick s.1).f (M.pick s.2).f = true)
    (hi : L.path i ∈ L.contact M s) :
    (0 < i ∧ i < 1) ∧
    (∀ {j : I}, j < i → StartsToward L.path i j (-(L.direction M C s))) ∧
    ∀ {j : I}, i < j → StartsToward L.path i j (L.direction M C s) := by
  let x := L.pick s.1
  let y := M.pick s.2
  have center := x.leg_crossing_unique y ex hc hi.1 hi.2
  have outside := B.sep.crossing ex x.ne y.ne hc
  rw [← center] at outside
  constructor
  · rw [unitInterval.pos_iff_ne_zero, unitInterval.lt_one_iff_ne_one]
    constructor
    · rintro rfl
      rw [L.path_start, L.first.level] at outside
      exact lt_irrefl _ outside
    · rintro rfl
      rw [L.path_end, L.last.level] at outside
      exact lt_irrefl _ outside
  obtain ⟨w, hw⟩ := hi.1
  have part := L.in_half ex (x.leg_crossing_interior B ex y.ne hc (hw.trans center)) hw
  have near : half s.1 ∈ 𝓝 i := by
    have op : IsOpen (half s.1) := by unfold half; split <;> [exact isOpen_Iio; exact isOpen_Ioi]
    exact op.mem_nhds part
  obtain ⟨u, ct, order, trace⟩ := L.retime s.1
  have atCross := D.path_injective x.f ((trace i part).symm.trans center)
  have mid := P.crossingParameter_interior _ _ hc
  rw [← atCross] at mid
  exact transfer ct near order trace ((C.k_directions hc atCross).1 mid.1)
    ((C.k_directions hc atCross).2 mid.2)

theorem directions_swap (B : D.KAdapted e r) (ex : ExactArcs T) (C : CrossBlocks D)
    {s : Bool × Bool} {i : I}
    (hc : theta2610SimpleGraph.mustCross (L.pick s.1).f (M.pick s.2).f = true)
    (hi : M.path i ∈ L.contact M s) :
    (0 < i ∧ i < 1) ∧
    (∀ {j : I}, j < i → StartsToward M.path i j (-(M.direction L C s.swap))) ∧
    ∀ {j : I}, i < j → StartsToward M.path i j (M.direction L C s.swap) :=
  M.directions L B ex C (s := s.swap)
    ((theta2610SimpleGraph.mustCross_symm _ _).trans hc) ⟨hi.2, hi.1⟩

end Db666.D2Geometry.KChord

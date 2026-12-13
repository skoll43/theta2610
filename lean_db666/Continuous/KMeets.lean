import KAdapted
import KTripod
import KBank

/-!
# K2. Directed membership in a truncated leg

The cut edge is e. The Python query `meets_leg_lit(g,f,v)` asks whether
the crossing of f and g belongs to the leg based at v on f. Width
separation excludes the crossing from the entire removed interval.
The two directed queries therefore select precisely a common crossing
of the two leg interiors.
-/

open Set
open scoped unitInterval

namespace Db666

open Theta2610Encoder D2Orientation KSignedSum

namespace KCompare

/-- A cut-adjacent edge has just one leg. Otherwise the tail and head
use the two opposite orders of the crossings along the stored edge. -/
def meetsLeg (e g : Edge) (p : Label) : Bit :=
  if theta2610SimpleGraph.mustCross p.1 e then
    if atTail p then .lit (orderLiteral p.1 g e) else .lit (orderLiteral p.1 e g)
  else .const true

theorem meetsLeg_below {e g : Edge} {p : Label} (hge : g ≠ e)
    (hc : theta2610SimpleGraph.mustCross p.1 g = true) : (meetsLeg e g p).below 1939 := by
  unfold meetsLeg
  split
  · rename_i hit
    split
    · exact order_bound hc hit hge
    · exact order_bound hit hc hge.symm
  · trivial

end KCompare

namespace D2Geometry.KPortAt

open D2Incidence D2Plane ContinuousCrossingOrder

variable {S : S2JordanSchoenfliesModel} [TopologicalSpace S.Point]
variable {T : TopologicalS2Thrackle S theta2610SimpleGraph} {P : ParameterizedEdges T}
variable {D : PlanarDrawing P} {e g : Edge} {r : ℝ}
variable {C : CrossBlocks D} {fn : Assign}
variable (x y : KPortAt D e r)

/-- At every point strictly outside the band, membership is a strict
comparison with the contact parameter. -/
theorem mem_leg_iff (B : D.KAdapted e r) {u : I}
    (out : r < tubeHeight (range (D.path e)) (D.path x.f u)) :
    D.path x.f u ∈ range x.leg.path ↔
      if KCompare.atTail x.label then u < x.t else x.t < u := by
  have outside : u ∉ uIcc x.t x.z := fun hu => out.not_ge (x.low B.pieces hu)
  rw [x.leg.path_range, (D.path_injective x.f).mem_set_image]
  rcases x.side with ⟨tail, lt⟩ | ⟨head, lt⟩
  · rw [tail, uIcc_of_le unitInterval.nonneg', ite_eq_left (x.atTail_iff.mpr tail)]
    rw [uIcc_of_ge lt.le] at outside
    exact ⟨fun h => h.2.trans_lt lt,
      fun h => ⟨unitInterval.nonneg', le_of_not_gt fun hz => outside ⟨hz.le, h.le⟩⟩⟩
  · rw [head, uIcc_of_ge unitInterval.le_one',
      ite_eq_right (mt x.atTail_iff.mp (head.trans_ne one_ne_zero))]
    rw [uIcc_of_le lt.le] at outside
    exact ⟨fun h => lt.trans_le h.1,
      fun h => ⟨le_of_not_gt fun hz => outside ⟨h.le, hz.le⟩, unitInterval.le_one'⟩⟩

theorem meets_leg_iff (B : D.KAdapted e r) (ex : ExactArcs T)
    (hge : g ≠ e) (hc : theta2610SimpleGraph.mustCross x.f g = true)
    (keep : Agrees 1939 C.bandPrimary fn) :
    (KCompare.meetsLeg e g x.label).eval fn = true ↔
      D.path x.f (P.crossingParameter x.f g hc) ∈ range x.leg.path := by
  rw [x.mem_leg_iff B (B.sep.crossing ex x.ne hge hc), KCompare.meetsLeg]
  by_cases hit : theta2610SimpleGraph.mustCross x.f e = true
  · rw [ite_eq_left (show theta2610SimpleGraph.mustCross x.label.1 e = true from hit)]
    have time : x.t = P.crossingParameter x.f e hit := P.kTime_cross x.ne hit
    rw [time, show x.label.1 = x.f from rfl]
    split
    · rw [Bit.eval, order_eval keep hc hit hge]
      change decide (P.crossingTime x.f g < P.crossingTime x.f e) = true ↔ _
      rw [decide_eq_true_iff, P.crossingTime_eq_parameter _ _ hc,
        P.crossingTime_eq_parameter _ _ hit]
      rfl
    · rw [Bit.eval, order_eval keep hit hc hge.symm]
      change decide (P.crossingTime x.f e < P.crossingTime x.f g) = true ↔ _
      rw [decide_eq_true_iff, P.crossingTime_eq_parameter _ _ hit,
        P.crossingTime_eq_parameter _ _ hc]
      rfl
  · rw [ite_eq_right (show ¬theta2610SimpleGraph.mustCross x.label.1 e = true from hit)]
    have endpt : ¬(0 < x.t ∧ x.t < 1) := mt (P.kTime_interior_iff x.ne).mp hit
    have mid : 0 < P.crossingParameter x.f g hc ∧ P.crossingParameter x.f g hc < 1 :=
      P.crossingParameter_interior _ _ hc
    refine iff_of_true rfl ?_
    rcases x.side with ⟨tail, lt⟩ | ⟨head, lt⟩
    · rw [ite_eq_left (x.atTail_iff.mpr tail)]
      exact mid.2.trans_le (le_of_not_gt fun h => endpt ⟨unitInterval.nonneg'.trans_lt lt, h⟩)
    · rw [ite_eq_right (mt x.atTail_iff.mp (head.trans_ne one_ne_zero))]
      exact lt_of_le_of_lt (le_of_not_gt fun h => endpt ⟨h, lt.trans_le unitInterval.le_one'⟩)
        mid.1

private theorem cross_ne (hc : theta2610SimpleGraph.mustCross x.f y.f = true) : x.f ≠ y.f := by
  intro eq
  rw [eq, theta2610SimpleGraph.mustCross_irrefl] at hc
  contradiction

private theorem cross_eq (hc : theta2610SimpleGraph.mustCross x.f y.f = true)
    (rev : theta2610SimpleGraph.mustCross y.f x.f = true) :
    D.path x.f (P.crossingParameter x.f y.f hc) =
      D.path y.f (P.crossingParameter y.f x.f rev) := by
  have ne := x.cross_ne y hc
  rw [← P.kTime_cross ne hc, ← P.kTime_cross ne.symm rev]
  exact D.kTime_symm ne

theorem leg_crossing_unique (ex : ExactArcs T)
    (hc : theta2610SimpleGraph.mustCross x.f y.f = true) {p : Plane}
    (hx : p ∈ range x.leg.path) (hy : p ∈ range y.leg.path) :
    p = D.path x.f (P.crossingParameter x.f y.f hc) := by
  have ne := x.cross_ne y hc
  have on : p ∈ range (D.path x.f) ∩ range (D.path y.f) := by
    rw [x.leg.path_range] at hx
    rw [y.leg.path_range] at hy
    exact ⟨image_subset_range _ _ hx, image_subset_range _ _ hy⟩
  rw [D.kTime_inter ex ne, P.kTime_cross ne hc] at on
  exact on

theorem legs_meet_iff (B : D.KAdapted e r) (ex : ExactArcs T)
    (hc : theta2610SimpleGraph.mustCross x.f y.f = true)
    (keep : Agrees 1939 C.bandPrimary fn) :
    ((KCompare.meetsLeg e y.f x.label).eval fn = true ∧
      (KCompare.meetsLeg e x.f y.label).eval fn = true) ↔
    (range x.leg.path ∩ range y.leg.path).Nonempty := by
  have rev := (theta2610SimpleGraph.mustCross_symm y.f x.f).trans hc
  rw [x.meets_leg_iff B ex y.ne hc keep, y.meets_leg_iff B ex x.ne rev keep,
    ← x.cross_eq y hc rev]
  refine ⟨fun h => ⟨_, h⟩, ?_⟩
  rintro ⟨p, h⟩
  exact (x.leg_crossing_unique y ex hc h.1 h.2) ▸ h

theorem leg_crossing_interior (B : D.KAdapted e r) (ex : ExactArcs T)
    (hge : g ≠ e) (hc : theta2610SimpleGraph.mustCross x.f g = true) {t : I}
    (eq : x.leg.path t = D.path x.f (P.crossingParameter x.f g hc)) :
    t ∈ Ioo (0 : I) 1 := by
  rw [mem_Ioo, unitInterval.pos_iff_ne_zero, unitInterval.lt_one_iff_ne_one]
  constructor
  · rintro rfl
    change D.path x.f (chordTime (terminalTime theta2610SimpleGraph x.v x.f) x.z 0) = _ at eq
    rw [chordTime_zero] at eq
    have base := D.path_injective x.f eq
    rcases terminalTime_end theta2610SimpleGraph x.v x.f with h | h
    · exact P.crossingParameter_ne_zero _ _ hc (base.symm.trans h)
    · exact P.crossingParameter_ne_one _ _ hc (base.symm.trans h)
  · rintro rfl
    have outside := B.sep.crossing ex x.ne hge hc
    rw [← eq, x.leg.path_level] at outside
    exact lt_irrefl _ outside

theorem legs_meet_unique (B : D.KAdapted e r) (ex : ExactArcs T)
    (hc : theta2610SimpleGraph.mustCross x.f y.f = true)
    (meet : (range x.leg.path ∩ range y.leg.path).Nonempty) :
    ∃ i ∈ Ioo (0 : I) 1, ∃ j ∈ Ioo (0 : I) 1,
      x.leg.path i = y.leg.path j ∧
      x.leg.path i = D.path x.f (P.crossingParameter x.f y.f hc) ∧
      ∀ s t, x.leg.path s = y.leg.path t → s = i ∧ t = j := by
  obtain ⟨p, hx, hy⟩ := meet
  have center := x.leg_crossing_unique y ex hc hx hy
  obtain ⟨i, rfl⟩ := hx
  obtain ⟨j, eq⟩ := hy
  have rev := (theta2610SimpleGraph.mustCross_symm y.f x.f).trans hc
  refine ⟨i, x.leg_crossing_interior B ex y.ne hc center, j,
    y.leg_crossing_interior B ex x.ne rev (eq.trans (center.trans (x.cross_eq y hc rev))),
    eq.symm, center, ?_⟩
  intro s t same
  have first := x.leg_crossing_unique y ex hc (mem_range_self s) ⟨t, same.symm⟩
  have hit := first.trans center.symm
  exact ⟨x.leg.path_injective hit, y.leg.path_injective (same.symm.trans (hit.trans eq.symm))⟩

end D2Geometry.KPortAt
end Db666

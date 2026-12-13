import K13Ranks
import K13Ports
import K13Projection
import D2ChordTables

/-!
# The three parameter times of a claw

A terminal meeting with a spoke is its tip, since a residual edge
avoids the hub. The other meetings are transverse. The rank comparison
therefore uses the same order as the actual parameters, including the
two sentinel ranks at the ends of the interval.
-/

open scoped unitInterval

namespace Db666.K13

open Theta2610Encoder D2Incidence D2Geometry ContinuousCrossingOrder

theorem isSpoke_false_iff (p : Bool) (f : Edge) :
    isSpoke p f = false ↔ ¬ Incident theta2610SimpleGraph f (hub p) := by
  change isSpoke p f = false ↔ ¬ (hub p = KCompare.tail f ∨ hub p = KCompare.head f)
  revert p f
  decide

abbrev clawInput (p : Bool) (i j : Arm) (lt : i < j) (f : Edge) (hf : isSpoke p f = false) :
    ChordInput where
  c := twoCut p i j lt
  f := f
  residual := ⟨residual_ne_spoke hf i, residual_ne_spoke hf j⟩
  off := (isSpoke_false_iff p f).mp hf

variable {S : S2JordanSchoenfliesModel} [TopologicalSpace S.Point]
variable {T : TopologicalS2Thrackle S theta2610SimpleGraph} (P : ParameterizedEdges T)
variable {p : Bool} {f g d : Edge} {i j : Arm}

noncomputable def hitTime (p : Bool) (f : Edge) (k : Arm) : I :=
  if hc : theta2610SimpleGraph.mustCross f (spoke p k) = true then
    P.crossingParameter f (spoke p k) hc
  else if tipOf p (KCompare.tail f) = some k then 0 else 1

theorem hitTime_cross (hc : theta2610SimpleGraph.mustCross f (spoke p i) = true) :
    hitTime P p f i = P.crossingParameter f (spoke p i) hc := by
  rw [hitTime, dite_eq_left hc]

theorem tipOf_iff (p : Bool) (v : Vertex) (k : Arm) :
    tipOf p v = some k ↔ v = tip p k := by
  revert p v k
  decide

theorem hitTime_on (hf : isSpoke p f = false) (k : Arm) :
    OnEdge T f (P.edgePath f (hitTime P p f k)) ∧
    OnEdge T (spoke p k) (P.edgePath f (hitTime P p f k)) := by
  by_cases hc : theta2610SimpleGraph.mustCross f (spoke p k) = true
  · rw [hitTime_cross P hc]
    have hit := S.transverse_in_interior _ _ _ (P.crossingParameter_spec f _ hc)
    exact ⟨.inr (.inr hit.1), .inr (.inr hit.2)⟩
  have tipOn := (vertex_on_edge T (spoke p k) (tip p k)).mpr
    (((spoke_ends p k).incident _).mpr (.inr rfl))
  rw [hitTime, dite_eq_right hc]
  split
  · rename_i ht
    rw [Path.source]
    exact ⟨.inl rfl, by rw [show (theta2610SimpleGraph.endpoints f).1 = tip p k from
      (tipOf_iff _ _ _).mp ht]; exact tipOn⟩
  · rename_i ht
    have hh : tipOf p (KCompare.head f) = some k := by
      by_contra ne
      exact hc ((spoke_cross_iff hf k).mpr ⟨ht, ne⟩)
    rw [Path.target]
    exact ⟨.inr (.inl rfl), by rw [show (theta2610SimpleGraph.endpoints f).2 = tip p k from
      (tipOf_iff _ _ _).mp hh]; exact tipOn⟩

theorem hitTime_contact (hf : isSpoke p f = false) (k : Arm) :
    Contact T f (spoke p k) (hub p) (tip p k) (P.edgePath f (hitTime P p f k)) := by
  obtain ⟨x, ct⟩ := contact_exists T (residual_ne_spoke hf k) (spoke_ends p k)
  rw [(ct.unique _).mp (hitTime_on P hf k)]
  exact ct

theorem contact_iff_hitTime (hf : isSpoke p f = false) (k : Arm) (t : I) :
    Contact T f (spoke p k) (hub p) (tip p k) (P.edgePath f t) ↔ t = hitTime P p f k := by
  refine ⟨fun ct => ?_, fun eq => eq.symm ▸ hitTime_contact P hf k⟩
  exact P.injective f ((ct.unique _).mp (hitTime_on P hf k)).symm

theorem hitTime_mem_iff {P : ParameterizedEdges T} (D : PlanarDrawing P) (ex : ExactArcs T)
    (hf : isSpoke p f = false) (k : Arm) (t : I) :
    D.path f t ∈ Set.range (D.path (spoke p k)) ↔ t = hitTime P p f k := by
  have eq : D.path f t ∈ Set.range (D.path (spoke p k)) ↔
      P.edgePath f t ∈ Set.range (P.edgePath (spoke p k)) :=
    ⟨fun ⟨s,hs⟩ => ⟨s, D.path_eq.mp hs⟩, fun ⟨s,hs⟩ => ⟨s,D.path_eq.mpr hs⟩⟩
  refine eq.trans ((range_iff P ex _ _).trans ?_)
  constructor
  · intro h
    exact P.injective f (((hitTime_contact P hf k).unique _).mp
      ⟨(range_iff P ex f _).mp ⟨t, rfl⟩, h⟩)
  · rintro rfl
    exact (hitTime_on P hf k).2

variable (sg : Edge → Edge → Bool)
variable (anti : ∀ e g, theta2610SimpleGraph.mustCross e g = true → sg e g = !(sg g e))

theorem crossRank_lt_iff (hg : theta2610SimpleGraph.mustCross f g = true)
    (hd : theta2610SimpleGraph.mustCross f d = true) :
    crossRank (P.toCrossingPattern sg anti) hg < crossRank (P.toCrossingPattern sg anti) hd ↔
      P.crossingParameter f g hg < P.crossingParameter f d hd := by
  refine (Nat.add_lt_add_iff_right (k := 1)).trans
    ((D2Orientation.rank_iff (P.toCrossingPattern sg anti) hg hd).symm.trans ?_)
  change decide (P.crossingTime f g < P.crossingTime f d) = true ↔ _
  rw [decide_eq_true_iff, P.crossingTime_eq_parameter _ _ hg, P.crossingTime_eq_parameter _ _ hd]
  rfl

theorem hitRank_lt_crossRank_iff (p : Bool) (hg : theta2610SimpleGraph.mustCross f g = true)
    (k : Arm) :
    hitRank (P.toCrossingPattern sg anti) p f k < crossRank (P.toCrossingPattern sg anti) hg ↔
      hitTime P p f k < P.crossingParameter f g hg := by
  by_cases hc : theta2610SimpleGraph.mustCross f (spoke p k) = true
  · rw [hitTime_cross P hc, hitRank_cross _ hc]
    exact crossRank_lt_iff P sg anti hc hg
  have bounds := crossRank_bounds (P.toCrossingPattern sg anti) hg
  have inner : 0 < P.crossingParameter f g hg ∧ P.crossingParameter f g hg < 1 :=
    P.crossingParameter_interior f g hg
  rw [hitRank, hitTime, dite_eq_right hc, dite_eq_right hc]
  split
  · exact iff_of_true bounds.1 inner.1
  · exact iff_of_false bounds.2.not_gt inner.2.not_gt

theorem crossRank_lt_hitRank_iff (p : Bool) (hg : theta2610SimpleGraph.mustCross f g = true)
    (k : Arm) :
    crossRank (P.toCrossingPattern sg anti) hg < hitRank (P.toCrossingPattern sg anti) p f k ↔
      P.crossingParameter f g hg < hitTime P p f k := by
  by_cases hc : theta2610SimpleGraph.mustCross f (spoke p k) = true
  · rw [hitTime_cross P hc, hitRank_cross _ hc]
    exact crossRank_lt_iff P sg anti hg hc
  have bounds := crossRank_bounds (P.toCrossingPattern sg anti) hg
  have inner : 0 < P.crossingParameter f g hg ∧ P.crossingParameter f g hg < 1 :=
    P.crossingParameter_interior f g hg
  rw [hitRank, hitTime, dite_eq_right hc, dite_eq_right hc]
  split
  · exact iff_of_false bounds.1.not_gt inner.1.not_gt
  · exact iff_of_true bounds.2 inner.2

theorem hitRank_lt_iff (p : Bool) (f : Edge) (i j : Arm) :
    hitRank (P.toCrossingPattern sg anti) p f i < hitRank (P.toCrossingPattern sg anti) p f j ↔
      hitTime P p f i < hitTime P p f j := by
  by_cases hi : theta2610SimpleGraph.mustCross f (spoke p i) = true
  · rw [hitTime_cross P hi, hitRank_cross _ hi]
    exact crossRank_lt_hitRank_iff P sg anti p hi j
  by_cases hj : theta2610SimpleGraph.mustCross f (spoke p j) = true
  · rw [hitTime_cross P hj, hitRank_cross _ hj]
    exact hitRank_lt_crossRank_iff P sg anti p hj i
  simp only [hitRank, hitTime, dite_eq_right hi, dite_eq_right hj]
  split <;> split <;> simp

end Db666.K13

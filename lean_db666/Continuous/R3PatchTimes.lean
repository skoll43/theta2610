import R3Patch

/-!
# Parameters of a square replacement

Each old contact with an outside edge occurs at the very same
parameters after replacement. Contacts inside the square are recovered
from the two explicit clocks of the template.
-/

open Set
open scoped unitInterval

namespace Db666.R3.Patch

open D2Geometry D2Plane SphereReduction Theta2610Encoder Template Template.Exterior

variable {U V : Drawing} {A : Chart U} {B : Chart V} {t : Triple}
variable (W : Patch t A B) {e f : Edge}

theorem cross_ne (h : Cross e f) : e ≠ f := by
  rintro rfl
  exact Bool.false_ne_true ((theta2610SimpleGraph.mustCross_irrefl _).symm.trans h)

theorem time_from_meet (A : Chart U) (h : Cross e f) {s u : I} (eq : A.path e s = A.path f u) :
    (Concrete.parameters U).crossingParameter e f h = s := by
  have ne := cross_ne h
  have unique := (Concrete.parameters U).kTime_iff (Concrete.exactArcs U) ne s
  exact ((Concrete.parameters U).kTime_cross ne h).symm.trans
    (unique.mp ⟨u,A.path_eq.mp eq.symm⟩).symm

theorem clock_before (i j : Strand) (h : Cross (label t i) (label t j)) :
    (Concrete.parameters U).crossingParameter _ _ h = W.tick i (clock W.b i j) := by
  have ne : i ≠ j := fun eq => cross_ne h (congrArg (label t) eq)
  apply time_from_meet A h (u := W.tick j (clock W.b i j))
  rw [W.before,W.before]
  exact (W.E.meet_iff W.b ne _ _).mpr ⟨rfl,rfl⟩

theorem clock_after (i j : Strand) (h : Cross (label t i) (label t j)) :
    (Concrete.parameters V).crossingParameter _ _ h = W.tick i (clock (!W.b) i j) := by
  have ne : i ≠ j := fun eq => cross_ne h (congrArg (label t) eq)
  apply time_from_meet B h (u := W.tick j (clock (!W.b) i j))
  rw [W.after,W.after]
  exact (W.E.meet_iff (!W.b) ne _ _).mpr ⟨rfl,rfl⟩

include W in
theorem fixed_point {s : I} (out : A.path e s ∉ W.J '' Metric.ball 0 4) :
    A.path e s = B.path e s := by
  rcases label_cases t e with h|⟨i,rfl⟩
  · rw [W.fixed e h]
  obtain ⟨u,rfl⟩ := (W.tick i).surjective s
  rw [W.before] at out
  rw [W.before,W.after]
  exact W.E.unchanged W.b i u out

include W in
theorem fixed_meet (he : t.Outside e) {s u : I} (meet : A.path e s = A.path f u) :
    B.path e s = B.path f u := by
  have out := disjoint_left.mp (W.avoids e he) (mem_range_self s)
  rw [← W.fixed e he, meet]
  exact W.fixed_point (meet ▸ out)

include W in
theorem outside_time (he : t.Outside e) (hf : Cross e f) :
    (Concrete.parameters V).crossingParameter e f hf =
      (Concrete.parameters U).crossingParameter e f hf :=
  time_from_meet B hf (W.fixed_meet he (A.crossing_center hf))

include W in
theorem off_time (hout : t.Outside f) (hf : Cross e f) :
    (Concrete.parameters V).crossingParameter e f hf =
      (Concrete.parameters U).crossingParameter e f hf :=
  time_from_meet B hf (W.fixed_meet hout (A.crossing_center hf).symm).symm

theorem exterior_position (i : Strand) (hout : t.Outside f) (hf : Cross (label t i) f) :
    ∃ s, (Concrete.parameters U).crossingParameter _ _ hf = W.tick i s ∧
      ((∀ c j, s < clock c i j) ∨ (∀ c j, clock c i j < s)) := by
  obtain ⟨s,hs⟩ := (W.tick i).surjective ((Concrete.parameters U).crossingParameter _ _ hf)
  have hit := A.crossing_center hf
  rw [← hs,W.before] at hit
  exact ⟨_,hs.symm,(W.E.exterior_meeting _ (W.avoids f hout) W.b i s _).2 hit⟩

end Db666.R3.Patch

import R3PatchTimes

/-!
# A square patch realizes exactly the three adjacent comparisons

Four cases on a selected strand. Both contacts can be interior, both
exterior, or one of each. In the mixed cases every interior crossing
is on the same side of the outside contact in both drawings.
-/

open scoped unitInterval

namespace Db666.R3

open D2Geometry D2Plane SphereReduction Theta2610Encoder Template Template.Exterior

variable {U V : Drawing} {A : Chart U} {B : Chart V} {t : Triple}
variable {e x y : Edge}

theorem affected_iff (ex : e ≠ x) (ey : e ≠ y) (xy : x ≠ y) :
    Affected t e x y ↔ ¬ t.Outside e ∧ ¬ t.Outside x ∧ ¬ t.Outside y := by
  unfold Affected Pair Triple.Outside
  grind

theorem label_inside (t : Triple) (i : Strand) : ¬ t.Outside (label t i) := by
  cases i <;> simp [Triple.Outside, label]

namespace Patch

variable (W : Patch t A B)

include W in
private theorem mixed (i j : Strand) (out : t.Outside y)
    (hx : Cross (label t i) (label t j)) (hy : Cross (label t i) y) :
    let old := Concrete.parameters U
    let new := Concrete.parameters V
    let u := old.crossingParameter _ _ hx
    let v := old.crossingParameter _ _ hy
    let u' := new.crossingParameter _ _ hx
    let v' := new.crossingParameter _ _ hy
    (u' < v' ↔ u < v) ∧ (v' < u' ↔ v < u) := by
  obtain ⟨s,eq,ext⟩ := W.exterior_position i out hy
  dsimp only
  rw [W.clock_before i j hx,W.clock_after i j hx,W.off_time out hy,eq]
  have same : (clock (!W.b) i j < s ↔ clock W.b i j < s) ∧
      (s < clock (!W.b) i j ↔ s < clock W.b i j) := by
    rcases ext with l|r
    · exact ⟨iff_of_false (l _ _).not_gt (l _ _).not_gt,iff_of_true (l _ _) (l _ _)⟩
    · exact ⟨iff_of_true (r _ _) (r _ _),iff_of_false (r _ _).not_gt (r _ _).not_gt⟩
  rcases W.direction i with m|m
  · simp only [m.lt_iff_lt]
    exact same
  · simp only [m.lt_iff_gt]
    exact same.symm

include W in
theorem order (hx : Cross e x) (hy : Cross e y) (xy : x ≠ y) :
    ((Concrete.parameters V).crossingTime e x < (Concrete.parameters V).crossingTime e y ↔
      if Affected t e x y then
        (Concrete.parameters U).crossingTime e y < (Concrete.parameters U).crossingTime e x
      else (Concrete.parameters U).crossingTime e x < (Concrete.parameters U).crossingTime e y) := by
  have act := affected_iff (t := t) (cross_ne hx) (cross_ne hy) xy
  let p := Concrete.parameters U
  let q := Concrete.parameters V
  rw [q.crossingTime_eq_parameter e x hx, q.crossingTime_eq_parameter e y hy,
    p.crossingTime_eq_parameter e x hx, p.crossingTime_eq_parameter e y hy]
  rcases label_cases t e with out|⟨i,rfl⟩
  · rw [ite_eq_right (fun h => (act.mp h).1 out), W.outside_time out hx, W.outside_time out hy]
  rcases label_cases t x with out|⟨j,rfl⟩
  · rw [ite_eq_right (fun h => (act.mp h).2.1 out)]
    rcases label_cases t y with out'|⟨k,rfl⟩
    · rw [W.off_time out hx,W.off_time out' hy]
    · exact (W.mixed i k out hy hx).2
  rcases label_cases t y with out|⟨k,rfl⟩
  · rw [ite_eq_right (fun h => (act.mp h).2.2 out)]
    exact (W.mixed i j out hx hy).1
  rw [ite_eq_left (act.mpr ⟨label_inside t i,label_inside t j,label_inside t k⟩),
    W.clock_before i j hx,W.clock_before i k hy,W.clock_after i j hx,W.clock_after i k hy]
  change W.tick i (clock (!W.b) i j) < W.tick i (clock (!W.b) i k) ↔
    W.tick i (clock W.b i k) < W.tick i (clock W.b i j)
  rcases W.direction i with m|m
  · rw [m.lt_iff_lt,m.lt_iff_lt,clock_flip]
  · rw [m.lt_iff_gt,m.lt_iff_gt]
    exact clock_flip ..

end Patch
end Db666.R3

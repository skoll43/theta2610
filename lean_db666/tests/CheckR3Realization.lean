import R3Straightening
import R3Realization

/-! Regression checks for the compressed square and the two routes to SAT. -/

namespace Db666.CheckR3Realization

open D2Plane D2Geometry SphereReduction R3 R3.Template

theorem corners_fixed (k : Strand) (e : ℝ) (he : 0 < e) :
    squeeze e he (flatten (cornerMap k 0)) = cornerMap k 0 := by
  rw [flatten_fixed (by cases k <;> norm_num [cornerMap])]
  exact squeeze_fixed _ _ ((corner_nonpos _ _).mpr (by simp))

theorem right_roof :
    flatten (4,0) = (4,1) := by
  rw [show (4,0) = ((4,roof 4) : Plane) by norm_num [roof,max_def,min_def],flatten_roof]

theorem left_roof :
    flatten (-4,0) = (-4,1) := by
  rw [show (-4,0) = ((-4,roof (-4)) : Plane) by norm_num [roof,max_def,min_def],flatten_roof]

theorem horizontal_port (e : ℝ) (he : 0 < e) :
    (squeeze e he (flatten (4,0))).2 = 1 := by
  rw [right_roof]
  exact (squeeze_axis _ _ _).2.2.mpr rfl

theorem exterior_ray (e : ℝ) (he : 0 < e) :
    (squeeze e he (flatten (-4,-4))).2 = (squeeze e he (flatten (-4,-4))).1 := by
  rw [flatten_diagonal (.inl rfl)]
  exact (squeeze_axis _ _ _).1.mpr rfl

theorem tiny_scale (z : Plane) :
    level true (squeezeMap 0 (flatten z)) ≤ 0 := by
  rw [Template.squeeze_zero]
  exact project_mem _

theorem from_square {U : Drawing} {A : Chart U} {t : Triple} {ht : t.Valid}
    (sf : RelativeSchoenflies) (S : Square A ht) (free : Free (read A) t) :
    ∃ N : Neighborhood A ht, Nonempty (Fit N.cuts N.R) ∧ Nonempty (Site t A) := by
  obtain ⟨N,⟨F⟩⟩ := S.canFit sf free
  exact ⟨N,⟨F⟩,N.site F⟩

theorem by_move (sf : RelativeSchoenflies) (U : Drawing) :
    ∃ a, R3.fullPrefix.eval a = true :=
  sat_of_move (move_of_schoenflies sf) U

theorem by_minimum (sf : RelativeSchoenflies) (U : Drawing) :
    ∃ a, R3.fullPrefix.eval a = true :=
  sat_of_minimum sf (fit_minimum_of_schoenflies sf) U

#print axioms corners_fixed
#print axioms right_roof
#print axioms left_roof
#print axioms horizontal_port
#print axioms exterior_ray
#print axioms tiny_scale
#print axioms from_square
#print axioms by_move
#print axioms by_minimum

end Db666.CheckR3Realization

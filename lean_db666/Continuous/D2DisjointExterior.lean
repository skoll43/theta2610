import D2BandChart

/-!
# D2-06. Paths in the exterior of a metric band

Outside a closed square, one coordinate already lies beyond the square.
Move the other coordinate first. Two axis-parallel segments then suffice
to join each point to a common point. The band chart transports these
paths into the strict exterior of the band.
-/

open Set

namespace Db666.D2Geometry

open D2Plane D2Incidence ContinuousCrossingOrder

private theorem joined_outside {r : ℝ} {p q : Plane}
    (side : (p.1 = q.1 ∧ r < |p.1|) ∨ (p.2 = q.2 ∧ r < |p.2|)) :
    JoinedIn {z : Plane | r < ‖z‖} p q := by
  refine ⟨Path.segment p q, fun t => ?_⟩
  simp only [mem_ofPred_eq, Prod.norm_def, Real.norm_eq_abs, lt_max_iff,
    Path.segment_apply, AffineMap.lineMap_apply_module, Prod.fst_add, Prod.snd_add,
    Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  rcases side with ⟨h, lt⟩ | ⟨h, lt⟩
  · left
    rw [← h, show (1 - (t : ℝ)) * p.1 + t * p.1 = p.1 by ring]
    exact lt
  · right
    rw [← h, show (1 - (t : ℝ)) * p.2 + t * p.2 = p.2 by ring]
    exact lt

theorem square_exterior_connected (r : ℝ) : IsPathConnected {z : Plane | r < ‖z‖} := by
  let s := r + 1
  have high : r < |s| := (lt_add_one r).trans_le (le_abs_self s)
  refine ⟨(s, s), ?_, ?_⟩
  · simpa [Prod.norm_def] using high
  rintro ⟨x, y⟩ hz
  simp only [mem_ofPred_eq, Prod.norm_def, Real.norm_eq_abs, lt_max_iff] at hz
  rcases hz with hx | hy
  · exact JoinedIn.trans (y := (x, s))
      (joined_outside (.inr ⟨rfl, high⟩)) (joined_outside (.inl ⟨rfl, hx⟩))
  · exact JoinedIn.trans (y := (s, y))
      (joined_outside (.inl ⟨rfl, high⟩)) (joined_outside (.inr ⟨rfl, hy⟩))

variable {S : S2JordanSchoenfliesModel} {G : SimpleGraphFin}
variable [TopologicalSpace S.Point] {T : TopologicalS2Thrackle S G}
variable {P : ParameterizedEdges T} {c : Cut G} {D : PlanarDrawing P} {r : ℝ}

theorem BandChart.exterior_connected (A : BandChart D c r) :
    IsPathConnected {p : Plane | r < tubeHeight (range (D.spine c)) p} := by
  have eq : A.H '' {z : Plane | r < ‖z‖} =
      {p : Plane | r < tubeHeight (range (D.spine c)) p} := by
    rw [A.H.image_eq_preimage_symm]
    ext p
    exact not_le.symm.trans ((not_congr (A.inBand p)).trans not_le)
  rw [← eq]
  exact (square_exterior_connected r).image A.H.continuous

end Db666.D2Geometry

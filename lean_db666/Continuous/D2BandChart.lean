import D2BandIsotopy
import D2BandReadings
import D2BandCorners

/-!
# A clockwise order on the boundary of the metric band

Use a plane homeomorphism isotopic to the identity to pull the boundary
back to a norm sphere. Distinct points of that sphere on a common line
through the origin are antipodes. This also handles triples containing
an antipodal pair when comparing the three oriented determinants.
-/

open Set Filter Topology Metric

namespace Db666.D2Geometry

open D2Incidence D2Plane ContinuousCrossingOrder

variable {S : S2JordanSchoenfliesModel} {G : SimpleGraphFin}
variable [TopologicalSpace S.Point] {T : TopologicalS2Thrackle S G}
variable {P : ParameterizedEdges T} {c : Cut G} {D : PlanarDrawing P} {r : ℝ}

structure BandChart (D : PlanarDrawing P) (c : Cut G) (r : ℝ) where
  H : Plane ≃ₜ Plane
  iso : IsotopicToId H
  pos : 0 < r
  inBand : ∀ p : Plane, ‖H.symm p‖ ≤ r ↔ tubeHeight (range (D.spine c)) p ≤ r
  boundary : ∀ p : Plane, ‖H.symm p‖ = r ↔ tubeHeight (range (D.spine c)) p = r

theorem PlanarDrawing.band_chart (D : PlanarDrawing P) (exactArcs : ExactArcs T) (c : Cut G) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), Nonempty (BandChart D c r) := by
  have cont := D.spine_continuous c
  have tube := (D.spine_poly c).tube_homeomorph_isotopy cont (D.spine_injective exactArcs c)
  filter_upwards [D.direct_band exactArcs c, tube] with r B iso
  obtain ⟨H, img, isotopy⟩ := iso
  obtain ⟨pos, lt⟩ := B.adapted.width
  let φ : Plane → S.Point := D.ψ.symm ∘ OnePoint.some ∘ H
  have emb : IsOpenEmbedding φ :=
    D.ψ.symm.isOpenEmbedding.comp (OnePoint.isOpenEmbedding_coe.comp H.isOpenEmbedding)
  have level (p : Plane) : D.band c (φ p) = tubeHeight (range (D.spine c)) (H p) := by
    simp [PlanarDrawing.band, φ]
  have closed : closedBall (0 : Plane) r = φ ⁻¹' {p | D.band c p ≤ r} := by
    ext x
    change x ∈ closedBall (0 : Plane) r ↔ D.band c (φ x) ≤ r
    rw [level, tubeHeight_le (isCompact_range cont)
      (range_nonempty _) lt, ← H.injective.mem_set_image, img]
    simp [thick, OnePoint.coe_injective.eq_iff]
  have edge := congrArg frontier closed
  rw [frontier_closedBall _ pos.ne',
    ← emb.isOpenMap.preimage_frontier_eq_frontier_preimage emb.continuous,
    B.adapted.disks.frontier_in] at edge
  refine ⟨⟨H, isotopy, pos, fun x => ?_, fun x => ?_⟩⟩
  · rw [← mem_closedBall_zero_iff, closed, mem_preimage, mem_ofPred_eq, level, H.apply_symm_apply]
  · rw [← mem_sphere_zero_iff_norm, edge, mem_preimage, mem_ofPred_eq, level, H.apply_symm_apply]

private theorem parallel_scale {p q : Plane} (hp : p ≠ 0) (h : det p q = 0) :
    ∃ a : ℝ, q = a • p := by
  rw [det, sub_eq_zero] at h
  by_cases hx : p.1 = 0
  · have hy : p.2 ≠ 0 := fun hy => hp (Prod.ext hx hy)
    have hq : q.1 = 0 := (mul_eq_zero_iff_left hy).mp (by rw [← h, hx, zero_mul])
    exact ⟨q.2 / p.2, Prod.ext (by simp [hx, hq]) (div_mul_cancel₀ _ hy).symm⟩
  · refine ⟨q.1 / p.1, Prod.ext (div_mul_cancel₀ _ hx).symm ?_⟩
    rw [Prod.smul_snd, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff hx, mul_comm, h, mul_comm]

private theorem antipodes {p q : Plane} (hr : 0 < r) (hp : ‖p‖ = r) (hq : ‖q‖ = r)
    (ne : p ≠ q) (h : det p q = 0) : q = -p := by
  obtain ⟨a, rfl⟩ := parallel_scale (norm_pos_iff.mp (hr.trans_eq hp.symm)) h
  rw [norm_smul, Real.norm_eq_abs, hp] at hq
  have unit : |a| = 1 := mul_right_cancel₀ hr.ne' (hq.trans (one_mul r).symm)
  rcases (abs_eq zero_le_one).mp unit with rfl | rfl
  · exact (ne (one_smul ℝ p).symm).elim
  · simp

private theorem antipodal_pair {p q z : Plane} (hr : 0 < r)
    (hp : ‖p‖ = r) (hq : ‖q‖ = r) (hz : ‖z‖ = r) (pq : p ≠ q) (qz : q ≠ z) (zp : z ≠ p)
    (eq : det p q = 0) : det q z = det z p ∧ det q z ≠ 0 := by
  have opp := antipodes hr hp hq pq eq
  constructor
  · simp only [opp, det, Prod.fst_neg, Prod.snd_neg]
    ring
  · intro zero
    exact zp (by rw [antipodes hr hq hz qz zero, opp, neg_neg])

theorem CycleCW.sphere_trichotomy {p q z : Plane} (hr : 0 < r)
    (hp : ‖p‖ = r) (hq : ‖q‖ = r) (hz : ‖z‖ = r) (pq : p ≠ q) (qz : q ≠ z) (zp : z ≠ p) :
    CycleCW p q z ∨ CycleCW p z q := by
  have a := antipodal_pair hr hp hq hz pq qz zp
  have b := antipodal_pair hr hq hz hp qz zp pq
  have c := antipodal_pair hr hz hp hq zp pq qz
  rw [CycleCW, CycleCW, det_swap p z, det_swap z q, det_swap q p]
  simp only [neg_lt_zero]
  grind

namespace BandChart

variable (A : BandChart D c r) {x y z : Plane}

def cw (A : BandChart D c r) (x y z : Plane) : Prop :=
  CycleCW (A.H.symm x) (A.H.symm y) (A.H.symm z)

theorem cw_rotate (h : A.cw x y z) : A.cw y z x := CycleCW.rotate h

theorem cw_asymm (h : A.cw x y z) : ¬ A.cw x z y := CycleCW.asymm h

theorem cw_trichotomy (hx : tubeHeight (range (D.spine c)) x = r)
    (hy : tubeHeight (range (D.spine c)) y = r) (hz : tubeHeight (range (D.spine c)) z = r)
    (xy : x ≠ y) (yz : y ≠ z) (zx : z ≠ x) : A.cw x y z ∨ A.cw x z y :=
  CycleCW.sphere_trichotomy A.pos ((A.boundary x).mpr hx) ((A.boundary y).mpr hy)
    ((A.boundary z).mpr hz) (A.H.symm.injective.ne xy) (A.H.symm.injective.ne yz)
    (A.H.symm.injective.ne zx)

end BandChart
end Db666.D2Geometry

import D2ExteriorTurn
import D2DisjointExterior
import D2PolygonCross
import D2TubeDisk

/-!
# K §2. Clockwise boundary order for the tube of a single edge

A PL edge admits an ambient isotopy carrying a square to its metric tube
at all sufficiently small radii. Both sides are closed disks in the sphere.
Interior tripods read the clockwise order on the tube boundary. Exterior
tripods read its reverse, with the complementary disk on the left.
-/

open Set Filter Topology Metric
open scoped unitInterval

namespace Db666.D2Geometry

open D2Plane ContinuousCrossingOrder

variable {S : S2JordanSchoenfliesModel} {G : SimpleGraphFin}
variable [TopologicalSpace S.Point] {T : TopologicalS2Thrackle S G}
variable {P : ParameterizedEdges T} {e : Fin G.numEdges} {D : PlanarDrawing P} {r : ℝ}

structure KChart (D : PlanarDrawing P) (e : Fin G.numEdges) (r : ℝ) where
  H : Plane ≃ₜ Plane
  iso : IsotopicToId H
  pos : 0 < r
  inBand : ∀ p : Plane, ‖H.symm p‖ ≤ r ↔ tubeHeight (range (D.path e)) p ≤ r
  boundary : ∀ p : Plane, ‖H.symm p‖ = r ↔ tubeHeight (range (D.path e)) p = r

namespace PlanarDrawing

variable (D : PlanarDrawing P)

private theorem k_inj (e : Fin G.numEdges) : Function.Injective (D.path e) := by
  intro s t eq
  apply P.injective e
  apply D.ψ.injective
  rw [D.realize, D.realize, eq]

theorem k_disks (e : Fin G.numEdges) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), DiskPair (tubeHeight (range (D.path e)) ∘ D.ψ) r :=
  ((D.poly e).tube_pair (D.continuous e) (D.k_inj e) D.ψ).mono fun _ h => h.1

theorem k_chart (e : Fin G.numEdges) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), Nonempty (KChart D e r) := by
  have cont := D.continuous e
  have tube := (D.poly e).tube_homeomorph_isotopy cont (D.k_inj e)
  filter_upwards [D.k_disks e, tube, Ioo_mem_nhdsGT (show (0 : ℝ) < 1 from zero_lt_one)]
    with r disks iso small
  obtain ⟨H, img, isotopy⟩ := iso
  obtain ⟨pos, lt⟩ := small
  let h := tubeHeight (range (D.path e)) ∘ D.ψ
  change DiskPair h r at disks
  let φ : Plane → S.Point := D.ψ.symm ∘ OnePoint.some ∘ H
  have emb : IsOpenEmbedding φ :=
    D.ψ.symm.isOpenEmbedding.comp (OnePoint.isOpenEmbedding_coe.comp H.isOpenEmbedding)
  have level (p : Plane) : h (φ p) = tubeHeight (range (D.path e)) (H p) := by
    simp [h, φ]
  have closed : closedBall (0 : Plane) r = φ ⁻¹' {p | h p ≤ r} := by
    ext x
    change x ∈ closedBall (0 : Plane) r ↔ h (φ x) ≤ r
    rw [level, tubeHeight_le (isCompact_range cont)
      (range_nonempty _) lt, ← H.injective.mem_set_image, img]
    simp [thick, OnePoint.coe_injective.eq_iff]
  have edge := congrArg frontier closed
  rw [frontier_closedBall _ pos.ne',
    ← emb.isOpenMap.preimage_frontier_eq_frontier_preimage emb.continuous,
    disks.frontier_in] at edge
  refine ⟨⟨H, isotopy, pos, fun x => ?_, fun x => ?_⟩⟩
  · rw [← mem_closedBall_zero_iff, closed, mem_preimage, mem_ofPred_eq, level, H.apply_symm_apply]
  · rw [← mem_sphere_zero_iff_norm, edge, mem_preimage, mem_ofPred_eq, level, H.apply_symm_apply]

/-- The same radius works for every choice of the cut edge. -/
theorem k_charts :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ e, Nonempty (KChart D e r) :=
  eventually_all.mpr D.k_chart

end PlanarDrawing

namespace KChart

variable (A : KChart D e r) {x y z : Plane}

def cw (A : KChart D e r) (x y z : Plane) : Prop :=
  CycleCW (A.H.symm x) (A.H.symm y) (A.H.symm z)

theorem cw_rotate (h : A.cw x y z) : A.cw y z x := CycleCW.rotate h

theorem cw_asymm (h : A.cw x y z) : ¬ A.cw x z y := CycleCW.asymm h

theorem cw_trichotomy (hx : tubeHeight (range (D.path e)) x = r)
    (hy : tubeHeight (range (D.path e)) y = r) (hz : tubeHeight (range (D.path e)) z = r)
    (xy : x ≠ y) (yz : y ≠ z) (zx : z ≠ x) : A.cw x y z ∨ A.cw x z y :=
  CycleCW.sphere_trichotomy A.pos ((A.boundary x).mpr hx) ((A.boundary y).mpr hy)
    ((A.boundary z).mpr hz) (A.H.symm.injective.ne xy) (A.H.symm.injective.ne yz)
    (A.H.symm.injective.ne zx)

variable {f g h : I → Plane}

theorem tripod_cw {p q w : Plane} (a : Tripod f g h)
    (if' : ∀ t, tubeHeight (range (D.path e)) (f t) ≤ r)
    (ig : ∀ t, tubeHeight (range (D.path e)) (g t) ≤ r)
    (ih : ∀ t, tubeHeight (range (D.path e)) (h t) ≤ r)
    (ef : tubeHeight (range (D.path e)) (f 1) = r)
    (eg : tubeHeight (range (D.path e)) (g 1) = r)
    (eh : tubeHeight (range (D.path e)) (h 1) = r)
    (df : StartsToward f 0 1 p) (dg : StartsToward g 0 1 q) (dh : StartsToward h 0 1 w) :
    A.cw (f 1) (g 1) (h 1) ↔ CycleCW p q w := by
  have square := (a.map A.H.symm).square_turn A.pos
    (fun t => (A.inBand _).mpr (if' t)) (fun t => (A.inBand _).mpr (ig t))
    (fun t => (A.inBand _).mpr (ih t)) ((A.boundary _).mpr ef)
    ((A.boundary _).mpr eg) ((A.boundary _).mpr eh)
  rw [a.inverse_turn A.iso] at square
  exact square.symm.trans (a.germ_turn df dg dh)

theorem exterior_turn (a : Tripod f g h)
    (of' : ∀ t, r ≤ tubeHeight (range (D.path e)) (f t))
    (og : ∀ t, r ≤ tubeHeight (range (D.path e)) (g t))
    (oh : ∀ t, r ≤ tubeHeight (range (D.path e)) (h t))
    (ef : tubeHeight (range (D.path e)) (f 1) = r)
    (eg : tubeHeight (range (D.path e)) (g 1) = r)
    (eh : tubeHeight (range (D.path e)) (h 1) = r) :
    0 < a.turn ↔ A.cw (f 1) (h 1) (g 1) := by
  have exterior {p : Plane} (out : r ≤ tubeHeight (range (D.path e)) p) :
      r ≤ ‖A.H.symm p‖ := by
    apply le_of_not_gt
    intro lt
    exact lt.ne ((A.boundary p).mpr (le_antisymm ((A.inBand p).mp lt.le) out))
  rw [← a.inverse_turn A.iso]
  exact (a.map A.H.symm).exterior_turn A.pos
    (fun t => exterior (of' t)) (fun t => exterior (og t)) (fun t => exterior (oh t))
    ((A.boundary _).mpr ef) ((A.boundary _).mpr eg) ((A.boundary _).mpr eh)

/-- At the root of an exterior tripod the local clockwise order is the
reverse of the marked boundary order. -/
theorem exterior_cw {p q w : Plane} (a : Tripod f g h)
    (of' : ∀ t, r ≤ tubeHeight (range (D.path e)) (f t))
    (og : ∀ t, r ≤ tubeHeight (range (D.path e)) (g t))
    (oh : ∀ t, r ≤ tubeHeight (range (D.path e)) (h t))
    (ef : tubeHeight (range (D.path e)) (f 1) = r)
    (eg : tubeHeight (range (D.path e)) (g 1) = r)
    (eh : tubeHeight (range (D.path e)) (h 1) = r)
    (df : StartsToward f 0 1 p) (dg : StartsToward g 0 1 q) (dh : StartsToward h 0 1 w) :
    A.cw (f 1) (h 1) (g 1) ↔ CycleCW p q w :=
  (A.exterior_turn a of' og oh ef eg eh).symm.trans (a.germ_turn df dg dh)

include A in
theorem exterior_connected :
    IsPathConnected {p : Plane | r < tubeHeight (range (D.path e)) p} := by
  have eq : A.H '' {z : Plane | r < ‖z‖} =
      {p : Plane | r < tubeHeight (range (D.path e)) p} := by
    rw [A.H.image_eq_preimage_symm]
    ext p
    exact not_le.symm.trans ((not_congr (A.inBand p)).trans not_le)
  rw [← eq]
  exact (square_exterior_connected r).image A.H.continuous

end KChart
end Db666.D2Geometry

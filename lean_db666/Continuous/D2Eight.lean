import D2Straight
import D2Components
import D2StretchConnected
import D2Queries

/-!
D2-01. Pull the eight consecutive pieces back to the original sphere.
This concerns the actual boundary of the two disks at the same width
that realizes the residual-edge and external-point conditions.
-/

open Set Filter Topology
open scoped unitInterval

namespace Db666.D2Geometry

open D2Incidence D2Plane ContinuousCrossingOrder

/-- The pieces go clockwise around the removed rectangle. Their only
overlaps are the specified seam points, including the seam from 7 to 0. -/
structure Eight {X : Type} [TopologicalSpace X] (N D : Set X)
    (s : Fin 8 → Set X) (p : Fin 8 → X) : Prop where
  complement : D = (interior N)ᶜ
  common : frontier N = frontier D
  cover : frontier D = ⋃ i, s i
  connected : ∀ i, IsConnected (s i)
  compact : ∀ i, IsCompact (s i)
  consecutive : ∀ i, s i ∩ s (i + 1) = {p (i + 1)}
  separate : ∀ i j, i ≠ j → i + 1 ≠ j → j + 1 ≠ i → Disjoint (s i) (s j)

theorem eight_stretches {X : Type} [TopologicalSpace X] (φ : X ≃ₜ Sphere)
    (r : ℝ) (hr : 0 < r) (hr' : r < 1/2) :
    Eight {p | height (φ p) ≤ r} {p | r ≤ height (φ p)}
      (fun i => φ ⁻¹' stretch r i) (fun i => φ.symm (breakPoint r i)) := by
  have disks := disk_pair φ r hr (by linarith)
  change Eight {p | (height ∘ φ) p ≤ r} {p | r ≤ (height ∘ φ) p} _ _
  refine ⟨?_, disks.frontier_in.trans disks.frontier_out.symm, ?_, ?_, ?_, ?_, ?_⟩
  · rw [disks.interior_in]
    ext p
    simp
  · rw [disks.frontier_out]
    ext p
    rw [mem_iUnion]
    exact perimeter r hr hr' (φ p)
  · exact fun i => φ.isConnected_preimage.mpr (stretch_connected r hr hr' i)
  · exact fun i => φ.isCompact_preimage.mpr (stretch_compact r hr hr' i)
  · intro i
    rw [← preimage_inter, next_inter r hr hr']
    ext x
    exact φ.eq_symm_apply.symm
  · intro i j hi hj hk
    exact (nonadjacent r hr hr' i j hi hj hk).preimage φ

variable {S : S2JordanSchoenfliesModel} {G : SimpleGraphFin}
variable [TopologicalSpace S.Point] {T : TopologicalS2Thrackle S G}
variable {P : ParameterizedEdges T} {c : Cut G}

/-- Count components in the sphere, not just in the parameter interval. -/
theorem Adapted.count [T2Space S.Point] {h : S.Point → ℝ} {r : ℝ}
    (cut : Adapted P c h r) (e : Fin G.numEdges) (he : c.Residual e) :
    let K := range (P.edgePath e) ∩ {p | h p ≤ r}
    (Incident G e c.u → (connectedComponentIn K '' K).ncard = 1) ∧
    (¬ Incident G e c.u → (connectedComponentIn K '' K).ncard = 2) := by
  constructor
  · intro hu
    obtain ⟨_, _, _, _, j, cover, _⟩ := cut.legs e he hu
    exact j.component_count cover (P.edgePath e).continuous
  · intro hu
    obtain ⟨_, _, _, _, _, _, pair, _⟩ := cut.chords e he hu
    exact pair.component_count (P.edgePath e).continuous (P.injective e)

structure CutDisk (P : ParameterizedEdges T) (c : Cut G)
    (φ : S.Point ≃ₜ Sphere) (r : ℝ) : Prop where
  narrow : r < 1 / 2
  adapted : Adapted P c (height ∘ φ) r
  boundary : Eight {p | height (φ p) ≤ r} {p | r ≤ height (φ p)}
    (fun i => φ ⁻¹' stretch r i) (fun i => φ.symm (breakPoint r i))
  components : ∀ e, c.Residual e →
    let K := range (P.edgePath e) ∩ {p | height (φ p) ≤ r}
    (Incident G e c.u → (connectedComponentIn K '' K).ncard = 1) ∧
    (¬ Incident G e c.u → (connectedComponentIn K '' K).ncard = 2)

theorem Chart.small_cuts (A : Chart P c) (exactArcs : ExactArcs T) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), CutDisk P c A.coords r := by
  let _ := A.coords.symm.t2Space
  filter_upwards [A.adapted exactArcs, Ioo_mem_nhdsGT (show (0 : ℝ) < 1/2 by norm_num)]
    with r cut hr
  exact ⟨hr.2, cut, eight_stretches _ r hr.1 hr.2, cut.count⟩

/-- Main geometric construction under the straightening hypothesis. -/
theorem Straight.cut_disk (A : Straight P c) (exactArcs : ExactArcs T) :
    IsEmbedding (cutPath P c) ∧
    ∃ δ : ℝ, 0 < δ ∧ ∀ r, 0 < r → r ≤ δ → CutDisk P c A.φ r := by
  let _ := A.φ.symm.t2Space
  obtain ⟨δ, hd, hall⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp
    ((A.chart exactArcs).small_cuts exactArcs)
  exact ⟨cutPath_embedding P exactArcs c, δ, hd, fun _ hr hr' => hall ⟨hr, hr'⟩⟩

end Db666.D2Geometry

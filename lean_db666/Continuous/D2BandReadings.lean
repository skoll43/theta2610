import D2AdaptedWindows
import D2BandSigns
import D2BandStars
import D2BandOrdAlong

/-!
# Realized ports of the distance band

A boundary point admits a nearest point of the spine. We retain all such
parameters, avoiding any choice at a bend. A crossing has an actual pair
of boundary points with the two signs recorded by the primary variables.
-/

open Set Filter Topology
open scoped unitInterval

namespace Db666.D2Geometry

open D2Incidence D2Plane ContinuousCrossingOrder

variable {S : S2JordanSchoenfliesModel} {G : SimpleGraphFin}
variable [TopologicalSpace S.Point] {T : TopologicalS2Thrackle S G}
variable {P : ParameterizedEdges T} {c : Cut G}

namespace PlanarDrawing

variable {D : PlanarDrawing P} {r : ℝ}

theorem DirectBand.nearest (B : D.DirectBand c r) (e : Fin G.numEdges) (z : I)
    (hz : D.band c (P.edgePath e z) ≤ r) :
    ∃ i : I, dist (D.path e z) (D.spine c i) = D.band c (P.edgePath e z) := by
  rw [band,Function.comp_apply,D.realize,tubeHeight_coe] at hz ⊢
  obtain ⟨_, ⟨i,rfl⟩,hi⟩ := (isCompact_range (D.spine_continuous c)).exists_infDist_eq_dist
    (range_nonempty _) (D.path e z)
  have lt : Metric.infDist (D.path e z) (range (D.spine c)) < 1 :=
    (min_lt_iff.mp (hz.trans_lt B.adapted.width.2)).resolve_left (lt_irrefl _)
  exact ⟨i,by rw [min_eq_right lt.le,hi]⟩

/-- This conclusion refers to the actual common frontier of both disks. -/
theorem DirectBand.port (B : D.DirectBand c r) {e : Fin G.numEdges} {z : I}
    (hz : D.band c (P.edgePath e z) = r) :
    P.edgePath e z ∈ frontier {p | D.band c p ≤ r} ∩ frontier {p | r ≤ D.band c p} ∧
    ∃ i : I, dist (D.path e z) (D.spine c i) = r := by
  rw [B.adapted.disks.frontier_in,B.adapted.disks.frontier_out]
  obtain ⟨i,h⟩ := B.nearest e z hz.le
  exact ⟨⟨hz,hz⟩,i,h.trans hz⟩

end PlanarDrawing

section Theta

open D2Orientation Theta2610Encoder KSignedSum

variable {T : TopologicalS2Thrackle S theta2610SimpleGraph} {P : ParameterizedEdges T}
variable {c : Cut theta2610SimpleGraph} {D : PlanarDrawing P}

/-- Sign tests for both choices of traversal. They are comparisons with
the actual directed cut tangent in the original plane coordinates. -/
def CrossBlocks.BandSigns (C : CrossBlocks D) (c : Cut theta2610SimpleGraph) (r : ℝ) : Prop :=
  ∀ f e : Edge, c.Residual f → (e = c.e1 ∨ e = c.e2) →
    ∀ (hc : theta2610SimpleGraph.mustCross f e = true) (forward : Bool),
    let t := P.crossingParameter f e hc
    let tangent := if forward then C.frames.ray e f else -C.frames.ray e f
    let primary := primaryAssign (P.toCrossingPattern C.frames.sign C.frames.antisymm)
    ∃ a b, Piece (D.band c ∘ P.edgePath f) r t a b ∧
      a < t ∧ t < b ∧ D.band c (P.edgePath f a) = r ∧ D.band c (P.edgePath f b) = r ∧
      ∀ fn, Agrees 1939 primary fn →
        (0 < det tangent (D.path f a - D.path f t) ↔ (sgnAlong f e forward).eval fn = true) ∧
        (0 < det tangent (D.path f b - D.path f t) ↔ (!(sgnAlong f e forward).eval fn) = true)

theorem CrossBlocks.band_signs (C : CrossBlocks D) (exactArcs : ExactArcs T)
    (c : Cut theta2610SimpleGraph) :
    ∀ᶠ r in 𝓝[>] (0:ℝ), C.BandSigns c r := by
  unfold BandSigns
  refine eventually_all.mpr fun f => eventually_all.mpr fun e =>
    eventually_imp_distrib_left.mpr fun hf => eventually_imp_distrib_left.mpr fun he => ?_
  by_cases hc : theta2610SimpleGraph.mustCross f e = true
  · have mid := P.crossingParameter_interior f e hc
    have both := eventually_all.mpr fun b => D.band_sgnAlong C exactArcs hf he hc b
    filter_upwards [both] with r all _ b
    obtain ⟨a,d,p,lits⟩ := all b
    exact ⟨a,d,p,(p.incoming mid.1).2.1,(p.outgoing mid.2).1,
      (p.incoming mid.1).2.2,(p.outgoing mid.2).2.2,lits⟩
  · exact Eventually.of_forall fun _ h => (hc h).elim

open D2ThetaRotation

/-- Simultaneous geometric and local literal readings, in the original
metric bands. In particular there is no per-cut straightening hypothesis.
The eight arcs in DirectBand.boundary have no imposed port labels. -/
theorem theta_adapted_bands (hrot : theta2610RotOf T = .rot1) (exactArcs : ExactArcs T)
    (C : CrossBlocks D) (poles : D.Poles) :
    let primary := primaryAssign (P.toCrossingPattern C.frames.sign C.frames.antisymm)
    (∀ d : Fin 36, T.origSigmaFin d = nextDart (extractTheta2610PoleBits T).1 d) ∧
    orderCNF.eval primary = true ∧
    ∀ U : Cut theta2610SimpleGraph → Plane → Set Plane,
      (∀ c, ∀ p ∈ D.contacts c, U c p ∈ 𝓝 p) →
      ∃ ρ : ℝ, 0 < ρ ∧ (∀ c, D.Windows c (U c) ρ) ∧
        ∃ δ : ℝ, 0 < δ ∧ δ < ρ ∧ ∀ r, 0 < r → r ≤ δ → ∀ c,
          D.Localized c ρ r ∧ D.BandStars c (thetaRotations T) r ∧
          C.BandSigns c r ∧ D.BandOrderReadings c C.frames r := by
  let _ := finite_cuts theta2610SimpleGraph
  refine ⟨origSigmaFin_rotation T hrot,primaryAssign_satisfies_orderCNF _,?_⟩
  intro U hu
  obtain ⟨ρ,hρ,windows,δ,hd,lt,localized⟩ := D.adapted_windows exactArcs U hu
  have all := eventually_all.mpr fun c =>
    (D.band_poles exactArcs c poles).and
      ((C.band_signs exactArcs c).and (D.band_ordAlong exactArcs c C.frames))
  obtain ⟨ε,he,holds⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp all
  refine ⟨ρ,hρ,windows,min δ ε,lt_min hd he,(min_le_left _ _).trans_lt lt,?_⟩
  intro r hr h c
  obtain ⟨narrow,small⟩ := le_min_iff.mp h
  exact ⟨localized r hr narrow c,holds ⟨hr,small⟩ c⟩

end Theta
end Db666.D2Geometry

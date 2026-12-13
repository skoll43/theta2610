import D2AxesChart
import D2ArmPair
import D2FanTurns
import D2ContinuousPrimary
import D2GraphHomeo

/-!
# Continuous drawings on the concrete sphere

A topological crossing supplies a single local chart for both arcs. It
need not be differentiable or orientation preserving. Rotating the four
coordinate half-axes inside its square and comparing initial subarcs
derives the alternating order in the global chart.
-/
open Set Filter Topology
open scoped unitInterval

namespace Db666.D2Geometry.Concrete

open D2Plane ContinuousCrossingOrder Theta2610Encoder KSignedSum D2ThetaRotation

section General

variable {G : SimpleGraphFin} {T : TopologicalS2Thrackle model G}
variable (A : PlaneFamily (parameters T))

/-- The four clockwise tests follow from the common chart, including
when either path runs backwards along its coordinate axis. -/
theorem crossing_turns : A.CrossingTurns (exactArcs T) := by
  intro e d hc
  let h := exactArcs T
  have hd := (G.mustCross_symm d e).trans hc
  obtain ⟨J,ct,inj,center,hor,ver⟩ := axes_chart A e d hc
  have cont (i) := ct.comp_continuous (axisRay_continuous i) (axisRay_mem i)
  have pos (t : I) : |(t : ℝ)| ≤ 1 := by rw [abs_of_nonneg t.2.1]; exact t.2.2
  have neg (t : I) : |-(t : ℝ)| ≤ 1 := by rw [abs_neg]; exact pos t
  let u := fun b => (A.crossingArm h e d hc b).path A.path
  let v := fun b => (A.crossingArm h d e hd b).path A.path
  have su := A.axis_pair h e d hc (cont 0) (cont 2) (axes_fork J inj (by decide))
    (by simpa using center)
    (range_subset_iff.mpr (fun t => hor _ (pos t)))
    (range_subset_iff.mpr (fun t => hor _ (neg t)))
  have sv := A.axis_pair h d e hd (cont 1) (cont 3) (axes_fork J inj (by decide))
    (by simpa using center.trans (A.crossing_center hc))
    (range_subset_iff.mpr (fun t => ver _ (pos t)))
    (range_subset_iff.mpr (fun t => ver _ (neg t)))
  obtain ⟨rev,order⟩ := fan_turns J ct inj u v su sv
  have same : pairOrder u v rev =
      fun i => (A.crossingArms h e d hc rev i).path (A.system h).f := by
    funext i
    fin_cases i <;> rfl
  rw [same] at order
  exact ⟨rev,fun i j k ij jk => order i j k ij jk (A.crossing_tripod h e d hc rev i j k ij jk)⟩

theorem alternating : A.Alternating (exactArcs T) :=
  A.alternating_of_turns (exactArcs T) (crossing_turns A)

/-- One puncture works for every tolerance, with straight transverse
crossings, exact order, and a homeomorphism of the two edge unions. -/
theorem regularize (T : TopologicalS2Thrackle model G) :
    ∃ A : PlaneFamily (parameters T), ∀ ε : ℝ, 0 < ε →
      ∃ R : Redraw (parameters T), A.Represents (exactArcs T) R ε ∧
        (∃ J : range (edgePoint (parameters T)) ≃ₜ range (edgePoint R.edges),
          ∀ e t, J (rangeFactorization (edgePoint (parameters T)) (e,t)) =
            rangeFactorization (edgePoint R.edges) (e,t)) ∧
        ∃ D : PlanarDrawing R.edges, D.path = R.F ∧ D.ψ = Homeomorph.refl Sphere ∧
          Nonempty (CrossBlocks D) := by
  obtain ⟨B⟩ := plane_family (parameters T) (Homeomorph.refl Sphere)
  refine ⟨B,fun ε pos => ?_⟩
  obtain ⟨R,w,rest⟩ := B.regularize (exactArcs T) (alternating B) pos
  exact ⟨R,w,R.graph_homeo,rest⟩

end General

/-- For Θ only the pole rotations must be compared with the specified
permutation. The crossing signs, orders and the primary assignment use
the original continuous edge paths. -/
theorem theta {T : TopologicalS2Thrackle model theta2610SimpleGraph}
    (A : PlaneFamily (parameters T)) (rot : theta2610RotOf T = .rot1)
    (poles : (A.system (exactArcs T)).TurnPoles (extractTheta2610PoleBits T).1) :
    let primary := A.continuousPrimary (exactArcs T) (alternating A)
    (∀ d : Fin 36, T.origSigmaFin d = nextDart (extractTheta2610PoleBits T).1 d) ∧
    orderCNF.eval primary = true ∧
    ∀ ε : ℝ, 0 < ε → ∃ R : Redraw (parameters T), A.Represents (exactArcs T) R ε ∧
      ∃ D : PlanarDrawing R.edges, D.path = R.F ∧ D.ψ = Homeomorph.refl Sphere ∧
        D.Poles ∧ ∃ C : CrossBlocks D, C.bandPrimary = primary ∧
          ∃ ρ δ : ℝ, 0 < δ ∧ δ < ρ ∧ ∀ r, 0 < r → r ≤ δ → ∀ c, MarkedCut C c ρ r :=
  theta_from_turns A (exactArcs T) rot (crossing_turns A) poles

end Db666.D2Geometry.Concrete

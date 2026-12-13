import D2Regularization
import D2SystemPoles
import D2MarkedTheta

/-!
# Continuous input to the marked-band theorem

The two pole signs and the alternation of the four arms at each crossing
are tested on continuous arcs. The primary assignment below is evaluated
using the original edge parameters. The disks and ports belong to the
polygonal representative.
-/
open Set Filter Topology
open scoped unitInterval

namespace Db666.D2Geometry

open D2Plane

open D2Incidence D2Corners ContinuousCrossingOrder D2Orientation Theta2610Encoder KSignedSum

variable {S : S2JordanSchoenfliesModel} [TopologicalSpace S.Point]
variable {T : TopologicalS2Thrackle S theta2610SimpleGraph} {P : ParameterizedEdges T}

open D2ThetaRotation

/-- One approximating drawing, one assignment taken from the original
parameters, and one width bound working for every cut. -/
theorem theta_continuous_bands (A : PlaneFamily P) (h : ExactArcs T)
    (rot : theta2610RotOf T = .rot1) (alt : A.Alternating h)
    (poles : (A.system h).TurnPoles (extractTheta2610PoleBits T).1)
    {ε : ℝ} (pos : 0 < ε) :
    (∀ d : Fin 36, T.origSigmaFin d = nextDart (extractTheta2610PoleBits T).1 d) ∧
    ∃ R : Redraw P, A.Represents h R ε ∧
      ∃ D : PlanarDrawing R.edges, D.path = R.F ∧ D.ψ = Homeomorph.refl Sphere ∧
        D.Poles ∧ ∃ C : CrossBlocks D,
          let primary := primaryAssign (P.toCrossingPattern C.frames.sign C.frames.antisymm)
          C.bandPrimary = primary ∧ orderCNF.eval primary = true ∧
            ∃ ρ δ : ℝ, 0 < δ ∧ δ < ρ ∧ ∀ r, 0 < r → r ≤ δ → ∀ c, MarkedCut C c ρ r := by
  obtain ⟨R,rep,D,paths,chart,⟨C⟩⟩ := A.regularize h alt pos
  have pl : ∀ e, Nonempty (Polyline (R.F e)) := by
    rw [← paths]
    exact fun e => ⟨D.poly e⟩
  have order := (A.system h).poles_of_turns poles rep.turns pl rep.approx.inj
  have pol : D.Poles := by
    apply D.poles_of_local
    rw [paths]
    exact order
  have rot' : theta2610RotOf R.thrackle = .rot1 := rot
  obtain ⟨sig,cnf,_⟩ := theta_marked_bands rot' R.exact C pol
  have equal : C.bandPrimary =
      primaryAssign (P.toCrossingPattern C.frames.sign C.frames.antisymm) :=
    congrArg primaryAssign (R.toCrossingPattern _ _)
  rw [equal] at cnf
  exact ⟨sig,R,rep,D,paths,chart,pol,C,equal,cnf,theta_all_marked rot' R.exact C pol⟩

end Db666.D2Geometry

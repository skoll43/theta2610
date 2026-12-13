import D2ConcreteTheta
import D2ChordEncoding

/-!
# D2-02 on the concrete sphere

For a fixed list of rows the assignment is chosen before the polygonal
approximation and the width of the band. At each width all the rows of
a given cut share its tour. The batch contains only the chord fields.
-/
open Set Filter Topology
open scoped unitInterval

namespace Db666.D2Geometry.Concrete

open D2Plane ContinuousCrossingOrder Theta2610Encoder KSignedSum D2ThetaRotation ChordInput

theorem theta_chords {T : TopologicalS2Thrackle model theta2610SimpleGraph}
    (A : PlaneFamily (parameters T)) (rot : theta2610RotOf T = .rot1)
    (poles : (A.system (exactArcs T)).TurnPoles (extractTheta2610PoleBits T).1) :
    let primary := A.continuousPrimary (exactArcs T) (alternating A)
    (∀ d : Fin 36, T.origSigmaFin d = nextDart (extractTheta2610PoleBits T).1 d) ∧
    orderCNF.eval primary = true ∧
    ∀ (qs : List ChordInput) (first : ℕ), 1939 ≤ first →
      ∃ g : Assign, Agrees first primary g ∧ orderCNF.eval g = true ∧
        (batchCNF qs first).eval g = true ∧
        ∀ ε : ℝ, 0 < ε → ∃ R : Redraw (parameters T), A.Represents (exactArcs T) R ε ∧
          ∃ D : PlanarDrawing R.edges, D.path = R.F ∧ D.ψ = Homeomorph.refl Sphere ∧
            D.Poles ∧ ∃ C : CrossBlocks D, C.bandPrimary = primary ∧
              ∃ ρ δ : ℝ, 0 < δ ∧ δ < ρ ∧ ∀ r, 0 < r → r ≤ δ →
                (∀ c, MarkedCut C c ρ r) ∧ ∃ L : ChordTable C r,
                  ∀ q n, (q,n) ∈ alloc qs first → L.Realizes q n g := by
  let primary := A.continuousPrimary (exactArcs T) (alternating A)
  obtain ⟨turns,orders,redraw⟩ := theta A rot poles
  refine ⟨turns,orders,fun qs first base => ?_⟩
  obtain ⟨g,agr,prev,ok⟩ := batch_preserves qs first base primary orderCNF
    (fun k hk l hl => (orderCNF_bounded k hk l hl).trans_le base) orders
  refine ⟨g,agr,prev,ok,fun ε pos => ?_⟩
  obtain ⟨R,approx,D,path,chart,dp,C,eq,ρ,δ,hδ,small,marks⟩ := redraw ε pos
  refine ⟨R,approx,D,path,chart,dp,C,eq,ρ,δ,hδ,small,fun r hr le => ?_⟩
  obtain ⟨L⟩ := marked_chord_table R.exact (marks r hr le)
  have keep : Agrees 1939 C.bandPrimary g := by
    rw [eq]
    exact fun i hi => agr i (hi.trans_le base)
  exact ⟨marks r hr le,L,(L.read_iff keep qs first).mp ok⟩

end Db666.D2Geometry.Concrete

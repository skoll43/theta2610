import D2ChordTheta
import D2MeetCompilation

/-!
# D2-03 on the concrete sphere

One assignment covers all chord fields and directed queries in a checked
list of cuts. It is chosen before the precision, the representative and
the band radius. The last clause reads the crossing on the original edge.
-/

open Set
open scoped unitInterval

namespace Db666.D2Geometry.Concrete

open D2Plane D2Incidence ContinuousCrossingOrder Theta2610Encoder KSignedSum D2ThetaRotation

theorem theta_meets {T : TopologicalS2Thrackle model theta2610SimpleGraph}
    (A : PlaneFamily (parameters T)) (rot : theta2610RotOf T = .rot1)
    (poles : (A.system (exactArcs T)).TurnPoles (extractTheta2610PoleBits T).1) :
    let primary := A.continuousPrimary (exactArcs T) (alternating A)
    (∀ d : Fin 36, T.origSigmaFin d = nextDart (extractTheta2610PoleBits T).1 d) ∧
    orderCNF.eval primary = true ∧
    ∀ bs : List MeetBlock, MeetBlock.check bs = true →
      ∃ g : Assign, Agrees 1939 primary g ∧ orderCNF.eval g = true ∧
        (∀ b ∈ bs, b.cnf.eval g = true) ∧
        ∀ ε : ℝ, 0 < ε → ∃ R : Redraw (parameters T), A.Represents (exactArcs T) R ε ∧
          ∃ D : PlanarDrawing R.edges, D.path = R.F ∧ D.ψ = Homeomorph.refl Sphere ∧
            D.Poles ∧ ∃ C : CrossBlocks D, C.bandPrimary = primary ∧
              ∃ ρ δ : ℝ, 0 < δ ∧ δ < ρ ∧ ∀ r, 0 < r → r ≤ δ →
                (∀ c, MarkedCut C c ρ r) ∧ ∃ L : ChordTable C r,
                  ∀ b ∈ bs, L.Interprets b g ∧
                    ∀ p out, (p,out) ∈ b.queries.rows →
                      ∀ z, OnEdge T p.q.f z ∧ OnEdge T p.g z →
                        (out.eval g = true ↔ z ∈ (L.entry p.q).originalOpen) := by
  let primary := A.continuousPrimary (exactArcs T) (alternating A)
  obtain ⟨turns,orders,redraw⟩ := theta A rot poles
  refine ⟨turns,orders,fun bs checked => ?_⟩
  obtain ⟨g,agr,prev,ok⟩ := MeetBlock.preserve checked primary orderCNF
    (fun k hk l hl b hb => (orderCNF_bounded k hk l hl).trans_le
      ((b.ready_iff).mp (MeetBlock.ready_of_mem checked hb)).1) orders
  refine ⟨g,agr,prev,ok,fun ε pos => ?_⟩
  obtain ⟨R,approx,D,path,chart,dp,C,eq,ρ,δ,hδ,small,marks⟩ := redraw ε pos
  refine ⟨R,approx,D,path,chart,dp,C,eq,ρ,δ,hδ,small,fun r hr le => ?_⟩
  obtain ⟨L⟩ := marked_chord_table R.exact (marks r hr le)
  have keep : Agrees 1939 C.bandPrimary g := by rw [eq]; exact agr
  refine ⟨marks r hr le,L,fun b hb => ?_⟩
  have loc := ((b.ready_iff).mp (MeetBlock.ready_of_mem checked hb)).2.1
  have reads := (L.block_iff keep b loc).mp (ok b hb)
  exact ⟨reads,fun _ _ mem _ hz => reads.original mem hz⟩

end Db666.D2Geometry.Concrete

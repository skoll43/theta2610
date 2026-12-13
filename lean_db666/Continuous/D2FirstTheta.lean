import D2MeetTheta
import D2FirstConsumer

/-!
# D2-04 on the concrete sphere

A single assignment covers all three families of definitions at the
recorded variable numbers. The representative and the band width may
be chosen afterwards. For a complete pair loop every output has a
geometric interpretation, and each unordered pair occurs exactly once.
-/
open Set Topology
open scoped unitInterval

namespace Db666.D2Geometry

open D2Plane

open D2Incidence D2Corners ContinuousCrossingOrder D2Orientation Theta2610Encoder KSignedSum

variable {S : S2JordanSchoenfliesModel} [TopologicalSpace S.Point]
variable {T : TopologicalS2Thrackle S theta2610SimpleGraph} {P : ParameterizedEdges T}
variable {D : PlanarDrawing P} {c : Cut theta2610SimpleGraph} {r : ℝ}
variable {C : CrossBlocks D} {fn : Assign}
variable {mirror : Bool}

namespace ChordTable

/-- The first-arm reading for a cut. Pair-only lists have a completeness
check. The leg statement also applies to lists mixing the two callers. -/
structure FirstResult (L : ChordTable C r) (b : FirstBlock) (mirror : Bool)
    (fn : Assign) : Prop extends L.InterpretsFirst b mirror fn where
  nodup : b.fullPairs = true →
    ((b.run mirror).rows.map fun x => (x.1.f,x.1.g)).Nodup
  pairs : b.fullPairs = true → ∀ q d : ChordInput,
    q.c = b.base.cut → d.c = b.base.cut → q.f < d.f →
      ∃ n m z out, (q,n) ∈ b.fields ∧ (d,m) ∈ b.fields ∧
        (FirstCall.pair q n d m,z,out) ∈ (b.run mirror).rows ∧
        (out.eval fn = true ↔ (L.boundary q.c).chart.cw (L.entry q).left.point
          (L.entry d).left.point (L.entry q).right.point)
  legs : ∀ q n (d : FirstLeg) z out, (q,n) ∈ b.fields → d.q.c = b.base.cut →
    (FirstCall.leg q n d,z,out) ∈ (b.run mirror).rows → ∃! Q, L.LegReading fn q d out Q

theorem first_result (L : ChordTable C r) (keep : Agrees 1939 C.bandPrimary fn)
    (mir : mirror = (extractTheta2610PoleBits T).1) (cover : ∀ c, PortCoverage D c r)
    {b : FirstBlock} (valid : b.base.ready = true) (ok : (b.cnf mirror).eval fn = true) :
    L.FirstResult b mirror fn := by
  have reads := (L.first_block_iff keep mir valid).mp ok
  exact ⟨reads,fun full => FirstBlock.no_duplicate_pairs full mirror,
    fun full _ _ hq hd lt => reads.every_pair full hq hd lt,
    fun _ _ _ _ _ hq hd mem => reads.leg (cover _) hq hd mem⟩

end ChordTable

namespace Concrete

open D2ThetaRotation

theorem theta_arc1 {T : TopologicalS2Thrackle model theta2610SimpleGraph}
    (A : PlaneFamily (parameters T)) (rot : theta2610RotOf T = .rot1)
    (poles : (A.system (exactArcs T)).TurnPoles (extractTheta2610PoleBits T).1) :
    let mirror := (extractTheta2610PoleBits T).1
    let primary := A.continuousPrimary (exactArcs T) (alternating A)
    (∀ d : Fin 36, T.origSigmaFin d = nextDart mirror d) ∧
    orderCNF.eval primary = true ∧
    ∀ bs : List FirstBlock, FirstBlock.check mirror bs = true →
      ∃ g : Assign, Agrees 1939 primary g ∧ orderCNF.eval g = true ∧
        (∀ b ∈ bs, (b.cnf mirror).eval g = true) ∧
        ∀ ε : ℝ, 0 < ε → ∃ R : Redraw (parameters T), A.Represents (exactArcs T) R ε ∧
          ∃ D : PlanarDrawing R.edges, D.path = R.F ∧ D.ψ = Homeomorph.refl Sphere ∧
            D.Poles ∧ ∃ C : CrossBlocks D, C.bandPrimary = primary ∧
              ∃ ρ δ : ℝ, 0 < δ ∧ δ < ρ ∧ ∀ r, 0 < r → r ≤ δ →
                (∀ c, MarkedCut C c ρ r) ∧ ∃ L : ChordTable C r,
                  ∀ b ∈ bs, L.FirstResult b mirror g := by
  let primary := A.continuousPrimary (exactArcs T) (alternating A)
  obtain ⟨turns,orders,redraw⟩ := theta A rot poles
  refine ⟨turns,orders,fun bs checked => ?_⟩
  obtain ⟨g,agr,prev,ok⟩ := FirstBlock.preserve checked primary orderCNF
    (fun k hk l hl b hb => (orderCNF_bounded k hk l hl).trans_le
      ((b.base.ready_iff).mp (FirstBlock.ready_of_mem checked hb)).1) orders
  refine ⟨g,agr,prev,ok,fun ε pos => ?_⟩
  obtain ⟨R,approx,D,path,chart,dp,C,eq,ρ,δ,hδ,small,marks⟩ := redraw ε pos
  refine ⟨R,approx,D,path,chart,dp,C,eq,ρ,δ,hδ,small,fun r hr le => ?_⟩
  obtain ⟨L⟩ := marked_chord_table R.exact (marks r hr le)
  have keep : Agrees 1939 C.bandPrimary g := by rw [eq]; exact agr
  exact ⟨marks r hr le,L,fun b hb => L.first_result keep rfl
    (fun c => (marks r hr le c).ports) (FirstBlock.ready_of_mem checked hb) (ok b hb)⟩

end Concrete
end Db666.D2Geometry

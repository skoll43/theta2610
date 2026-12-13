import D2SecondReading
import D2SecondLegPort

/-!
# D2-05. Domain of the callers

The pair loop uses distinct edges. A leg need only have its equation
active to supply the opposite port, even for a query on the same edge.
The two points are compared in the plane of the chosen band chart.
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

namespace SecondCall

def pair (q : ChordInput) (n : ℕ) (d : ChordInput) (m : ℕ) : SecondCall :=
  ⟨q.f,(q.bits n).t2,d.f,(d.bits m).t2⟩

def leg (q : ChordInput) (n : ℕ) (d : SecondLeg) : SecondCall :=
  ⟨q.f,(q.bits n).t2,d.q.f,some d.bank⟩

end SecondCall

namespace ChordTable

variable {L : ChordTable C r} {q d : ChordInput} {n m : ℕ}

/-- The directed second-port query takes the two actual rows of the
chord table, with no independence requirement on the two edges. -/
theorem second_pair_iff (keep : Agrees 1939 C.bandPrimary fn)
    (mir : mirror = (extractTheta2610PoleBits T).1)
    (owner : L.Realizes q n fn) (guest : L.Realizes d m fn)
    (same : d.c = q.c) (ne : d.f ≠ q.f) (z : ℕ) :
    let p := SecondCall.pair q n d m
    (p.cnf q.c z).eval fn = true ↔
      ((p.bit q.c (secondIndex mirror q.c) z).eval fn = true ↔
        (L.boundary q.c).chart.cw (L.entry q).left.point
          (L.entry d).right.point (L.entry q).right.point) := by
  obtain ⟨k,g,res,off⟩ := d
  change k = q.c at same
  subst k
  let d : ChordInput := ⟨q.c,g,res,off⟩
  have left := (L.entry q).second_port _ owner.reading
  have right := (L.entry d).second_port (L.boundary q.c) guest.reading
  have diff : (L.entry d).right.point ≠ (L.entry q).right.point := by
    intro eq
    have h := BandPortAt.point_injective (L.band q.c) L.exactArcs eq
    exact ne (right.edge.symm.trans ((congrArg BandPortAt.f h).trans left.edge))
  exact (SecondCall.pair q n d m).literal_iff ⟨left,right⟩ L.exactArcs keep mir diff owner.ranks.1 z

/-- An active terminal leg reaches the other port of its own second-arm
crossing before reaching the interior chord. -/
theorem second_active_ne (keep : Agrees 1939 C.bandPrimary fn) (q : ChordInput)
    {p : SecondLeg} (same : p.q.c = q.c) {Q : BandPortAt D p.q.c r}
    (port : SecondPort (L.boundary p.q.c) p.q.f (some (p.bank.eval fn)) Q)
    (active : p.guard.eval fn = false) : Q.point ≠ (L.entry q).right.point := by
  obtain ⟨k,f,res,off⟩ := q
  change p.q.c = k at same
  subst k
  let q : ChordInput := ⟨p.q.c,f,res,off⟩
  intro eq
  have h : Q = (L.entry q).right :=
    BandPortAt.point_injective (L.band p.q.c) L.exactArcs eq
  have edges : p.q.f = f :=
    port.edge.symm.trans ((congrArg BandPortAt.f h).trans (L.entry q).faces.edge₂)
  subst f
  exact (L.second_leg_active_iff p keep port).mp active h

theorem second_leg_iff (keep : Agrees 1939 C.bandPrimary fn)
    (mir : mirror = (extractTheta2610PoleBits T).1)
    (owner : L.Realizes q n fn) {d : SecondLeg} (same : d.q.c = q.c)
    {Q : BandPortAt D d.q.c r}
    (port : SecondPort (L.boundary d.q.c) d.q.f (some (d.bank.eval fn)) Q)
    (active : d.guard.eval fn = false) (z : ℕ) :
    let p := SecondCall.leg q n d
    (p.cnf q.c z).eval fn = true ↔
      ((p.bit q.c (secondIndex mirror q.c) z).eval fn = true ↔
        (L.boundary q.c).chart.cw (L.entry q).left.point Q.point (L.entry q).right.point) := by
  have diff := second_active_ne keep q same port active
  obtain ⟨k,f,res,off⟩ := q
  change d.q.c = k at same
  subst k
  let q : ChordInput := ⟨d.q.c,f,res,off⟩
  have left := (L.entry q).second_port _ owner.reading
  exact (SecondCall.leg q n d).literal_iff ⟨left,port⟩ L.exactArcs keep mir diff owner.ranks.1 z

end ChordTable
end Db666.D2Geometry

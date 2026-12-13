import D2SecondCompilation

/-!
# D2-05. Active and inactive leg equations

The port and the auxiliary definitions exist independently of the guard.
The consuming equation can use geometric membership instead of the SAT
output, because it only inspects this bit when its guard is active.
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

variable {L : ChordTable C r} {b : SecondBlock} {q : ChordInput} {d : SecondLeg}
variable {n z : ℕ} {out : Bit} {Q : BandPortAt D d.q.c r}

/-- The meaning of one leg row, including the side condition for using
the short branch when the queried edge is the chord owner. -/
structure SecondLegReading (L : ChordTable C r) (fn : Assign) (q : ChordInput) (d : SecondLeg)
    (out : Bit) (Q : BandPortAt D d.q.c r) : Prop where
  port : SecondPort (L.boundary d.q.c) d.q.f (some (d.bank.eval fn)) Q
  cross : Q.Cross d.q.c.e2 d.head
  enabled : d.guard.eval fn = false ↔ Q ≠ (L.entry d.q).right
  entry : d.guard.eval fn = false → (L.entry d.q).SecondEntry d.head Q
  distinct : d.guard.eval fn = false → Q.point ≠ (L.entry q).right.point
  correct : d.guard.eval fn = false →
    (out.eval fn = true ↔ (L.boundary q.c).chart.cw (L.entry q).left.point
      Q.point (L.entry q).right.point)

theorem SecondLegReading.consumer (reading : L.SecondLegReading fn q d out Q)
    (crossing : Option D2Pair.Crossing) (other : Bit) (value : Bool)
    (geo : value = true ↔ (L.boundary q.c).chart.cw (L.entry q).left.point
      Q.point (L.entry q).right.point) :
    ((D2Pair.Pair.mk out crossing).emit d.guard other).eval fn =
      ((D2Pair.Pair.mk (.const value) crossing).emit d.guard other).eval fn :=
  d.consumer_congr crossing _ _ other
    (fun active => Bool.eq_iff_iff.mpr ((reading.correct active).trans geo.symm))

theorem InterpretsSecond.leg (reads : L.InterpretsSecond b mirror fn)
    (cover : PortCoverage D d.q.c r) (hq : (q,n) ∈ b.fields)
    (hd : d.q.c = b.base.base.cut)
    (mem : (SecondCall.leg q n d,z,out) ∈ (b.run mirror).rows) :
    ∃! Q, L.SecondLegReading fn q d out Q := by
  obtain ⟨Q,⟨port,cross⟩,uniq⟩ := L.second_leg_port d cover reads.primary
  have same := hd.trans (SecondBlock.field_cut hq).symm
  obtain ⟨sat,eq⟩ := reads.owner hq mem
  refine ⟨Q,⟨port,cross,L.second_leg_active_iff d reads.primary port,
    fun active => L.second_leg_entry d reads.primary active port cross,
    fun active => second_active_ne reads.primary q same port active,?_⟩,
    fun _ other => uniq _ ⟨other.port,other.cross⟩⟩
  intro active
  rw [eq]
  exact (second_leg_iff reads.primary reads.rotation (reads.base.base.fields _ _ hq)
    same port active z).mp sat

end ChordTable
end Db666.D2Geometry

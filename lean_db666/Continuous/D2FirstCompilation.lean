import D2FirstPairs

/-!
# D2-04. Simultaneous geometric meanings of all the first-arm outputs

Keep the unconditional gate equations for every row. A geometric
reading can be requested for arbitrary faithful ports, and follows
automatically on the actual calls of the chord-pair loop.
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

variable {L : ChordTable C r} {b : FirstBlock} {p : FirstCall} {z : ℕ} {out : Bit}

structure InterpretsFirst (L : ChordTable C r) (b : FirstBlock) (mirror : Bool)
    (fn : Assign) : Prop where
  primary : Agrees 1939 C.bandPrimary fn
  rotation : mirror = (extractTheta2610PoleBits T).1
  base : L.Interprets b.base fn
  gates : ∀ p z out, (p,z,out) ∈ (b.run mirror).rows →
    (p.cnf b.base.cut z).eval fn = true ∧
      out = p.bit b.base.cut (firstIndex mirror b.base.cut) z
  cached : FirstCache.Good b.base.cut fn (b.run mirror).finalCache

theorem first_block_iff (L : ChordTable C r) (keep : Agrees 1939 C.bandPrimary fn)
    (mir : mirror = (extractTheta2610PoleBits T).1)
    (valid : b.base.ready = true) :
    (b.cnf mirror).eval fn = true ↔ L.InterpretsFirst b mirror fn := by
  have h := FirstCache.good_empty b.base.cut fn
  have loc := ((b.base.ready_iff).mp valid).2.1
  rw [FirstBlock.cnf,append_iff,L.block_iff keep b.base loc]
  have iff := FirstCache.run_iff (firstIndex mirror b.base.cut) (xs := b.calls) h
  exact ⟨fun ⟨base,ok⟩ => ⟨keep,mir,base,iff.mp ok,FirstCache.run_good _ h ok⟩,
    fun reads => ⟨reads.base,iff.mpr reads.gates⟩⟩

namespace InterpretsFirst

variable (reads : L.InterpretsFirst b mirror fn)

include reads

/-- Supports every real first-block port meeting the local domain
condition, regardless of which equation will consume the output. -/
theorem port (mem : (p,z,out) ∈ (b.run mirror).rows)
    {X Q Y : BandPortAt D b.base.cut r} {last : D2Intervals.Port 18}
    (ports : p.Describes (L.boundary b.base.cut) fn X Q)
    (ne : Q.point ≠ X.point)
    (other : (L.boundary b.base.cut).p Y = D2Intervals.position .e2 last) :
    out.eval fn = true ↔ (L.boundary b.base.cut).chart.cw X.point Q.point Y.point := by
  obtain ⟨sat,eq⟩ := reads.gates _ _ _ mem
  rw [eq]
  exact (p.literal_iff ports L.exactArcs reads.primary reads.rotation ne other z).mp sat

theorem owner {q : ChordInput} {n : ℕ} (hq : (q,n) ∈ b.fields)
    (mem : (p,z,out) ∈ (b.run mirror).rows) :
    (p.cnf q.c z).eval fn = true ∧ out = p.bit q.c (firstIndex mirror q.c) z := by
  rw [FirstBlock.field_cut hq]
  exact reads.gates _ _ _ mem

theorem pair {q d : ChordInput} {n m : ℕ} (hq : (q,n) ∈ b.fields)
    (hd : (d,m) ∈ b.fields) (ne : d.f ≠ q.f)
    (mem : (FirstCall.pair q n d m,z,out) ∈ (b.run mirror).rows) :
    out.eval fn = true ↔ (L.boundary q.c).chart.cw (L.entry q).left.point
      (L.entry d).left.point (L.entry q).right.point := by
  have same := (FirstBlock.field_cut hd).trans (FirstBlock.field_cut hq).symm
  obtain ⟨sat,eq⟩ := reads.owner hq mem
  rw [eq]
  exact (pair_iff reads.primary reads.rotation (reads.base.fields _ _ hq)
    (reads.base.fields _ _ hd) same ne z).mp sat

/-- Every recorded call of a complete pair loop has a geometric
interpretation. The two allocations come from the same cut. -/
theorem every_row (full : b.fullPairs = true)
    (mem : (p,z,out) ∈ (b.run mirror).rows) :
    ∃ q n d m, (q,n) ∈ b.fields ∧ (d,m) ∈ b.fields ∧ q.f < d.f ∧
      p = FirstCall.pair q n d m ∧
      (out.eval fn = true ↔ (L.boundary q.c).chart.cw (L.entry q).left.point
        (L.entry d).left.point (L.entry q).right.point) := by
  obtain ⟨q,n,d,m,hq,hd,lt,rfl⟩ :=
    FirstBlock.mem_pairs.mp ((FirstBlock.rows_iff full mirror).mp ⟨z,out,mem⟩)
  exact ⟨q,n,d,m,hq,hd,lt,rfl,reads.pair hq hd lt.ne' mem⟩

theorem every_pair (full : b.fullPairs = true) {q d : ChordInput}
    (hq : q.c = b.base.cut) (hd : d.c = b.base.cut) (lt : q.f < d.f) :
    ∃ n m z out, (q,n) ∈ b.fields ∧ (d,m) ∈ b.fields ∧
      (FirstCall.pair q n d m,z,out) ∈ (b.run mirror).rows ∧
      (out.eval fn = true ↔ (L.boundary q.c).chart.cw (L.entry q).left.point
        (L.entry d).left.point (L.entry q).right.point) := by
  obtain ⟨n,m,z,out,x,y,mem⟩ := FirstBlock.pair_present full mirror hq hd lt
  exact ⟨n,m,z,out,x,y,mem,reads.pair x y lt.ne' mem⟩

end InterpretsFirst
end ChordTable
end Db666.D2Geometry

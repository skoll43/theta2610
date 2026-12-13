import D2SecondPairs
import D2FirstCompilation

/-!
# D2-05. Simultaneous geometric meanings of all the second-arm outputs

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

variable {L : ChordTable C r} {b : SecondBlock} {p : SecondCall} {z : ℕ} {out : Bit}

structure InterpretsSecond (L : ChordTable C r) (b : SecondBlock) (mirror : Bool)
    (fn : Assign) : Prop where
  primary : Agrees 1939 C.bandPrimary fn
  rotation : mirror = (extractTheta2610PoleBits T).1
  base : L.InterpretsFirst b.base mirror fn
  gates : ∀ p z out, (p,z,out) ∈ (b.run mirror).rows →
    (p.cnf b.base.base.cut z).eval fn = true ∧
      out = p.bit b.base.base.cut (secondIndex mirror b.base.base.cut) z
  cached : SecondCache.Good b.base.base.cut fn (b.run mirror).finalCache

theorem second_block_iff (L : ChordTable C r) (keep : Agrees 1939 C.bandPrimary fn)
    (mir : mirror = (extractTheta2610PoleBits T).1)
    (valid : b.base.base.ready = true) :
    (b.cnf mirror).eval fn = true ↔ L.InterpretsSecond b mirror fn := by
  have h := SecondCache.good_empty b.base.base.cut fn
  rw [SecondBlock.cnf,append_iff,L.first_block_iff keep mir valid]
  have iff := SecondCache.run_iff (secondIndex mirror b.base.base.cut) (xs := b.calls) h
  exact ⟨fun ⟨base,ok⟩ => ⟨keep,mir,base,iff.mp ok,SecondCache.run_good _ h ok⟩,
    fun reads => ⟨reads.base,iff.mpr reads.gates⟩⟩

namespace InterpretsSecond

variable (reads : L.InterpretsSecond b mirror fn)

include reads

/-- Supports every real second-block port meeting the local domain
condition, regardless of which equation will consume the output. -/
theorem port (mem : (p,z,out) ∈ (b.run mirror).rows)
    {X Q Y : BandPortAt D b.base.base.cut r} {initial : D2Intervals.Port 18}
    (ports : p.Describes (L.boundary b.base.base.cut) fn X Q)
    (ne : Q.point ≠ X.point)
    (other : (L.boundary b.base.base.cut).p Y = D2Intervals.position .e1 initial) :
    out.eval fn = true ↔ (L.boundary b.base.base.cut).chart.cw Y.point Q.point X.point := by
  obtain ⟨sat,eq⟩ := reads.gates _ _ _ mem
  rw [eq]
  exact (p.literal_iff ports L.exactArcs reads.primary reads.rotation ne other z).mp sat

theorem owner {q : ChordInput} {n : ℕ} (hq : (q,n) ∈ b.fields)
    (mem : (p,z,out) ∈ (b.run mirror).rows) :
    (p.cnf q.c z).eval fn = true ∧ out = p.bit q.c (secondIndex mirror q.c) z := by
  rw [SecondBlock.field_cut hq]
  exact reads.gates _ _ _ mem

theorem pair {q d : ChordInput} {n m : ℕ} (hq : (q,n) ∈ b.fields)
    (hd : (d,m) ∈ b.fields) (ne : d.f ≠ q.f)
    (mem : (SecondCall.pair q n d m,z,out) ∈ (b.run mirror).rows) :
    out.eval fn = true ↔ (L.boundary q.c).chart.cw (L.entry q).left.point
      (L.entry d).right.point (L.entry q).right.point := by
  have same := (SecondBlock.field_cut hd).trans (SecondBlock.field_cut hq).symm
  obtain ⟨sat,eq⟩ := reads.owner hq mem
  rw [eq]
  exact (second_pair_iff reads.primary reads.rotation (reads.base.base.fields _ _ hq)
    (reads.base.base.fields _ _ hd) same ne z).mp sat

/-- Every recorded call of a complete pair loop has a geometric
interpretation. The two allocations come from the same cut. -/
theorem every_row (full : b.fullPairs = true)
    (mem : (p,z,out) ∈ (b.run mirror).rows) :
    ∃ q n d m, (q,n) ∈ b.fields ∧ (d,m) ∈ b.fields ∧ q.f < d.f ∧
      p = SecondCall.pair q n d m ∧
      (out.eval fn = true ↔ (L.boundary q.c).chart.cw (L.entry q).left.point
        (L.entry d).right.point (L.entry q).right.point) := by
  obtain ⟨q,n,d,m,hq,hd,lt,rfl⟩ :=
    SecondBlock.mem_pairs.mp ((SecondBlock.rows_iff full mirror).mp ⟨z,out,mem⟩)
  exact ⟨q,n,d,m,hq,hd,lt,rfl,reads.pair hq hd lt.ne' mem⟩

theorem every_pair (full : b.fullPairs = true) {q d : ChordInput}
    (hq : q.c = b.base.base.cut) (hd : d.c = b.base.base.cut) (lt : q.f < d.f) :
    ∃ n m z out, (q,n) ∈ b.fields ∧ (d,m) ∈ b.fields ∧
      (SecondCall.pair q n d m,z,out) ∈ (b.run mirror).rows ∧
      (out.eval fn = true ↔ (L.boundary q.c).chart.cw (L.entry q).left.point
        (L.entry d).right.point (L.entry q).right.point) := by
  obtain ⟨n,m,z,out,x,y,mem⟩ := SecondBlock.pair_present full mirror hq hd lt
  exact ⟨n,m,z,out,x,y,mem,reads.pair x y lt.ne' mem⟩

/-- The very same chord rows yield the two bits used by the signed
difference. The first and second lookups need not allocate consecutive
IDs. Both use the same assignment and the same open arc. -/
theorem both_ports (full₁ : b.base.fullPairs = true) (full₂ : b.fullPairs = true)
    {q d : ChordInput} (hq : q.c = b.base.base.cut) (hd : d.c = b.base.base.cut)
    (lt : q.f < d.f) :
    ∃ n m z₁ out₁ z₂ out₂, (q,n) ∈ b.fields ∧ (d,m) ∈ b.fields ∧
      (FirstCall.pair q n d m,z₁,out₁) ∈ (b.base.run mirror).rows ∧
      (SecondCall.pair q n d m,z₂,out₂) ∈ (b.run mirror).rows ∧
      (out₁.eval fn = true ↔ (L.boundary q.c).chart.cw (L.entry q).left.point
        (L.entry d).left.point (L.entry q).right.point) ∧
      (out₂.eval fn = true ↔ (L.boundary q.c).chart.cw (L.entry q).left.point
        (L.entry d).right.point (L.entry q).right.point) := by
  obtain ⟨n,m,z₂,out₂,x,y,row₂,geo₂⟩ := reads.every_pair full₂ hq hd lt
  obtain ⟨z₁,out₁,row₁⟩ := (FirstBlock.rows_iff (p := FirstCall.pair q n d m)
    full₁ mirror).mpr (FirstBlock.mem_pairs.mpr ⟨q,n,d,m,x,y,lt,rfl⟩)
  exact ⟨n,m,z₁,out₁,z₂,out₂,x,y,row₁,row₂,reads.base.pair x y lt.ne' row₁,geo₂⟩

end InterpretsSecond
end ChordTable
end Db666.D2Geometry

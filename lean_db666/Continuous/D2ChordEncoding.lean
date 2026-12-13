import D2ChordAllocation
import D2ChordTables

/-!
# D2-02. All rows on the same marked cuts

The cursor may repeat for rows that allocate nothing. Only occurrences
in the list matter for the batch equivalence. In a single cut every
admissible edge occurs exactly once.
-/
open Set Filter Topology
open scoped unitInterval

namespace Db666.D2Geometry

open D2Plane

open D2Incidence D2Corners ContinuousCrossingOrder D2Orientation Theta2610Encoder KSignedSum

variable {S : S2JordanSchoenfliesModel} [TopologicalSpace S.Point]
variable {T : TopologicalS2Thrackle S theta2610SimpleGraph} {P : ParameterizedEdges T}
variable {D : PlanarDrawing P} {c : Cut theta2610SimpleGraph} {r : ℝ}
variable {X Y : BandPortAt D c r} {C : CrossBlocks D} {fn : Assign} {f : Edge}
variable {A : BandChart D c r} {w : ℕ → ℝ} {u : BandPortAt D c r → ℝ}

/-- The ends of the two arms have the same colour. The two-corner
row is needed by the general encoder, but cannot occur on Θ(2,6,10). -/
theorem ChordInput.no_two_corners (q : ChordInput) (b : Bool) : q.mode ≠ .v1v2 b := by
  have contrast {e : Edge} {u v} (h : Ends theta2610SimpleGraph e u v) :
      theta2610BipartiteColor u ≠ theta2610BipartiteColor v := by
    have diff := theta2610_is_bipartite e
    rcases h with eq | eq
    · rw [eq] at diff
      exact diff
    · rw [eq] at diff
      exact Ne.symm diff
  have same : theta2610BipartiteColor q.c.v1 = theta2610BipartiteColor q.c.v2 := by
    have l := contrast q.c.ends1
    have r := contrast q.c.ends2
    cases h : theta2610BipartiteColor q.c.u <;> simp [h] at l r <;> exact l.trans r.symm
  have diff := theta2610_is_bipartite q.f
  unfold ChordInput.mode Cut.mode modeOf
  split
  · rename_i h
    rcases h with ⟨t,h⟩ | ⟨t,h⟩ <;> rw [t,h] at diff
    · exact (diff same).elim
    · exact (diff same.symm).elim
  · split_ifs <;> simp

namespace ChordTable

open ChordInput

variable (L : ChordTable C r)

/-- Reading of an allocated row, including the positions in the padded
boundary and the factor used for travelling along the stored edge. -/
structure Realizes (L : ChordTable C r) (q : ChordInput) (n : ℕ) (fn : Assign) : Prop where
  reading : (L.entry q).Reads (L.boundary q.c) ((q.bits n).eval fn)
  ranks : (L.entry q).Ranked (L.boundary q.c) ((q.bits n).eval fn)
  factor : D2Pair.sign ((q.bits n).eval fn).delta =
    (if (L.entry q).left.z < (L.entry q).right.z then 1 else -1)
  proper : ProperChord (L.entry q).run {p | r ≤ D.band q.c p} 0 1
  unique : ∀ M : MiddleChord D r q, M = L.entry q

/-- In the source representation the absence of a bank literal is
equivalent to membership in the corresponding corner of this tour. -/
theorem Realizes.corners {L : ChordTable C r} {q : ChordInput} {n : ℕ}
    (h : L.Realizes q n fn) :
    ((q.bits n).t1 = none ↔ (L.entry q).run 0 ∈
      (L.boundary q.c).chart.arc (L.boundary q.c).w 7) ∧
    ((q.bits n).t2 = none ↔ (L.entry q).run 1 ∈
      (L.boundary q.c).chart.arc (L.boundary q.c).w 3) := by
  rw [MiddleChord.starts, MiddleChord.ends, ← ChordReading.corner₁ h.reading,
    ← ChordReading.corner₂ h.reading]
  simp [ChordBits.eval]

theorem row_iff (keep : Agrees 1939 C.bandPrimary fn) (q : ChordInput) (n : ℕ) :
    (q.cnf n).eval fn = true ↔ L.Realizes q n fn := by
  rw [(L.entry q).literal_iff (L.boundary q.c) (L.band q.c) L.exactArcs keep n]
  refine ⟨fun read => ?_,fun h => h.reading⟩
  exact ⟨read,(L.entry q).ranked_of_read (L.boundary q.c) (L.band q.c) L.exactArcs read,
    ChordReading.factor read,(L.entry q).proper (L.band q.c),
    fun M => M.unique _ (L.band q.c) L.exactArcs⟩

theorem read_iff (keep : Agrees 1939 C.bandPrimary fn) (qs : List ChordInput) (first : ℕ) :
    (batchCNF qs first).eval fn = true ↔
      ∀ q n, (q,n) ∈ alloc qs first → L.Realizes q n fn := by
  simp only [batch_iff,L.row_iff keep]

theorem extend (keep : Agrees 1939 C.bandPrimary fn) (qs : List ChordInput)
    (first : ℕ) (base : 1939 ≤ first) (old : CNF)
    (below : ∀ k ∈ old, ∀ l ∈ k, l.var < first) (sat : old.eval fn = true) :
    ∃ g : Assign, Agrees first fn g ∧ old.eval g = true ∧ (batchCNF qs first).eval g = true ∧
      ∀ q n, (q,n) ∈ alloc qs first → L.Realizes q n g := by
  obtain ⟨g,agr,prev,ok⟩ := batch_preserves qs first base fn old below sat
  have h : Agrees 1939 C.bandPrimary g :=
    fun i hi => (agr i (hi.trans_le base)).trans (keep i hi)
  exact ⟨g,agr,prev,ok,(L.read_iff h qs first).mp ok⟩

theorem cut (keep : Agrees 1939 C.bandPrimary fn) (c : Cut theta2610SimpleGraph)
    (first : ℕ) (base : 1939 ≤ first) (old : CNF)
    (below : ∀ k ∈ old, ∀ l ∈ k, l.var < first) (sat : old.eval fn = true) :
    ∃ g : Assign, Agrees first fn g ∧ old.eval g = true ∧
      (batchCNF (forCut c) first).eval g = true ∧
      ∀ q : ChordInput, q.c = c →
        ∃! n, (q,n) ∈ alloc (forCut c) first ∧ L.Realizes q n g := by
  obtain ⟨g,agr,prev,ok,rows⟩ := L.extend keep (forCut c) first base old below sat
  refine ⟨g,agr,prev,ok,fun q eq => ?_⟩
  obtain ⟨n,mem⟩ := (mem_alloc (first := first)).mpr (mem_forCut.mpr eq)
  exact ⟨n,⟨mem,rows q n mem⟩,fun _ other => alloc_unique (forCut_nodup c) other.1 mem⟩

end ChordTable

end Db666.D2Geometry

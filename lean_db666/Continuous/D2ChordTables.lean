import D2ChordReading
import D2ChordBatch

/-!
# The D2-02 table on one common boundary per cut

A boundary and a pair of marked points for every admissible edge are
chosen before the assignment or the auxiliary variable numbers. The
source clauses characterize the readings in both directions.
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

structure ChordBoundary (C : CrossBlocks D) (c : Cut theta2610SimpleGraph) (r : ℝ) where
  chart : BandChart D c r
  w : ℕ → ℝ
  u : BandPortAt D c r → ℝ
  p : BandPortAt D c r → Fin 144
  order : chart.SameOrder u p
  seams : ∀ i f, ¬OnEdge T f (chart.trace (w (i : Fin 8).val))
  read : ∀ fn, Agrees 1939 C.bandPrimary fn →
    chart.Tour w u fn ∧ ∀ x, BandPortAt.Position C fn x (p x)

structure MiddleChord (D : PlanarDrawing P) (r : ℝ) (q : ChordInput) where
  left : BandPortAt D q.c r
  right : BandPortAt D q.c r
  faces : FacingPorts q.f left right

namespace MiddleChord

variable {q : ChordInput} (M : MiddleChord D r q)

noncomputable def run (s : I) : S.Point :=
  P.edgePath q.f (chordTime M.left.z M.right.z s)

theorem starts : M.run 0 = P.edgePath M.left.f M.left.z := by
  rw [run, chordTime_zero, M.faces.edge₁]

theorem ends : M.run 1 = P.edgePath M.right.f M.right.z := by
  rw [run, chordTime_one, M.faces.edge₂]

theorem proper (B : D.DirectBand q.c r) :
    ProperChord M.run {p | r ≤ D.band q.c p} 0 1 := M.faces.proper B q.off

theorem unique (N : MiddleChord D r q) (B : D.DirectBand q.c r) (h : ExactArcs T) :
    M = N := by
  obtain ⟨l,r'⟩ := M.faces.unique N.faces B h q.off
  cases M
  cases N
  congr

theorem image :
    range M.run = P.edgePath q.f '' uIcc M.left.z M.right.z := by
  change range (P.edgePath q.f ∘ chordTime M.left.z M.right.z) = _
  rw [range_comp,chordTime_range]

/-- Keep the same ranking and the same chord for all subsequent queries. -/
theorem queries (B : D.DirectBand q.c r) (extra : List I) :
    ∃ (ρ : I → ℕ) (K : D2Chord.Cut), K.mode = q.mode ∧
      (∀ s₁ s₂, D2Chord.chords q.mode s₁ s₂ (decide (M.left.z < M.right.z)) =
        K.gapFields s₁ s₂) ∧
      ∀ t ∈ extra, (∃ g, q.c.Residual g ∧
        S.crossesTransverselyAt (T.edgeArc q.f) (T.edgeArc g) (P.edgePath q.f t)) →
        D2Chord.External K (ρ t) ∧
          (D2Chord.meetsChord q.mode K.j1.pos K.j2.pos (ρ t) = true ↔
            P.edgePath q.f t ∈ range M.run) := by
  obtain ⟨a,b,l,d,two,code,z,w',_⟩ := M.faces.intervals B q.off
  obtain ⟨ρ,K,_,_,_,_,_,_,_,_,_,mode,fields,query⟩ :=
    code.queries two B.adapted.outside extra
  refine ⟨ρ,K,mode,?_,?_⟩
  · intro s₁ s₂
    simpa only [z,w',two.facing_lt,ChordInput.mode] using fields s₁ s₂
  · intro t ht hit
    obtain ⟨external,_,read⟩ := query t ht hit
    rw [M.image,z,w',two.facing_gap]
    exact ⟨external,read⟩

variable (B : ChordBoundary C q.c r)

/-- A chord row comprises the two actual slots and the traversal bit. -/
def Reads (M : MiddleChord D r q) (B : ChordBoundary C q.c r) (row : D2Chord.Fields) : Prop :=
  ChordReading B.chart B.w M.left M.right row

def Ranked (M : MiddleChord D r q) (B : ChordBoundary C q.c r) (row : D2Chord.Fields) : Prop :=
  B.p M.left = D2Intervals.position .e1 ⟨row.t1,firstRank C q.c q.f⟩ ∧
  B.p M.right = D2Intervals.position .e2 ⟨row.t2,secondRank C q.c q.f⟩

theorem values (db : D.DirectBand q.c r) (h : ExactArcs T)
    (keep : Agrees 1939 C.bandPrimary fn) :
    M.Reads B (q.values fn) ∧ M.Ranked B (q.values fn) := by
  obtain ⟨tour,pos⟩ := B.read fn keep
  exact ⟨q.read M.faces db h keep tour,q.positions M.faces db h keep (pos _) (pos _)⟩

theorem literal_iff (db : D.DirectBand q.c r) (h : ExactArcs T)
    (keep : Agrees 1939 C.bandPrimary fn) (n : ℕ) :
    (q.cnf n).eval fn = true ↔ M.Reads B ((q.bits n).eval fn) :=
  q.clauses_iff M.faces db h keep (B.read fn keep).1 _ _

theorem ranked_of_read {row : D2Chord.Fields} (db : D.DirectBand q.c r)
    (h : ExactArcs T) (read : M.Reads B row) : M.Ranked B row := by
  obtain ⟨other,ranks⟩ := M.values B db h (fn := C.bandPrimary) (fun _ _ => rfl)
  rw [ChordReading.unique read other]
  exact ranks

/-- A port in one of the two outer blocks can now be queried by the
finite predicate with the actual chord endpoints as parameters. -/
theorem inArc {row : D2Chord.Fields} (ranks : M.Ranked B row)
    {Z : BandPortAt D q.c r} {s : D2Intervals.Side} {p : D2Intervals.Port 18}
    (atZ : B.p Z = D2Intervals.position s p) :
    B.chart.cw M.left.point Z.point M.right.point ↔
      D2Intervals.inArc ⟨row.t1,firstRank C q.c q.f⟩
        ⟨row.t2,secondRank C q.c q.f⟩ s p = true :=
  B.order.inArc ranks.1 atZ ranks.2

end MiddleChord

structure ChordTable (C : CrossBlocks D) (r : ℝ) where
  exactArcs : ExactArcs T
  band : ∀ c, D.DirectBand c r
  boundary : ∀ c, ChordBoundary C c r
  entry : ∀ q, MiddleChord D r q

theorem marked_chord_table {ρ : ℝ} (h : ExactArcs T)
    (marks : ∀ c, MarkedCut C c ρ r) : Nonempty (ChordTable C r) := by
  have B := fun c => (marks c).localize.direct
  have boundaries (c) : Nonempty (ChordBoundary C c r) := by
    obtain ⟨J,w',v,p,order,seams,read⟩ := (marks c).chart
    exact ⟨⟨J,w',v,p,order,seams,read⟩⟩
  have entries (q : ChordInput) : Nonempty (MiddleChord D r q) := by
    obtain ⟨⟨L,R⟩,faces,_⟩ := (B q.c).middle_ports h q.residual q.off
    exact ⟨⟨L,R,faces⟩⟩
  exact ⟨⟨h,B,fun c => (boundaries c).some,fun q => (entries q).some⟩⟩

end Db666.D2Geometry

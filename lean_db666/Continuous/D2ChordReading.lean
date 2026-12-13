import D2FacingPorts
import D2ChordPath
import D2EndpointRanks
import D2ChordGates
import D2ChordInputs
import Db666Verify.D2Pair

/-!
# D2-02. Interpreting a literal row on the actual boundary

Reading a row tests membership of its two labelled endpoints in the
eight arcs of one fixed tour and the direction of its parameter map.
In particular the test itself does not look at any assignment or key.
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

theorem FacingPorts.proper (H : FacingPorts f X Y) (B : D.DirectBand c r)
    (hu : ¬ Incident theta2610SimpleGraph f c.u) :
    ProperChord (P.edgePath f ∘ chordTime X.z Y.z) {p | r ≤ D.band c p} 0 1 := by
  obtain ⟨_,_,_,_,_,_,_,_,proper⟩ := H.intervals B hu
  exact chordTime_proper (P.edgePath f).continuous (P.injective f) proper

structure ChordReading (A : BandChart D c r) (w : ℕ → ℝ)
    (X Y : BandPortAt D c r) (row : D2Chord.Fields) : Prop where
  first : ∀ j, P.edgePath X.f X.z ∈ A.arc w j ↔ j = slot₁ row.t1
  second : ∀ j, P.edgePath Y.f Y.z ∈ A.arc w j ↔ j = slot₂ row.t2
  forward : row.delta = true ↔ StrictMono (chordTime X.z Y.z)

namespace ChordReading

variable {row other : D2Chord.Fields}

theorem unique (h : ChordReading A w X Y row) (k : ChordReading A w X Y other) :
    row = other := by
  have left : Function.Injective slot₁ := by
    rintro (_ | ⟨_ | _⟩) (_ | ⟨_ | _⟩) <;> decide
  have right : Function.Injective slot₂ := by
    rintro (_ | ⟨_ | _⟩) (_ | ⟨_ | _⟩) <;> decide
  have one := left ((k.first _).mp ((h.first _).mpr rfl))
  have two := right ((k.second _).mp ((h.second _).mpr rfl))
  have three := Bool.eq_iff_iff.mpr (h.forward.trans k.forward.symm)
  cases row
  cases other
  exact D2Chord.Fields.mk.injEq .. |>.mpr ⟨one,two,three⟩

theorem backward (h : ChordReading A w X Y row) (ne : X.z ≠ Y.z) :
    row.delta = false ↔ StrictAnti (chordTime X.z Y.z) := by
  rw [← Bool.not_eq_true, h.forward, chordTime_mono, chordTime_anti, not_lt]
  exact ⟨fun he => he.lt_of_ne ne.symm,LT.lt.le⟩

theorem factor (h : ChordReading A w X Y row) :
    D2Pair.sign row.delta = (if X.z < Y.z then 1 else -1) := by
  simp only [D2Pair.sign, h.forward.trans (chordTime_mono _ _)]

theorem factor_bit (b : Bool) :
    D2Pair.sign b = 2 * (if b then (1 : ℤ) else 0) - 1 := by cases b <;> decide

theorem corner₁ (h : ChordReading A w X Y row) :
    row.t1 = none ↔ P.edgePath X.f X.z ∈ A.arc w 7 := by
  rw [h.first]
  cases row.t1 with
  | none => decide
  | some b => cases b <;> decide

theorem corner₂ (h : ChordReading A w X Y row) :
    row.t2 = none ↔ P.edgePath Y.f Y.z ∈ A.arc w 3 := by
  rw [h.second]
  cases row.t2 with
  | none => decide
  | some b => cases b <;> decide

end ChordReading

namespace ChordInput

/-- The values of the source table before allocating the two possible XORs. -/
def values (q : ChordInput) (fn : Assign) : D2Chord.Fields :=
  D2Chord.chords q.mode (q.s₁.eval fn) (q.s₂.eval fn) (q.ord.eval fn)

variable (q : ChordInput) {L R : BandPortAt D q.c r}

/-- The contacts are labelled by the arms, independently of their time order. -/
theorem values_eq (H : FacingPorts q.f L R) (B : D.DirectBand q.c r)
    (keep : Agrees 1939 C.bandPrimary fn) :
    q.values fn = ⟨endBank L.t (decide (L.t < R.t)) (q.s₁.eval fn),
      endBank R.t (decide (R.t < L.t)) (q.s₂.eval fn),decide (L.t < R.t)⟩ := by
  obtain ⟨_,_,_,_,_,code,_⟩ := H.intervals B q.off
  exact code.read_fields q.off keep _ _

theorem read {J : BandChart D q.c r} {v : BandPortAt D q.c r → ℝ}
    (H : FacingPorts q.f L R) (B : D.DirectBand q.c r) (h : ExactArcs T)
    (keep : Agrees 1939 C.bandPrimary fn) (tour : J.Tour w v fn) :
    ChordReading J w L R (q.values fn) := by
  rw [q.values_eq H B keep]
  constructor
  · intro j
    rw [tour.only,first_slot h q.off H.contact₁ H.edge₁ rfl H.toward₁.direction fn]
    rfl
  · intro j
    rw [tour.only,second_slot h q.off H.contact₂ H.edge₂ rfl H.toward₂.direction fn]
    rfl
  · exact decide_eq_true_iff.trans ((H.order B q.off).1.symm.trans
      (chordTime_mono _ _).symm)

/-- Both implications also hold when the inputs or outputs are negative literals. -/
theorem clauses_iff {J : BandChart D q.c r} {v : BandPortAt D q.c r → ℝ}
    (H : FacingPorts q.f L R) (B : D.DirectBand q.c r) (h : ExactArcs T)
    (keep : Agrees 1939 C.bandPrimary fn) (tour : J.Tour w v fn) (z₁ z₂ : Lit) :
    (chordCNF q.mode q.s₁ q.s₂ q.ord z₁ z₂).eval fn = true ↔
      ChordReading J w L R ((chordBits q.mode q.s₁ q.s₂ q.ord z₁ z₂).eval fn) := by
  have result := q.read H B h keep tour
  rw [chordCNF_iff]
  exact ⟨fun eq => eq.symm ▸ result,fun reading => reading.unique result⟩

/-- The very same endpoint labels determine the ranks used in the
interval tests on the 144 padded positions. -/
theorem positions (H : FacingPorts q.f L R) (B : D.DirectBand q.c r) (h : ExactArcs T)
    (keep : Agrees 1939 C.bandPrimary fn) {i j : Fin 144}
    (pl : BandPortAt.Position C fn L i) (pr : BandPortAt.Position C fn R j) :
    i = D2Intervals.position .e1 ⟨(q.values fn).t1, firstRank C q.c q.f⟩ ∧
    j = D2Intervals.position .e2 ⟨(q.values fn).t2, secondRank C q.c q.f⟩ := by
  rw [q.values_eq H B keep]
  exact ⟨first_position h q.off H.contact₁ H.edge₁ rfl H.toward₁.direction pl,
    second_position h q.off H.contact₂ H.edge₂ rfl H.toward₂.direction pr⟩

end ChordInput
end Db666.D2Geometry

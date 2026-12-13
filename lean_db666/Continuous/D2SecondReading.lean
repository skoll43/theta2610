import D2SecondCache
import D2SecondOrder

/-!
# D2-05. From the actual second-block ports to the SAT query

The endpoint and the query can be terminal ports or either of the two
ports at a crossing. Their points must be distinct. The other endpoint
in the first block is fixed for the whole call.
-/
open Set Filter Topology
open scoped unitInterval

namespace Db666.D2Geometry

open D2Plane

open D2Incidence D2Corners ContinuousCrossingOrder D2Orientation Theta2610Encoder KSignedSum

variable {S : S2JordanSchoenfliesModel} [TopologicalSpace S.Point]
variable {T : TopologicalS2Thrackle S theta2610SimpleGraph} {P : ParameterizedEdges T}
variable {D : PlanarDrawing P} {c : Cut theta2610SimpleGraph} {r : ℝ}
variable {C : CrossBlocks D} {fn : Assign}

namespace SecondCall

variable (p : SecondCall) {B : ChordBoundary C c r} {X Q Y : BandPortAt D c r}
variable {mirror : Bool}

def Describes (B : ChordBoundary C c r) (fn : Assign) (p : SecondCall)
    (X Q : BandPortAt D c r) : Prop :=
  SecondPort B p.f (p.a.map (Lit.eval fn)) X ∧ SecondPort B p.g (p.b.map (Lit.eval fn)) Q

theorem bit_rank (ports : p.Describes B fn X Q) (ex : ExactArcs T)
    (mir : mirror = (extractTheta2610PoleBits T).1) (z : ℕ) :
    p.bit c (secondIndex mirror c) z = p.bit c (secondRank C c) z := by
  unfold bit
  cases ha : p.a <;> cases hb : p.b
  · have eq := ports.1.corner_order ports.2 ex mir (by rw [ha]; rfl) (by rw [hb]; rfl)
    simp only [D2Intervals.query,eq]
  all_goals rfl

/-- Strict position comparison along 2, 3, 4, including across the corner. -/
theorem forward_iff {initial : D2Intervals.Port 18}
    (ports : p.Describes B fn X Q) (ex : ExactArcs T)
    (other : B.p Y = D2Intervals.position .e1 initial) :
    B.chart.cw Y.point Q.point X.point ↔ B.p Q < B.p X := by
  have a := ports.1.position ex
  have b := ports.2.position ex
  rw [B.order.inArc other b a,D2Intervals.inArc_eq_ordered,a,b]
  exact decide_eq_true_iff

theorem literal_iff {initial : D2Intervals.Port 18}
    (ports : p.Describes B fn X Q) (ex : ExactArcs T)
    (keep : Agrees 1939 C.bandPrimary fn) (mir : mirror = (extractTheta2610PoleBits T).1)
    (ne : Q.point ≠ X.point) (other : B.p Y = D2Intervals.position .e1 initial) (z : ℕ) :
    (p.cnf c z).eval fn = true ↔
      ((p.bit c (secondIndex mirror c) z).eval fn = true ↔ B.chart.cw Y.point Q.point X.point) := by
  have ord (ha : p.a.isSome) (hb : p.b.isSome) (diff : decide (p.g = p.f) = false) :
      (p.ord c).eval fn = D2Intervals.ordered .e2
        (secondRank C c p.f).val (secondRank C c p.g).val :=
    ports.1.order ports.2 ex keep (by simpa using ha) (by simpa using hb) diff
  have h := D2Intervals.query_iff_inArc fn .e2 (decide (p.g = p.f))
    (secondRank C c p.f) (secondRank C c p.g) p.a p.b (p.ord c) ⟨z,true⟩
    initial ⟨p.a.map (Lit.eval fn),secondRank C c p.f⟩ rfl (ports.1.valid ports.2 ex ne) ord
  dsimp only at h
  rw [p.query_eq c (secondRank C c) z] at h
  rw [p.bit_rank ports ex mir,B.order.inArc other (ports.2.position ex) (ports.1.position ex)]
  exact h.trans Bool.eq_iff_iff

theorem cached_iff {initial : D2Intervals.Port 18}
    (ports : p.Describes B fn X Q) (ex : ExactArcs T)
    (keep : Agrees 1939 C.bandPrimary fn) (mir : mirror = (extractTheta2610PoleBits T).1)
    (ne : Q.point ≠ X.point) (other : B.p Y = D2Intervals.position .e1 initial)
    {h : SecondCache} (good : SecondCache.Good c fn h) (n : ℕ) :
    let s := SecondCache.step h c (secondIndex mirror c) p n
    s.cnf.eval fn = true ↔ (s.out.eval fn = true ↔ B.chart.cw Y.point Q.point X.point) := by
  dsimp only
  rw [SecondCache.step_iff _ good,SecondCache.output]
  exact p.literal_iff ports ex keep mir ne other _

end SecondCall
end Db666.D2Geometry

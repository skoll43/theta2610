import D2PairSolve
import D2PairFamily

/-!
# D2-06. Instantiation for the nested loop

The invariant for a loop is obtained from the geometric table and the
allocated field clauses. No input hypothesis about the signed changes
of side or the validity of an auxiliary schedule remains.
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

open D2Pair

variable {q d : ChordInput} {n m : ℕ} {L : ChordTable C r}
variable {s u : PairState} {g : Assign} {x : PairQueries}

namespace ChordTable
open ChordInput

variable (L : ChordTable C r) {first : ℕ}

include L

theorem step_extends (mir : mirror = (extractTheta2610PoleBits T).1)
    (base : 1939 ≤ first) (c : Cut theta2610SimpleGraph) :
    PairCut.StepExtends mirror c first (PairState.Ready C c) := by
  intro s fn ok cursor fields j
  obtain ⟨ln,hn⟩ := alloc_bound j.hq
  obtain ⟨lm,hm⟩ := alloc_bound j.hd
  have rows := (batch_iff _ _ _).mp fields
  have input : PairState.Input L j.q j.n j.d j.m s fn :=
    ⟨j.left.symm ▸ ok,j.same,j.lt.ne,base.trans ln,base.trans lm,hn.trans cursor,
      hm.trans cursor,rows _ _ j.hq,rows _ _ j.hd⟩
  obtain ⟨g,keep,le,sol⟩ := input.solve mir
  have ready := sol.ready
  rw [j.left] at ready
  exact ⟨g,keep,sol.sat,le,ready,sol.below⟩

theorem cut_extends (mir : mirror = (extractTheta2610PoleBits T).1)
    (c : Cut theta2610SimpleGraph) : PairFamily.CutExtends mirror C.bandPrimary c := by
  intro first base fn keep
  have le : first ≤ first + usage (forCut c) := Nat.le_add_right _ _
  obtain ⟨g,agree,sat,grow,_,lo⟩ := PairCut.run_extend base fn
    (fun _ fixed => PairState.initial_ready c (base.trans le) (pair_agree keep base fixed))
    (L.step_extends mir base c)
  exact ⟨g,agree,sat,le.trans grow,lo⟩

theorem pairs_extend (mir : mirror = (extractTheta2610PoleBits T).1)
    (cuts : List PairFamily.ThetaCut) (first : ℕ) (base : 1939 ≤ first)
    (fn : Assign) (keep : Agrees 1939 C.bandPrimary fn) (old : CNF)
    (below : ∀ k ∈ old, ∀ l ∈ k, l.var < first) (sat : old.eval fn = true) :
    let out := PairFamily.run mirror cuts first
    ∃ g : Assign, Agrees first fn g ∧ (old ++ out.cnf).eval g = true ∧
      first ≤ out.next ∧ ∀ k ∈ old ++ out.cnf, ∀ l ∈ k, l.var < out.next :=
  PairFamily.run_preserves cuts (fun c _ => L.cut_extends mir c) first base fn keep old below sat

end ChordTable

end Db666.D2Geometry

import D2PairQueries

/-!
# D2-06. Soundness and conservative extension for a fixed pair

The opposite signs on the two sides of the crossing were obtained from
the local directions of the actual paths. This step turns that reading
into the signed equation under the final assignment of this iteration.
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

structure PairOutput.Solved (C : CrossBlocks D) (c : Cut theta2610SimpleGraph)
    (o : PairOutput) (fn : Assign) : Prop where
  ready : PairState.Ready C c o.state fn
  below : o.Below
  sat : o.cnf.eval fn = true
  gates : Defined fn o.pair.gates
  trace : SideTrace (o.pair.port.eval fn) (o.pair.events fn) (o.other.eval fn)

theorem PairOutput.Solved.equation {o : PairOutput} (h : Solved C c o fn) :
    (o.pair.events fn).sum = ((o.pair.port.eval fn).toNat : ℤ) - (o.other.eval fn).toNat :=
  h.trace.telescope

namespace PairQueries.Sound

variable (h : Sound L q n d m x fn)
include h

theorem dependent (dep : theta2610SimpleGraph.mustCross q.f d.f = false) :
    (x.finish none).Solved C q.c fn := by
  have trace := h.bits.dependent h.input.same h.input.ne dep
  obtain ⟨_,defs,gs,eq⟩ := extend_pair_dependent x.state.next trace
  exact ⟨h.input.ready,h.below.dependent,
    (append_iff ..).mpr ⟨(append_iff ..).mpr ⟨h.sat,gs⟩,eq⟩,defs,trace⟩

theorem gated (ind : theta2610SimpleGraph.mustCross q.f d.f = true)
    {m₁ m₂ : Option Lit}
    (lo₁ : ∀ l ∈ m₁, l.var < x.state.next) (lo₂ : ∀ l ∈ m₂, l.var < x.state.next)
    (one : hit fn m₁ = (MeetInput.ofChord q d h.input.same ind).value fn)
    (two : hit fn m₂ = (MeetInput.ofChord d q h.input.same.symm
      ((theta2610SimpleGraph.mustCross_symm d.f q.f).trans ind)).value fn) :
    let c := pairCrossing (q.bits n).delta (d.bits m).delta (signLiteral q.f d.f)
      m₁ m₂ x.state.next
    let o := x.finish (some c)
    ∃ g, Agrees x.state.next fn g ∧ o.Solved C q.c g := by
  intro c o
  have ready := h.input.ready
  have ds := (sign_bound ((theta2610SimpleGraph.mustCross_symm d.f q.f).trans ind)).trans_le
    ready.base
  obtain ⟨df,dg⟩ := h.input.delta
  have trace := h.bits.independent h.input.same ind ready.primary h.input.owner
    h.input.guest one two x.state.next
  obtain ⟨keep,defs,gs,eq⟩ := extend_pair df dg ds lo₁ lo₂ h.below.2.1 h.below.2.2 trace
  let g := EncoderCircuit.extend o.pair.gates fn
  change Agrees x.state.next fn g at keep
  refine ⟨g,keep,ready.grow keep o.pair.gates.length,h.below.independent df dg ds lo₁ lo₂,
    (append_iff ..).mpr ⟨(append_iff ..).mpr
      ⟨(pair_prefix keep _ h.below.1).trans h.sat,gs⟩,eq⟩,defs,?_⟩
  change SideTrace (x.left.eval g) (c.events g) (x.right.eval g)
  rw [Bit.congr keep h.below.2.1,Bit.congr keep h.below.2.2]
  have events : c.events g = c.events fn := pairCrossing_events keep df dg ds lo₁ lo₂
  rw [events]
  exact trace

theorem independent (ind : theta2610SimpleGraph.mustCross q.f d.f = true) :
    let o := x.independent q n d m h.input.same ind
    ∃ g, Agrees x.state.next fn g ∧ x.state.next ≤ o.state.next ∧ o.Solved C q.c g := by
  let p := MeetInput.ofChord q d h.input.same ind
  let w := MeetInput.ofChord d q h.input.same.symm
    ((theta2610SimpleGraph.mustCross_symm d.f q.f).trans ind)
  obtain ⟨f,hf,le,sm,lo₁,lo₂,one,two⟩ := h.memberships p w rfl h.input.same.symm
  obtain ⟨g,hg,sol⟩ := sm.gated ind (meetOperand_below lo₁) (meetOperand_below lo₂) one two
  exact ⟨g,pair_agree hf le hg,le.trans (Nat.le_add_right _ _),sol⟩

end PairQueries.Sound

namespace PairState.Input

/-- One source iteration, including all cache misses, the AND and the
sign fold when needed, and the direct signed equation. -/
theorem solve (h : Input L q n d m s fn)
    (mir : mirror = (extractTheta2610PoleBits T).1) :
    let o := s.step mirror q n d m h.same
    ∃ g, Agrees s.next fn g ∧ s.next ≤ o.state.next ∧ o.Solved C q.c g := by
  obtain ⟨f,hf,le,sm⟩ := h.arcs mir
  unfold PairState.step
  dsimp only
  split
  · rename_i ind
    obtain ⟨g,hg,le',sol⟩ := sm.independent ind
    exact ⟨g,pair_agree hf le hg,le.trans le',sol⟩
  · rename_i dep
    exact ⟨f,hf,le,sm.dependent (Bool.eq_false_iff.mpr dep)⟩

theorem preserve (h : Input L q n d m s fn)
    (mir : mirror = (extractTheta2610PoleBits T).1) (old : CNF)
    (low : ∀ k ∈ old, ∀ l ∈ k, l.var < s.next) :
    let o := s.step mirror q n d m h.same
    ∃ g, Agrees s.next fn g ∧ old.eval g = old.eval fn ∧
      (old.eval fn = true → (old ++ o.cnf).eval g = true) ∧ o.Solved C q.c g := by
  obtain ⟨g,keep,_,sol⟩ := h.solve mir
  have eq := pair_prefix keep old low
  exact ⟨g,keep,eq,fun sat => (append_iff ..).mpr ⟨eq.trans sat,sol.sat⟩,sol⟩

end PairState.Input
end Db666.D2Geometry

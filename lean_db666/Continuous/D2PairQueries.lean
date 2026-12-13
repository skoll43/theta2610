import D2PairInput

/-!
# D2-06. Resolving the two arc queries and both directed memberships

The same proof covers a new gate, a cache hit or a direct answer.
A query about the reverse chord reads the updated membership cache.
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

theorem PairState.Input.arcs (h : Input L q n d m s fn)
    (mir : mirror = (extractTheta2610PoleBits T).1) :
    let x := s.arcs mirror q n d m
    ∃ g : Assign, Agrees s.next fn g ∧ s.next ≤ x.state.next ∧
      PairQueries.Sound L q n d m x g := by
  let p := FirstCall.pair q n d m
  let t := SecondCall.pair q n d m
  let i := firstIndex mirror q.c
  let j := secondIndex mirror q.c
  let a := FirstCache.step s.first q.c i p s.next
  let b := SecondCache.step s.second q.c j t a.next
  have la : s.next ≤ a.next := FirstCache.step_le ..
  have lb : a.next ≤ b.next := SecondCache.step_le ..
  obtain ⟨f,hf,ca,sa,ba,oa,ea⟩ := h.ready.first.pair rfl h.same.symm h.ne
    h.loq h.lod h.bq h.bd i
  obtain ⟨g,hg,cb,sb,bb,ob,eb⟩ := (h.ready.second.lift hf la).pair rfl h.same.symm h.ne
    h.loq h.lod (h.bq.trans la) (h.bd.trans la) j
  have keep := pair_agree hf la hg
  have le := la.trans lb
  let x := s.arcs mirror q n d m
  have ready : Ready C q.c x.state g :=
    ⟨h.ready.base.trans le, pair_agree h.ready.primary h.ready.base keep,
      ca.lift hg lb, cb, h.ready.meets.lift h.ready.base keep le⟩
  have row := h.advance le keep ready
  have low : x.Below := by
    refine ⟨fun k hk l hl => ?_,pair_bit_mono oa lb,ob⟩
    exact (List.mem_append.mp hk).elim (fun z => (ba k z l hl).trans_le lb)
      (fun z => bb k z l hl)
  refine ⟨g,keep,le,row,low,(append_iff ..).mpr ⟨(pair_prefix hg _ ba).trans sa,sb⟩,?_,?_⟩
  · change a.out.eval g = true ↔ _
    rw [Bit.congr hg oa,FirstCache.output]
    have k := pair_agree h.ready.primary h.ready.base hf
    have prev : Input L q n d m ⟨a.next,a.cache,s.second,s.meets⟩ f :=
      h.advance la hf ⟨h.ready.base.trans la,k,ca,h.ready.second.lift hf la,
        h.ready.meets.lift h.ready.base hf la⟩
    exact (ChordTable.pair_iff k mir prev.owner prev.guest h.same.symm h.ne.symm a.effective).mp ea
  · change b.out.eval g = true ↔ _
    rw [SecondCache.output]
    exact (ChordTable.second_pair_iff ready.primary mir row.owner row.guest h.same.symm
      h.ne.symm b.effective).mp eb

namespace PairQueries.Sound

theorem memberships (h : Sound L q n d m x fn) (p w : MeetInput)
    (hp : p.q.c = q.c) (hw : w.q.c = q.c) :
    let a := MeetCache.step x.state.meets p x.state.next
    let b := MeetCache.step a.cache w a.next
    let y := x.addMeets a b
    ∃ g : Assign, Agrees x.state.next fn g ∧ x.state.next ≤ y.state.next ∧
      Sound L q n d m y g ∧ a.out.below b.next ∧ b.out.below b.next ∧
      D2Pair.hit g (meetOperand a.out) = p.value g ∧
      D2Pair.hit g (meetOperand b.out) = w.value g := by
  let a := MeetCache.step x.state.meets p x.state.next
  let b := MeetCache.step a.cache w a.next
  let y := x.addMeets a b
  have la : x.state.next ≤ a.next := MeetCache.step_le ..
  have lb : a.next ≤ b.next := MeetCache.step_le ..
  have init := h.input.ready
  obtain ⟨f,hf,ca,sa,ba,oa,na,ea⟩ := init.meets.issue init.base p hp
  obtain ⟨g,hg,cb,sb,bb,ob,nb,eb⟩ := ca.issue (init.base.trans la) w hw
  have keep := pair_agree hf la hg
  have le := la.trans lb
  have ready : PairState.Ready C q.c y.state g :=
    ⟨init.base.trans le,pair_agree init.primary init.base keep,
      init.first.lift keep le,init.second.lift keep le,cb⟩
  have low : y.Below := by
    refine ⟨?_,pair_bit_mono h.below.2.1 le,pair_bit_mono h.below.2.2 le⟩
    intro k hk l hl
    rcases List.mem_append.mp hk with prev | last
    · rcases List.mem_append.mp prev with old | first
      · exact (h.below.1 k old l hl).trans_le le
      · exact (ba k first l hl).trans_le lb
    · exact bb k last l hl
  have sat : y.cnf.eval g = true := (append_iff ..).mpr ⟨(append_iff ..).mpr
    ⟨(pair_prefix keep _ h.below.1).trans h.sat,(pair_prefix hg _ ba).trans sa⟩,sb⟩
  have bits : L.PairBits q d (x.left.eval g) (x.right.eval g) := by
    rw [Bit.congr keep h.below.2.1,Bit.congr keep h.below.2.2]
    exact h.bits
  exact ⟨g,keep,le,⟨h.input.advance le keep ready,low,sat,bits⟩,pair_bit_mono oa lb,ob,
    (meetOperand_eval na g).trans ((Bit.congr hg oa).trans
      (ea.trans (MeetCache.value_congr p (init.base.trans la) hg).symm)),
    (meetOperand_eval nb g).trans eb⟩

end PairQueries.Sound
end Db666.D2Geometry

import D2MeetBlocks
import D2MeetTransport

/-!
# D2-03. Simultaneous readings across cuts

The same assignment satisfies the defining clauses of all the blocks.
For each cut the chord rows and the directed queries use the same ports.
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

namespace MeetBlock

open ChordInput

variable {b : MeetBlock} {bs : List MeetBlock}

theorem ready_of_mem (checked : check bs = true) (mem : b ∈ bs) : b.ready = true := by
  induction bs with
  | nil => contradiction
  | cons d ds ih =>
    obtain ⟨⟨ok,_⟩,tail⟩ := (check_cons d ds).mp checked
    rcases List.mem_cons.mp mem with eq | h
    · exact eq.symm ▸ ok
    · exact ih tail h

theorem extend (valid : b.ready = true) (fn : Assign) :
    ∃ g : Assign, Agrees b.first fn g ∧ b.cnf.eval g = true := by
  obtain ⟨base,_,sch⟩ := (ready_iff b).mp valid
  have le : b.first ≤ b.afterFields := Nat.le_add_right _ _
  obtain ⟨a,agree,ok⟩ := batch_extend b.inputs b.first base fn
  obtain ⟨g,keep,_,prev,rest⟩ := MeetCache.run_preserves (base.trans le) sch a
    (batchCNF b.inputs b.first) (batch_below b.inputs b.first base) ok
  exact ⟨g,fun i hi => (keep i (hi.trans_le le)).trans (agree i hi),
    (append_iff ..).mpr ⟨prev,rest⟩⟩

/-- No block in the tail overwrites any variable of a previous CNF. -/
theorem compile (checked : check bs = true) (fn : Assign) :
    ∃ g : Assign, (∀ i, (∀ b ∈ bs, i < b.first) → g i = fn i) ∧
      ∀ b ∈ bs, b.cnf.eval g = true := by
  induction bs generalizing fn with
  | nil => exact ⟨fn,fun _ _ => rfl,by simp⟩
  | cons b bs ih =>
    obtain ⟨⟨ok,prec⟩,tail⟩ := (check_cons b bs).mp checked
    obtain ⟨a,agr,head⟩ := extend ok fn
    obtain ⟨g,keep,rest⟩ := ih tail a
    refine ⟨g,fun i hi => ?_,fun d mem => ?_⟩
    · exact (keep i (fun e he => hi e (List.mem_cons_of_mem _ he))).trans
        (agr i (hi b List.mem_cons_self))
    · rcases List.mem_cons.mp mem with eq | h
      · subst d
        refine (EncoderCircuit.cnf_eval_congr g a b.cnf ?_).trans head
        exact fun k hk l hl => keep _ (fun e he => (before_iff b e).mp (prec e he) k hk l hl)
      · exact rest d h

theorem preserve (checked : check bs = true) (fn : Assign) (old : CNF)
    (below : ∀ k ∈ old, ∀ l ∈ k, ∀ b ∈ bs, l.var < b.first)
    (sat : old.eval fn = true) :
    ∃ g : Assign, Agrees 1939 fn g ∧ old.eval g = true ∧ ∀ b ∈ bs, b.cnf.eval g = true := by
  obtain ⟨g,keep,all⟩ := compile checked fn
  refine ⟨g,fun i hi => keep i (fun d hd => ?_),?_,all⟩
  · exact hi.trans_le ((ready_iff d).mp (ready_of_mem checked hd)).1
  · exact (EncoderCircuit.cnf_eval_congr g fn old
      (fun k hk l hl => keep _ (below k hk l hl))).trans sat

end MeetBlock

namespace ChordTable

variable (L : ChordTable C r)

/-- The slot, orientation and membership readings refer to the same
geometric chord, even if g is a hub leg. -/
structure Interprets (L : ChordTable C r) (b : MeetBlock) (fn : Assign) : Prop where
  fields : ∀ q n, (q,n) ∈ ChordInput.alloc b.inputs b.first → L.Realizes q n fn
  meets : ∀ p out, (p,out) ∈ b.queries.rows →
    (out.eval fn = true ↔ p.point P ∈ (L.entry p.q).openArc)
  cached : ∀ p : MeetInput, p.q.c = b.cut → ∀ out, b.queries.finalCache p.key = some out →
    (out.eval fn = true ↔ p.point P ∈ (L.entry p.q).openArc)

theorem block_iff (keep : Agrees 1939 C.bandPrimary fn) (b : MeetBlock)
    (loc : MeetCache.Local b.cut b.calls) :
    b.cnf.eval fn = true ↔ L.Interprets b fn := by
  have h := MeetCache.good_empty b.cut fn
  rw [MeetBlock.cnf,append_iff,L.read_iff keep]
  constructor
  · rintro ⟨fields,ok⟩
    refine ⟨fields,fun p out mem => ?_,fun p hc out found => ?_⟩
    · rw [(MeetCache.run_iff h loc).mp ok p out mem]
      exact p.value_iff _ (L.band _) keep
    · rw [MeetCache.run_good h loc ok p hc out found]
      exact p.value_iff _ (L.band _) keep
  · intro reads
    refine ⟨reads.fields,(MeetCache.run_iff h loc).mpr ?_⟩
    intro p out mem
    exact Bool.eq_iff_iff.mpr ((reads.meets p out mem).trans
      (p.value_iff (L.entry p.q) (L.band _) keep).symm)

theorem Interprets.original {R : Redraw P} {D' : PlanarDrawing R.edges}
    {C' : CrossBlocks D'} {L' : ChordTable C' r} {b : MeetBlock}
    (h : L'.Interprets b fn) {p : MeetInput} {out : Bit} (mem : (p,out) ∈ b.queries.rows)
    {z : S.Point} (hz : OnEdge T p.q.f z ∧ OnEdge T p.g z) :
    out.eval fn = true ↔ z ∈ (L'.entry p.q).originalOpen := by
  rw [(p.unique P z).mp hz, h.meets p out mem, p.open_redraw]

end ChordTable
end Db666.D2Geometry

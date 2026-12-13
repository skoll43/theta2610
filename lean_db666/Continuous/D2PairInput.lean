import D2PairTrace
import D2PairBanks
import D2PairMeets
import D2PairBounds

/-!
# D2-06. Incremental contract of a pair

An arbitrary partial assignment is represented by a total function.
Only coordinates strictly below the cursor are reserved. Both allocated
chord records and the three local caches must refer to that prefix.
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

theorem pair_agree {a b : ℕ} {f h : Assign} (old : Agrees a f g)
    (le : a ≤ b) (new : Agrees b g h) : Agrees a f h :=
  fun i hi => (new i (hi.trans_le le)).trans (old i hi)

theorem pair_bit_mono {a b : ℕ} {v : Bit} (lo : v.below a) (le : a ≤ b) : v.below b := by
  cases v with
  | const => trivial
  | lit l => exact lt_of_lt_of_le (show l.var < a from lo) le

namespace PairState

structure Ready (C : CrossBlocks D) (c : Cut theta2610SimpleGraph) (s : PairState)
    (fn : Assign) : Prop where
  base : 1939 ≤ s.next
  primary : Agrees 1939 C.bandPrimary fn
  first : FirstCache.Ready c fn s.next s.first
  second : SecondCache.Ready c fn s.next s.second
  meets : MeetCache.Ready c fn s.next s.meets

theorem initial_ready (c : Cut theta2610SimpleGraph) (base : 1939 ≤ n)
    (keep : Agrees 1939 C.bandPrimary fn) : Ready C c (initial n) fn :=
  ⟨base,keep,FirstCache.ready_empty ..,SecondCache.ready_empty ..,MeetCache.ready_empty ..⟩

theorem Ready.grow (h : Ready C c s fn) (keep : Agrees s.next fn g) (k : ℕ) :
    Ready C c {s with next := s.next + k} g := by
  have le := Nat.le_add_right s.next k
  exact ⟨h.base.trans le,pair_agree h.primary h.base keep,h.first.lift keep le,
    h.second.lift keep le,h.meets.lift h.base keep le⟩

structure Input (L : ChordTable C r) (q : ChordInput) (n : ℕ) (d : ChordInput) (m : ℕ)
    (s : PairState) (fn : Assign) : Prop where
  ready : Ready C q.c s fn
  same : q.c = d.c
  ne : q.f ≠ d.f
  loq : 1939 ≤ n
  lod : 1939 ≤ m
  bq : q.next n ≤ s.next
  bd : d.next m ≤ s.next
  fq : (q.cnf n).eval fn = true
  fd : (d.cnf m).eval fn = true

namespace Input

variable (h : Input L q n d m s fn)
include h

theorem owner : L.Realizes q n fn := (L.row_iff h.ready.primary q n).mp h.fq
theorem guest : L.Realizes d m fn := (L.row_iff h.ready.primary d m).mp h.fd

theorem advance (le : s.next ≤ u.next) (keep : Agrees s.next fn g)
    (ready : Ready C q.c u g) : Input L q n d m u g := by
  refine ⟨ready,h.same,h.ne,h.loq,h.lod,h.bq.trans le,h.bd.trans le,?_,?_⟩
  · exact (pair_prefix keep _ (fun k hk l hl =>
      (q.cnf_below n h.loq k hk l hl).trans_le h.bq)).trans h.fq
  · exact (pair_prefix keep _ (fun k hk l hl =>
      (d.cnf_below m h.lod k hk l hl).trans_le h.bd)).trans h.fd

theorem delta : (q.bits n).delta.below s.next ∧ (d.bits m).delta.below s.next :=
  ⟨pair_bit_mono (q.bits_below n h.loq).2.2 h.bq, pair_bit_mono (d.bits_below m h.lod).2.2 h.bd⟩

end Input
end PairState

structure PairQueries.Sound (L : ChordTable C r) (q : ChordInput) (n : ℕ) (d : ChordInput)
    (m : ℕ) (x : PairQueries) (fn : Assign) : Prop where
  input : PairState.Input L q n d m x.state fn
  below : x.Below
  sat : x.cnf.eval fn = true
  bits : L.PairBits q d (x.left.eval fn) (x.right.eval fn)

end Db666.D2Geometry

import K13Base

/-!
# The potential chords of a three-spoke cut

Each non-spoke edge contributes in the order of the original encoder.
A tip at the tail selects the earlier of the two crossings, and a tip at
the head selects the later. On edges crossing all three spokes a potential
chord is present exactly when the remaining spoke is outside its interval.
-/

namespace Db666.K13

open Theta2610Encoder

def isSpoke (p : Bool) (f : Edge) : Bool :=
  (List.finRange 3).any fun k => f == spoke p k

/-- For distinct arm numbers the three indices sum to zero modulo three. -/
def third (a b : Arm) : Arm := -(a + b)

theorem third_spec (a b : Arm) (ne : a ≠ b) :
    a ≠ third a b ∧ b ≠ third a b ∧
      ∀ k : Arm, k ≠ a → k ≠ b → k = third a b := by
  revert a b
  decide

def bankChord (p : Bool) (f : Edge) (a b : Arm) (active : B) : Chord :=
  let o := ord f (spoke p a) (spoke p b)
  { x := ⟨a, f, some (.xor o (along p f a))⟩
    y := ⟨b, f, some (.neg (.xor o (along p f b)))⟩
    active := active
    delta := .wire o
    spec := .between (spoke p a) (spoke p b) }

def tipChord (p : Bool) (f : Edge) (a b : Arm) (tail : Bool) (active : B) : Chord :=
  let corner : Port := ⟨a, f, none⟩
  let s := along p f b
  let bank : Port := ⟨b, f, some (if tail then s else .neg s)⟩
  { x := if a < b then corner else bank
    y := if a < b then bank else corner
    active := active
    delta := .const (if tail then decide (a < b) else decide (b < a))
    spec := if tail then .before (spoke p b) else .after (spoke p b) }

def oneTipChords (p : Bool) (f : Edge) (a : Arm) (tail : Bool) : List Chord :=
  let b := (others a).1
  let c := (others a).2
  let o := ord f (spoke p b) (spoke p c)
  [bankChord p f b c (.const true),
    tipChord p f a b tail (.wire (if tail then o else o.neg)),
    tipChord p f a c tail (.wire (if tail then o.neg else o))]

def outsideGuard (p : Bool) (f : Edge) (a b c : Arm) : B :=
  .wire (.neg (.xor (ord f (spoke p a) (spoke p c)) (ord f (spoke p b) (spoke p c))))

def chordsFor (p : Bool) (f : Edge) : List Chord :=
  if isSpoke p f then []
  else
    match tipOf p (theta2610SimpleGraph.endpoints f).1,
          tipOf p (theta2610SimpleGraph.endpoints f).2 with
    | some a, some b =>
      [tipChord p f a (third a b) true (.const true),
       tipChord p f b (third a b) false (.const true)]
    | some a, none => oneTipChords p f a true
    | none, some b => oneTipChords p f b false
    | none, none =>
      [bankChord p f 0 1 (outsideGuard p f 0 1 2),
       bankChord p f 0 2 (outsideGuard p f 0 2 1),
       bankChord p f 1 2 (outsideGuard p f 1 2 0)]

def chords (p : Bool) : List Chord :=
  (List.finRange 18).flatMap (chordsFor p)

variable {p : Bool} {f : Edge} {c : Chord}

theorem isSpoke_iff (p : Bool) (f : Edge) :
    isSpoke p f = true ↔ ∃ k, f = spoke p k := by
  simp [isSpoke]

theorem chordsFor_length (p : Bool) (f : Edge) :
    (chordsFor p f).length = if isSpoke p f then 0 else 3 := by
  revert p f
  decide

theorem chords_length (p : Bool) : (chords p).length = 45 := by
  revert p
  decide

private def projections (p : Bool) (f : Edge) : List (Edge × Edge × Arm × Arm × Bool × Bool) :=
  (chordsFor p f).map fun c =>
    (c.x.f, c.y.f, c.x.k, c.y.k, c.x.bank.isSome, c.y.bank.isSome)

private theorem projections_ok (p : Bool) (f : Edge) :
    (projections p f).all (fun t =>
      t.1 == f && t.2.1 == f && decide (t.2.2.1 < t.2.2.2.1) &&
      t.2.2.2.2.1 == theta2610SimpleGraph.mustCross f (spoke p t.2.2.1) &&
      t.2.2.2.2.2 == theta2610SimpleGraph.mustCross f (spoke p t.2.2.2.1)) = true := by
  revert p f
  decide

theorem chord_structure (mem : c ∈ chordsFor p f) :
    c.x.f = f ∧ c.y.f = f ∧ c.x.k < c.y.k ∧
      c.x.bank.isSome = theta2610SimpleGraph.mustCross f (spoke p c.x.k) ∧
      c.y.bank.isSome = theta2610SimpleGraph.mustCross f (spoke p c.y.k) := by
  have check := List.all_eq_true.mp (projections_ok p f) _ (List.mem_map_of_mem mem)
  simpa only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, and_assoc] using check

theorem chord_mem (mem : c ∈ chords p) : c ∈ chordsFor p c.f := by
  obtain ⟨f, _, h⟩ := List.mem_flatMap.mp mem
  rw [Chord.f, (chord_structure h).1]
  exact h

theorem chord_lt (mem : c ∈ chords p) : c.x.k < c.y.k :=
  (chord_structure (chord_mem mem)).2.2.1

theorem chord_f (mem : c ∈ chords p) : c.y.f = c.x.f :=
  (chord_structure (chord_mem mem)).2.1

theorem chord_not_spoke (mem : c ∈ chords p) : isSpoke p c.f = false := by
  have h := chord_mem mem
  by_cases hs : isSpoke p c.f = true
  · rw [chordsFor, ite_eq_left hs] at h
    contradiction
  · exact Bool.eq_false_iff.mpr hs

theorem chord_banks (mem : c ∈ chords p) :
    c.x.bank.isSome = theta2610SimpleGraph.mustCross c.f (spoke p c.x.k) ∧
    c.y.bank.isSome = theta2610SimpleGraph.mustCross c.f (spoke p c.y.k) :=
  (chord_structure (chord_mem mem)).2.2.2

def chordKey (c : Chord) : Edge × Arm × Arm := (c.f, c.x.k, c.y.k)

theorem chord_keys (p : Bool) : ((chords p).map chordKey).Nodup := by
  revert p
  decide

theorem chords_nodup (p : Bool) : (chords p).Nodup :=
  List.Nodup.of_map _ (chord_keys p)

theorem chord_unique {d : Chord} (hc : c ∈ chords p) (hd : d ∈ chords p)
    (eq : chordKey c = chordKey d) : c = d :=
  (List.nodup_map_iff_inj_on (chords_nodup p)).mp (chord_keys p) c hc d hd eq

private theorem covers_pair (p : Bool) (f : Edge) (a b : Arm)
    (hf : isSpoke p f = false) (lt : a < b) : (f, a, b) ∈ (chordsFor p f).map chordKey := by
  revert p f a b
  decide

theorem chord_exists_unique (hf : isSpoke p f = false) (a b : Arm) (lt : a < b) :
    ∃! c : Chord, c ∈ chords p ∧ chordKey c = (f, a, b) := by
  obtain ⟨c, hc, key⟩ := List.mem_map.mp (covers_pair p f a b hf lt)
  have mem : c ∈ chords p := List.mem_flatMap.mpr ⟨f, List.mem_finRange _, hc⟩
  exact ⟨c, ⟨mem, key⟩, fun _ h => chord_unique h.1 mem (h.2.trans key.symm)⟩

theorem chords_order (p : Bool) : (chords p).Pairwise (fun c d => c.f ≤ d.f) := by
  apply List.pairwise_flatMap.mpr
  constructor
  · intro e _
    apply List.pairwise_iff_get.mpr
    intro i j _
    rw [Chord.f, Chord.f, (chord_structure ((chordsFor p e).get_mem i)).1,
      (chord_structure ((chordsFor p e).get_mem j)).1]
  · have ordered : (List.finRange 18).Pairwise (· ≤ ·) := by decide
    exact ordered.imp fun le _ hc _ hd => by
      rw [Chord.f, Chord.f, (chord_structure hc).1, (chord_structure hd).1]
      exact le

end Db666.K13

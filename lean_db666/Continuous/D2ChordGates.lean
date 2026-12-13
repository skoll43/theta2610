import D2MarkedTheta

/-!
# D2-02. Literal fields and defining clauses for a chord

The two optional literals distinguish edge contacts from corners. The
orientation field is a constant except when both contacts are interior.
Only that case allocates two XOR outputs, the second read negatively.
-/

namespace Db666.D2Geometry

open KSignedSum

structure ChordBits where
  t1 : Option Lit
  t2 : Option Lit
  delta : Bit

def ChordBits.eval (fn : Assign) (b : ChordBits) : D2Chord.Fields :=
  ⟨b.t1.map (Lit.eval fn), b.t2.map (Lit.eval fn), b.delta.eval fn⟩

theorem ChordBits.eval_kinds (b : ChordBits) (fn : Assign) :
    (b.eval fn).t1.isSome = b.t1.isSome ∧ (b.eval fn).t2.isSome = b.t2.isSome := by
  simp [ChordBits.eval]

def chordOnE1 : D2Chord.Mode → Bool
  | .v2Head | .v2Tail | .mid => true
  | _ => false

def chordOnE2 : D2Chord.Mode → Bool
  | .v1Tail | .v1Head | .mid => true
  | _ => false

/-- Literal table in the stored orientation of the residual edge.
The inputs `s1` and `s2` already incorporate the cut orientations. -/
def chordBits (m : D2Chord.Mode) (s1 s2 o z1 z2 : Lit) : ChordBits :=
  match m with
  | .v1v2 forward => ⟨none, none, .const forward⟩
  | .v1Tail => ⟨none, some s2, .const true⟩
  | .v1Head => ⟨none, some s2.neg, .const false⟩
  | .v2Head => ⟨some s1.neg, none, .const true⟩
  | .v2Tail => ⟨some s1, none, .const false⟩
  | .mid => ⟨some z1, some z2.neg, .lit o⟩

theorem chordBits_kinds (m : D2Chord.Mode) (s1 s2 o z1 z2 : Lit) :
    (chordBits m s1 s2 o z1 z2).t1.isSome = chordOnE1 m ∧
    (chordBits m s1 s2 o z1 z2).t2.isSome = chordOnE2 m := by
  cases m <;> exact ⟨rfl, rfl⟩

def chordCNF (m : D2Chord.Mode) (s1 s2 o z1 z2 : Lit) : CNF :=
  match m with
  | .mid => tseitinXor2 o s1 z1 ++ tseitinXor2 o s2 z2
  | _ => []

theorem chordCNF_iff (m : D2Chord.Mode) (s1 s2 o z1 z2 : Lit) (fn : Assign) :
    (chordCNF m s1 s2 o z1 z2).eval fn = true ↔
    (chordBits m s1 s2 o z1 z2).eval fn =
      D2Chord.chords m (s1.eval fn) (s2.eval fn) (o.eval fn) := by
  cases m <;> simp only [chordCNF, append_iff, tseitin_xor2_iff] <;>
    simp [chordBits, ChordBits.eval, Bit.eval, D2Chord.chords, lit_eval_neg, CNF.eval]

private theorem xor_below {a b z : Lit} {first : ℕ}
    (ha : a.var < first) (hb : b.var < first) (hz : z.var < first) :
    ∀ c ∈ tseitinXor2 a b z, ∀ l ∈ c, l.var < first := by
  simp [tseitinXor2, Lit.neg, ha, hb, hz]

theorem chordCNF_below (m : D2Chord.Mode) (s1 s2 o z1 z2 : Lit) (first : ℕ)
    (h : m = .mid → s1.var < first ∧ s2.var < first ∧ o.var < first ∧
      z1.var < first ∧ z2.var < first) :
    ∀ c ∈ chordCNF m s1 s2 o z1 z2, ∀ l ∈ c, l.var < first := by
  cases m <;> simp only [chordCNF, List.mem_append, List.not_mem_nil, false_implies, implies_true]
  obtain ⟨hs1, hs2, ho, hz1, hz2⟩ := h rfl
  intro c hc
  exact hc.elim (xor_below ho hs1 hz1 c) (xor_below ho hs2 hz2 c)

/-- Allocate consecutive fresh outputs for a middle chord. Other modes
consume no variables and impose no conditions on unused inputs. -/
theorem chordCNF_extend (m : D2Chord.Mode) (s1 s2 o : Lit) (first : ℕ) (fn : Assign)
    (fresh : m = .mid → s1.var < first ∧ s2.var < first ∧ o.var < first) :
    ∃ g : Assign, Agrees first fn g ∧
      (chordCNF m s1 s2 o ⟨first, true⟩ ⟨first + 1, true⟩).eval g = true := by
  cases m
  all_goals try exact ⟨fn, fun _ _ => rfl, rfl⟩
  obtain ⟨hs1, hs2, ho⟩ := fresh rfl
  let g : Assign := fun i =>
    if i = first then o.eval fn != s1.eval fn
    else if i = first + 1 then o.eval fn != s2.eval fn
    else fn i
  have keep : Agrees first fn g := by
    intro i hi
    simp [g, hi.ne, show i ≠ first + 1 by omega]
  have stable (l : Lit) (hl : l.var < first) : l.eval g = l.eval fn := by
    rw [Lit.eval, Lit.eval, keep _ hl]
  refine ⟨g, keep, ?_⟩
  rw [chordCNF, append_iff, tseitin_xor2_iff, tseitin_xor2_iff,
    stable o ho, stable s1 hs1, stable s2 hs2]
  simp [Lit.eval, g]

/-- Extending a model preserves every earlier clause simultaneously. -/
theorem chordCNF_append (m : D2Chord.Mode) (s1 s2 o : Lit) (first : ℕ) (fn : Assign)
    (fresh : m = .mid → s1.var < first ∧ s2.var < first ∧ o.var < first)
    (base : CNF) (below : ∀ c ∈ base, ∀ l ∈ c, l.var < first) (sat : base.eval fn = true) :
    ∃ g : Assign, Agrees first fn g ∧
      (base ++ chordCNF m s1 s2 o ⟨first, true⟩ ⟨first + 1, true⟩).eval g = true := by
  obtain ⟨g, keep, gates⟩ := chordCNF_extend m s1 s2 o first fn fresh
  refine ⟨g, keep, (append_iff ..).mpr ⟨?_, gates⟩⟩
  exact (EncoderCircuit.cnf_eval_congr g fn base
    (fun c hc l hl => keep _ (below c hc l hl))).trans sat

end Db666.D2Geometry

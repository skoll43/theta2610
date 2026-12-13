import Db666Verify.SatEncodingSoundness

/-!
# D2-02 and D2-03. Chord endpoints and membership

Finite order model for `HybridTKEncoder._encode_disk2_cut` in `tk_hybrid_probe.py`.
Ranks count events on the **stored** orientation of a residual edge `f`, including
the two ends and the endpoints of both removed intervals. The cut is ordered
`v1 → u → v2`. We assume the interval and sign data supplied by D2-01. In
particular, the input signs are already corrected by `sgn_along`.
-/

namespace Db666.D2Chord

/-- One removed closed interval and its encounter with the cut. -/
structure Encounter where
  lo : Nat
  pos : Nat
  hi : Nat
  left : lo ≤ pos
  right : pos ≤ hi

/-- The intervals are labelled by the cut edges, in either order along `f`. -/
structure Cut where
  last : Nat
  j1 : Encounter
  j2 : Encounter
  bound1 : j1.hi ≤ last
  bound2 : j2.hi ≤ last
  disjoint : j1.hi < j2.lo ∨ j2.hi < j1.lo

inductive Mode where
  | v1v2 (tailIsV1 : Bool)
  | v1Tail | v1Head | v2Head | v2Tail | mid
  deriving DecidableEq, Repr

/-- An encounter at rank zero is the tail of `f`. Rank `last` is its head.
An interior encounter is a crossing. This distinguishes the six Python modes. -/
def Cut.mode (c : Cut) : Mode :=
  if c.j1.pos = 0 then
    if c.j2.pos = c.last then .v1v2 true else .v1Tail
  else if c.j1.pos = c.last then
    if c.j2.pos = 0 then .v1v2 false else .v1Head
  else if c.j2.pos = c.last then .v2Head
  else if c.j2.pos = 0 then .v2Tail
  else .mid

/-- `none` is a corner (`v1` or `v2`). A present bit is true on the left bank
(stretch 0 or 2), false on the right bank (stretch 6 or 4). -/
structure Fields where
  t1 : Option Bool
  t2 : Option Bool
  delta : Bool
  deriving DecidableEq, Repr

/-- The evaluated `chords[f]` table. In the mid case the second XOR is negated. -/
def chords (mode : Mode) (s1 s2 ord12 : Bool) : Fields :=
  match mode with
  | .v1v2 forward => ⟨none, none, forward⟩
  | .v1Tail => ⟨none, some s2, true⟩
  | .v1Head => ⟨none, some (!s2), false⟩
  | .v2Head => ⟨some (!s1), none, true⟩
  | .v2Tail => ⟨some s1, none, false⟩
  | .mid => ⟨some (ord12 != s1), some (!(ord12 != s2)), ord12⟩

/-- At an interior crossing the sign gives the entry bank. The exit is opposite. -/
def Encounter.port (j : Encounter) (last : Nat) (sign exiting : Bool) : Option Bool :=
  if j.pos = 0 ∨ j.pos = last then none
  else some (if exiting then !sign else sign)

/-- Select the two ports facing the gap between the closed intervals. -/
def Cut.gapFields (c : Cut) (s1 s2 : Bool) : Fields :=
  let forward := decide (c.j1.hi < c.j2.lo)
  ⟨c.j1.port c.last s1 forward, c.j2.port c.last s2 (!forward), forward⟩

theorem Cut.forward_iff (c : Cut) : c.j1.hi < c.j2.lo ↔ c.j1.pos < c.j2.pos := by
  grind [Cut.disjoint, Encounter.left, Encounter.right]

/-- D2-02. The table locates both endpoints and determines whether the traversal
from the first port to the second follows the stored edge orientation. -/
theorem chords_correct (c : Cut) (s1 s2 : Bool) :
    chords c.mode s1 s2 (decide (c.j1.pos < c.j2.pos)) = c.gapFields s1 s2 := by
  have h1 := Nat.le_trans c.j1.right c.bound1
  have h2 := Nat.le_trans c.j2.right c.bound2
  have hne : c.j1.pos ≠ c.j2.pos := by
    grind [Cut.disjoint, Encounter.left, Encounter.right]
  simp only [Cut.gapFields, c.forward_iff]
  by_cases h : c.j1.pos < c.j2.pos
  · have hn1 : c.j1.pos ≠ c.last := by omega
    have hn2 : c.j2.pos ≠ 0 := by omega
    simp [Cut.mode, chords, Encounter.port, h, hn1, hn2]
    by_cases ha : c.j1.pos = 0 <;> by_cases hb : c.j2.pos = c.last <;>
      simp [ha, hb]
  · have hn1 : c.j1.pos ≠ 0 := by omega
    have hn2 : c.j2.pos ≠ c.last := by omega
    simp [Cut.mode, chords, Encounter.port, h, hn1, hn2]
    by_cases ha : c.j1.pos = c.last <;> by_cases hb : c.j2.pos = 0 <;>
      simp [ha, hb]

/-- The query is directed. The rank is that of `f ∩ g` along `f`, even if
`g` has no chord of its own. -/
def meetsChord (mode : Mode) (p1 p2 g : Nat) : Bool :=
  match mode with
  | .v1v2 _ => true
  | .v1Tail => decide (g < p2)
  | .v1Head => decide (p2 < g)
  | .v2Head => decide (p1 < g)
  | .v2Tail => decide (g < p1)
  | .mid => decide (p1 < g) != decide (p2 < g)

/-- A proper crossing outside the closed neighbourhood of the cut. -/
structure External (c : Cut) (g : Nat) : Prop where
  afterTail : 0 < g
  beforeHead : g < c.last
  off1 : g < c.j1.lo ∨ c.j1.hi < g
  off2 : g < c.j2.lo ∨ c.j2.hi < g

/-- Strict membership in the remaining component between the two intervals. -/
def InChord (c : Cut) (g : Nat) : Prop :=
  (c.j1.hi < g ∧ g < c.j2.lo) ∨ (c.j2.hi < g ∧ g < c.j1.lo)

/-- D2-03.1. Avoidance of both closed intervals transfers comparison with
the original encounters to comparison with the two ports. -/
theorem inChord_iff_between {c : Cut} {g : Nat} (hg : External c g) :
    InChord c g ↔
      (c.j1.pos < g ∧ g < c.j2.pos) ∨ (c.j2.pos < g ∧ g < c.j1.pos) := by
  grind [InChord, External, Encounter.left, Encounter.right]

/-- D2-03. All six branches agree with membership in the open chord. -/
theorem meetsChord_iff {c : Cut} {g : Nat} (hg : External c g) :
    meetsChord c.mode c.j1.pos c.j2.pos g = true ↔ InChord c g := by
  rw [inChord_iff_between hg]
  grind [External, Encounter.left, Encounter.right, Cut.mode, meetsChord]

/-- For the mid mode, the two emitted four-clause XORs are equivalent to
the endpoint specification. The returned second port uses the negated output. -/
theorem mid_fields_iff {c : Cut} (hm : c.mode = .mid) (a : Assign)
    (ord12 s1 s2 z1 z2 : Lit) (ho : ord12.eval a = decide (c.j1.pos < c.j2.pos)) :
    ((tseitinXor2 ord12 s1 z1).eval a = true ∧ (tseitinXor2 ord12 s2 z2).eval a = true) ↔
      Fields.mk (some (z1.eval a)) (some (z2.neg.eval a)) (ord12.eval a) =
        c.gapFields (s1.eval a) (s2.eval a) := by
  rw [← chords_correct, hm, tseitin_xor2_iff, tseitin_xor2_iff, lit_eval_neg, ho]
  simp [chords]

/-- The directed mid-mode membership gate accepts exactly the correct output. -/
theorem mid_meets_iff {c : Cut} {g : Nat} (hg : External c g) (hm : c.mode = .mid)
    (a : Assign) (ord1g ord2g z : Lit)
    (h1 : ord1g.eval a = decide (c.j1.pos < g))
    (h2 : ord2g.eval a = decide (c.j2.pos < g)) :
    (tseitinXor2 ord1g ord2g z).eval a = true ↔ (z.eval a = true ↔ InChord c g) := by
  rw [← meetsChord_iff hg, hm, tseitin_xor2_iff, h1, h2]
  exact Bool.eq_iff_iff

/-! The local cache stores evaluated literals under a fixed assignment.
Only the second edge of a valid query has to own a chord. -/

variable {Edge : Type}

abbrev Cache (Edge : Type) := Edge × Edge → Option Bool

def CacheSound (cuts : Edge → Option Cut) (rank : Edge → Edge → Nat)
    (cache : Cache Edge) : Prop :=
  ∀ g f c v, cuts f = some c → External c (rank g f) → cache (g, f) = some v →
    (v = true ↔ InChord c (rank g f))

def query [DecidableEq Edge] (cache : Cache Edge) (g f : Edge) (c : Cut) (p : Nat) :
    Bool × Cache Edge :=
  match cache (g, f) with
  | some v => (v, cache)
  | none =>
    let v := meetsChord c.mode c.j1.pos c.j2.pos p
    (v, fun key => if key = (g, f) then some v else cache key)

/-- Lookup and insertion preserve the invariant for every directed key. -/
theorem query_correct [DecidableEq Edge] {cuts : Edge → Option Cut}
    {rank : Edge → Edge → Nat} {cache : Cache Edge} (hs : CacheSound cuts rank cache)
    {g f : Edge} {c : Cut} (hc : cuts f = some c) (hg : External c (rank g f)) :
    let r := query cache g f c (rank g f)
    (r.1 = true ↔ InChord c (rank g f)) ∧ CacheSound cuts rank r.2 ∧
      r.2 (g, f) = some r.1 := by
  unfold query
  cases lookup : cache (g, f) with
  | some v => exact ⟨hs g f c v hc hg lookup, hs, lookup⟩
  | none =>
    refine ⟨meetsChord_iff hg, ?_, by simp⟩
    intro g' f' c' v hc' hg' hv
    by_cases same : (g', f') = (g, f)
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj same
      have : c' = c := Option.some.inj (hc'.symm.trans hc)
      subst c'
      simp at hv
      rw [← hv]
      exact meetsChord_iff hg
    · exact hs g' f' c' v hc' hg' (by simpa [same] using hv)

end Db666.D2Chord

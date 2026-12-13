import D2ChordTables

/-!
# D2-03. Directed membership by the four comparisons

The first pair compares the first encounter with the query in both
directions. The second pair uses the second encounter. The query needs
only to avoid the encounters themselves to test strict betweenness.
-/

open Set
open scoped unitInterval

namespace Db666.D2Geometry

open D2Incidence ContinuousCrossingOrder

def meetsBy (m : D2Chord.Mode) (a b c d : Bool) : Bool :=
  match m with
  | .v1v2 _ => true
  | .v1Tail => d
  | .v1Head => c
  | .v2Head => a
  | .v2Tail => b
  | .mid => a != c

theorem meetsBy_rank (m : D2Chord.Mode) (x y t : ℕ) :
    meetsBy m (decide (x < t)) (decide (t < x)) (decide (y < t)) (decide (t < y)) =
      D2Chord.meetsChord m x y t := by
  cases m <;> rfl

/-- Shrink both closed intervals to their encounter ranks. This preserves
the mode and makes every other interior rank external, even when it lies
inside one of the original closed intervals. -/
private theorem rank_between (K : D2Chord.Cut) {t : ℕ}
    (ht : 0 < t ∧ t < K.last) (hx : t ≠ K.j1.pos) (hy : t ≠ K.j2.pos) :
    D2Chord.meetsChord K.mode K.j1.pos K.j2.pos t = true ↔
      (K.j1.pos < t ∧ t < K.j2.pos) ∨ (K.j2.pos < t ∧ t < K.j1.pos) := by
  let point (n : ℕ) : D2Chord.Encounter := ⟨n, n, n, le_rfl, le_rfl⟩
  have sep : K.j1.pos < K.j2.pos ∨ K.j2.pos < K.j1.pos := by
    rcases K.disjoint with gap | gap
    · exact .inl (K.j1.right.trans_lt (gap.trans_le K.j2.left))
    · exact .inr (K.j2.right.trans_lt (gap.trans_le K.j1.left))
  let L : D2Chord.Cut := ⟨K.last, point K.j1.pos, point K.j2.pos,
    K.j1.right.trans K.bound1, K.j2.right.trans K.bound2, sep⟩
  have outside : D2Chord.External L t :=
    ⟨ht.1, ht.2, lt_or_gt_of_ne hx, lt_or_gt_of_ne hy⟩
  exact (D2Chord.meetsChord_iff outside).trans (D2Chord.inChord_iff_between outside)

variable {S : S2JordanSchoenfliesModel} {G : SimpleGraphFin}
variable [TopologicalSpace S.Point] {T : TopologicalS2Thrackle S G}
variable {P : ParameterizedEdges T} {c : Cut G} {f : Fin G.numEdges}
variable {a x b l y d : I}

theorem Coded.meets_iff (coded : Coded P c f a x b l y d) {t : I}
    (ht : t ∈ Ioo (0 : I) 1) (hx : t ≠ x) (hy : t ≠ y) :
    meetsBy (c.mode f) (decide (x < t)) (decide (t < x))
      (decide (y < t)) (decide (t < y)) = true ↔ BetweenContacts x t y := by
  obtain ⟨ρ, K, strict, zero, last, _, rx, _, _, ry, _, mode, _⟩ := coded.rank [t]
  let events : Set I := {z | z ∈ [(0 : I), 1, a, x, b, l, y, d, t]}
  have mx : x ∈ events := by simp [events]
  have my : y ∈ events := by simp [events]
  have mt : t ∈ events := by simp [events]
  have lo : (0 : I) ∈ events := by simp [events]
  have hi : (1 : I) ∈ events := by simp [events]
  have mid : 0 < ρ t ∧ ρ t < K.last := by
    rw [← zero, last]
    exact ⟨strict lo mt ht.1, strict mt hi ht.2⟩
  have nx : ρ t ≠ K.j1.pos := by
    rw [rx]
    exact fun eq => hx ((strict.injOn.eq_iff mt mx).mp eq)
  have ny : ρ t ≠ K.j2.pos := by
    rw [ry]
    exact fun eq => hy ((strict.injOn.eq_iff mt my).mp eq)
  have test := rank_between K mid nx ny
  rw [← meetsBy_rank, mode, rx, ry] at test
  simpa only [strict.lt_iff_lt mx mt, strict.lt_iff_lt mt mx,
    strict.lt_iff_lt my mt, strict.lt_iff_lt mt my, BetweenContacts] using test

end Db666.D2Geometry

import Mathlib.Topology.Path
import Db666Verify.D2Chord

/-!
Rank the finitely many parameters used on a residual edge. The endpoints
of the removed intervals and the encounters may coincide. Counting distinct
earlier parameters preserves these equalities and every strict comparison.
-/

open scoped unitInterval

namespace Db666.D2Geometry

noncomputable def eventRank (times : List I) (t : I) : ℕ :=
  (times.toFinset.filter (fun s => s < t)).card

theorem eventRank_strict (times : List I) :
    StrictMonoOn (eventRank times) {z | z ∈ times} := by
  intro x hx y _ hxy
  apply Finset.card_lt_card
  refine (Finset.ssubset_iff_of_subset ?_).mpr ⟨x, ?_, ?_⟩
  · intro t ht
    obtain ⟨h, htx⟩ := Finset.mem_filter.mp ht
    exact Finset.mem_filter.mpr ⟨h, htx.trans hxy⟩
  · exact Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hx, hxy⟩
  · simp

theorem eventRank_zero (times : List I) : eventRank times 0 = 0 := by
  unfold eventRank
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro t _
  exact not_lt.mpr (show (0 : I) ≤ t from bot_le)

private theorem packCut {a x b c y d last : ℕ}
    (ax : a ≤ x) (xb : x ≤ b) (cy : c ≤ y) (yd : y ≤ d)
    (gap : b < c ∨ d < a) (hb : b ≤ last) (hd : d ≤ last) :
    ∃ C : D2Chord.Cut, C.last = last ∧
      C.j1.lo = a ∧ C.j1.pos = x ∧ C.j1.hi = b ∧
      C.j2.lo = c ∧ C.j2.pos = y ∧ C.j2.hi = d :=
  ⟨⟨last, ⟨a, x, b, ax, xb⟩, ⟨c, y, d, cy, yd⟩, hb, hd, gap⟩,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Produce a single cut and rank map for both intervals and any finite
list of further crossings. No global ranking of the entire path is needed. -/
theorem rank_cut {a x b c y d : I} (ax : a ≤ x) (xb : x ≤ b) (cy : c ≤ y) (yd : y ≤ d)
    (gap : b < c ∨ d < a) (extra : List I) :
    ∃ (ρ : I → ℕ) (C : D2Chord.Cut),
      StrictMonoOn ρ {z | z ∈ (0 : I) :: 1 :: a :: x :: b :: c :: y :: d :: extra} ∧
      ρ 0 = 0 ∧ C.last = ρ 1 ∧
      C.j1.lo = ρ a ∧ C.j1.pos = ρ x ∧ C.j1.hi = ρ b ∧
      C.j2.lo = ρ c ∧ C.j2.pos = ρ y ∧ C.j2.hi = ρ d := by
  let times := (0 : I) :: 1 :: a :: x :: b :: c :: y :: d :: extra
  let ρ := eventRank times
  let S : Set I := {z | z ∈ times}
  have strict : StrictMonoOn ρ S := eventRank_strict times
  have mono := strict.monotoneOn
  have ha : a ∈ S := by simp [S, times]
  have hx : x ∈ S := by simp [S, times]
  have hb : b ∈ S := by simp [S, times]
  have hc : c ∈ S := by simp [S, times]
  have hy : y ∈ S := by simp [S, times]
  have hd : d ∈ S := by simp [S, times]
  have h₁ : (1 : I) ∈ S := by simp [S, times]
  have sep : ρ b < ρ c ∨ ρ d < ρ a :=
    gap.imp (strict hb hc) (strict hd ha)
  have bound₁ : ρ b ≤ ρ 1 := mono hb h₁ le_top
  have bound₂ : ρ d ≤ ρ 1 := mono hd h₁ le_top
  obtain ⟨C, hC⟩ := packCut (mono ha hx ax) (mono hx hb xb)
    (mono hc hy cy) (mono hy hd yd) sep bound₁ bound₂
  exact ⟨ρ, C, strict, eventRank_zero times, hC⟩

/-- One ranking works simultaneously for all recorded residual crossings.
At an interior parameter away from both removed intervals, the finite
six-mode test recognizes exactly the open geometric gap in either order. -/
theorem rank_meetsChord_iff {a x b c y d g : I} {extra : List I}
    {ρ : I → ℕ} {C : D2Chord.Cut}
    (strict : StrictMonoOn ρ {z | z ∈ (0 : I) :: 1 :: a :: x :: b :: c :: y :: d :: extra})
    (zero : ρ 0 = 0) (last : C.last = ρ 1)
    (lo₁ : C.j1.lo = ρ a) (hi₁ : C.j1.hi = ρ b)
    (lo₂ : C.j2.lo = ρ c) (hi₂ : C.j2.hi = ρ d)
    (hg : g ∈ extra) (interior : 0 < g ∧ g < 1)
    (off₁ : g < a ∨ b < g) (off₂ : g < c ∨ d < g) :
    D2Chord.External C (ρ g) ∧
      (D2Chord.meetsChord C.mode C.j1.pos C.j2.pos (ρ g) = true ↔
        (b < g ∧ g < c) ∨ (d < g ∧ g < a)) := by
  let S := {z | z ∈ (0 : I) :: 1 :: a :: x :: b :: c :: y :: d :: extra}
  have ha : a ∈ S := by simp [S]
  have hb : b ∈ S := by simp [S]
  have hc : c ∈ S := by simp [S]
  have hd : d ∈ S := by simp [S]
  have hg' : g ∈ S := by simp [S, hg]
  have h₀ : (0 : I) ∈ S := by simp [S]
  have h₁ : (1 : I) ∈ S := by simp [S]
  have outside : D2Chord.External C (ρ g) := by
    constructor
    · rw [← zero]
      exact strict h₀ hg' interior.1
    · rw [last]
      exact strict hg' h₁ interior.2
    · rw [lo₁, hi₁]
      exact off₁.imp (strict hg' ha) (strict hb hg')
    · rw [lo₂, hi₂]
      exact off₂.imp (strict hg' hc) (strict hd hg')
  refine ⟨outside, ?_⟩
  rw [D2Chord.meetsChord_iff outside, D2Chord.InChord, lo₁, hi₁, lo₂, hi₂,
    strict.lt_iff_lt hb hg', strict.lt_iff_lt hg' hc,
    strict.lt_iff_lt hd hg', strict.lt_iff_lt hg' ha]

end Db666.D2Geometry

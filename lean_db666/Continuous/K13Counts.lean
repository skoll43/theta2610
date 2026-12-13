import K13ChordRead

/-!
# K₁,₃. Active chords of a pole

Each residual edge gives three distinct contact ranks. Of the three
possible pairs, precisely the one joining the extreme ranks is inactive.
The count applies to every extension of a crossing pattern's primary
assignment, independently of the side variables.
-/

namespace Db666.K13

open Theta2610Encoder KSignedSum

variable {p : Bool} {f : Edge} {pat : Pattern} {a : Assign}

theorem vertices_length (p : Bool) : (vertices p).length = 13 := by
  revert p
  decide

theorem vertices_nodup (p : Bool) : (vertices p).Nodup :=
  (List.nodup_finRange _).filter _

private theorem in_row {c : Chord} {i j : Arm} (mem : c ∈ chords p)
    (key : chordKey c = (f, i, j)) : c ∈ chordsFor p f := by
  have eq : c.f = f := congrArg Prod.fst key
  exact eq ▸ chord_mem mem

private theorem active_gap {c : Chord} {i j : Arm} (mem : c ∈ chords p)
    (key : chordKey c = (f, i, j)) (keep : Agrees 1939 (primaryAssign pat) a) (s : Sides) :
    c.active.eval a s = true ↔
      ¬ StrictGap (hitRank pat p f i) (hitRank pat p f (third i j)) (hitRank pat p f j) := by
  simp only [chordKey, Prod.mk.injEq] at key
  rw [chord_active mem keep s, Chord.consecutive_iff pat (chord_lt mem).ne,
    key.1, key.2.1, key.2.2]

/-- Two consecutive pairs on any edge that is not a spoke. -/
theorem chordsFor_active (hf : isSpoke p f = false)
    (keep : Agrees 1939 (primaryAssign pat) a) (s : Sides) :
    ((chordsFor p f).filter fun c => c.active.eval a s).length = 2 := by
  obtain ⟨x, ⟨hx, kx⟩, _⟩ := chord_exists_unique hf 0 1 (by decide)
  obtain ⟨y, ⟨hy, ky⟩, _⟩ := chord_exists_unique hf 0 2 (by decide)
  obtain ⟨z, ⟨hz, kz⟩, _⟩ := chord_exists_unique hf 1 2 (by decide)
  have nd : [x, y, z].Nodup := by
    apply List.Nodup.of_map chordKey
    simp [kx, ky, kz]
  have sub : [x, y, z] ⊆ chordsFor p f := by
    simp only [List.cons_subset, List.nil_subset, and_true]
    exact ⟨in_row hx kx, in_row hy ky, in_row hz kz⟩
  have perm : [x, y, z].Perm (chordsFor p f) :=
    (nd.subperm sub).perm_of_length_le (by simp [chordsFor_length, hf])
  have h₀₁ := hitRank_ne pat hf (show (0 : Arm) ≠ 1 by decide)
  have h₀₂ := hitRank_ne pat hf (show (0 : Arm) ≠ 2 by decide)
  have h₁₂ := hitRank_ne pat hf (show (1 : Arm) ≠ 2 by decide)
  rw [← List.countP_eq_length_filter, ← perm.countP_eq]
  simp only [List.countP_cons, List.countP_nil, active_gap hx kx keep s,
    active_gap hy ky keep s, active_gap hz kz keep s, show third 0 1 = 2 by decide,
    show third 0 2 = 1 by decide, show third 1 2 = 0 by decide, StrictGap]
  split_ifs <;> omega

/-- Each pole contributes two active chords for each of its fifteen
residual edges, among the forty-five potential chords. -/
theorem chords_active (p : Bool) (keep : Agrees 1939 (primaryAssign pat) a) (s : Sides) :
    ((chords p).filter fun c => c.active.eval a s).length = 30 := by
  have row (e : Edge) :
      ((chordsFor p e).filter fun c => c.active.eval a s).length =
        if isSpoke p e then 0 else 2 := by
    cases h : isSpoke p e
    · exact chordsFor_active h keep s
    · simp [chordsFor, h]
  have total : ((List.finRange 18).map fun e => if isSpoke p e then 0 else 2).sum = 30 := by
    cases p <;> decide
  rw [chords, List.filter_flatMap, List.length_flatMap,
    List.map_congr_left (fun e _ => row e)]
  exact total

theorem chords_active_primary (p : Bool) (pat : Pattern) (s : Sides) :
    ((chords p).filter fun c => c.active.eval (primaryAssign pat) s).length = 30 :=
  chords_active p (pat := pat) (fun _ _ => rfl) s

end Db666.K13

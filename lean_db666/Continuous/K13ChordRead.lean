import K13Ranks
import K13Ports

/-!
# K₁,₃. Reading a potential chord

The test for activity compares the third contact with the two ends.
The same coordinate system gives the orientation of the chord and the
strict test for a residual crossing to be on it.
-/

namespace Db666.K13

open Theta2610Encoder KSignedSum

variable {p : Bool} {f g : Edge} {i j : Arm} {c : Chord} {pat : Pattern} {a : Assign}

private theorem port_valid_of_kind {x : Port} (hf : isSpoke p x.f = false)
    (kind : x.bank.isSome = theta2610SimpleGraph.mustCross x.f (spoke p x.k)) :
    Port.Valid p x := by
  unfold Port.Valid
  cases hb : x.bank
  · have corner_of_dep : ∀ p f k, isSpoke p f = false →
        theta2610SimpleGraph.mustCross f (spoke p k) = false → f ∈ corner p k := by decide
    rw [hb] at kind
    exact corner_of_dep p x.f x.k hf kind.symm
  · rw [hb] at kind
    exact (theta2610SimpleGraph.mustCross_symm _ _).trans kind.symm

theorem chord_valid (mem : c ∈ chords p) : Port.Valid p c.x ∧ Port.Valid p c.y := by
  obtain ⟨hx, hy⟩ := chord_banks mem
  have hf := chord_not_spoke mem
  refine ⟨port_valid_of_kind hf hx, port_valid_of_kind ?_ ?_⟩
  · rw [chord_f mem]
    exact hf
  · rw [chord_f mem]
    exact hy

private def guardBanks (p : Bool) (f : Edge) (i j : Arm) : B :=
  let k := third i j
  if theta2610SimpleGraph.mustCross f (spoke p k) then outsideGuard p f i j k else .const true

private def guardTip (p : Bool) (f : Edge) (j k : Arm) (tail : Bool) : B :=
  if j < k then
    let o := ord f (spoke p j) (spoke p k)
    .wire (if tail then o else o.neg)
  else
    let o := ord f (spoke p k) (spoke p j)
    .wire (if tail then o.neg else o)

/-- Only the three-bank case and the one-tip case occur on this graph.
In a one-tip row the two bank contacts still give one unconditional chord. -/
private inductive Form (p : Bool) (f : Edge) : Chord → Prop where
  | banks (i j : Arm) (lt : i < j)
      (hi : theta2610SimpleGraph.mustCross f (spoke p i) = true)
      (hj : theta2610SimpleGraph.mustCross f (spoke p j) = true) :
      Form p f (bankChord p f i j (guardBanks p f i j))
  | tip (i j : Arm) (tail : Bool) (ne : i ≠ j)
      (hr : ∀ P : Pattern, hitRank P p f i = if tail then 0 else 20)
      (hj : theta2610SimpleGraph.mustCross f (spoke p j) = true)
      (hk : theta2610SimpleGraph.mustCross f (spoke p (third i j)) = true) :
      Form p f (tipChord p f i j tail (guardTip p f j (third i j) tail))

private theorem others_spec (i : Arm) :
    let j := (others i).1
    let k := (others i).2
    i ≠ j ∧ i ≠ k ∧ j < k ∧ third j k = i ∧ third i j = k ∧ third i k = j := by
  revert i
  decide

private theorem form_tip (i : Arm) (tail : Bool)
    (hr : ∀ P : Pattern, hitRank P p f i = if tail then 0 else 20)
    (cross : ∀ k : Arm, theta2610SimpleGraph.mustCross f (spoke p k) = true ↔ i ≠ k)
    (mem : c ∈ oneTipChords p f i tail) : Form p f c := by
  obtain ⟨ij, ik, lt, jk, first, last⟩ := others_spec i
  have hj := (cross _).mpr ij
  have hk := (cross _).mpr ik
  simp only [oneTipChords, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl
  · have h := Form.banks _ _ lt hj hk
    have adj := mt (cross i).mp (not_not.mpr rfl)
    simpa only [guardBanks, jk, ite_eq_right adj] using h
  · have h := Form.tip _ _ tail ij hr hj (first.symm ▸ hk)
    simpa only [first, guardTip, ite_eq_left lt] using h
  · have h := Form.tip _ _ tail ik hr hk (last.symm ▸ hj)
    simpa only [last, guardTip, ite_eq_right lt.not_gt] using h

private theorem chord_form (mem : c ∈ chords p) : Form p c.f c := by
  have hf := chord_not_spoke mem
  have row := chord_mem mem
  have crosses := spoke_cross_iff hf
  rw [chordsFor, ite_eq_right (Bool.eq_false_iff.mp hf)] at row
  rw [show (theta2610SimpleGraph.endpoints c.f).1 = KCompare.tail c.f from rfl,
    show (theta2610SimpleGraph.endpoints c.f).2 = KCompare.head c.f from rfl] at row
  cases t : tipOf p (KCompare.tail c.f) <;> cases u : tipOf p (KCompare.head c.f) <;>
    simp only [t, u, ne_eq, Option.some.injEq, reduceCtorEq, not_false_eq_true, true_and,
      and_true] at crosses row
  · have all (i : Arm) := (crosses i).mpr trivial
    have banks (i j : Arm) (lt : i < j) :
        Form p c.f (bankChord p c.f i j (outsideGuard p c.f i j (third i j))) := by
      simpa only [guardBanks, ite_eq_left (all _)] using Form.banks i j lt (all i) (all j)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at row
    exact row.elim (fun h => h.symm ▸ banks 0 1 (by decide)) fun h =>
      h.elim (fun h => h.symm ▸ banks 0 2 (by decide)) (fun h => h.symm ▸ banks 1 2 (by decide))
  · rename_i i
    have no := mt (crosses i).mp (not_not.mpr rfl)
    exact form_tip i false (fun _ => by simp [hitRank, no, t]) crosses row
  · rename_i i
    have no := mt (crosses i).mp (not_not.mpr rfl)
    exact form_tip i true (fun _ => by simp [hitRank, no, t]) crosses row
  · have no := at_most_one_tip p c.f
    simp [t, u] at no

private theorem xor_gap {x t y : Nat} (nx : x ≠ t) (ny : y ≠ t) :
    (decide (x < t) != decide (y < t)) = true ↔ StrictGap x t y := by
  rw [bne_iff_ne, ne_eq, Bool.eq_iff_iff, decide_eq_true_eq, decide_eq_true_eq, StrictGap]
  omega

private theorem guardBanks_eval (keep : Agrees 1939 (primaryAssign pat) a) (s : Sides)
    (ne : i ≠ j)
    (hi : theta2610SimpleGraph.mustCross f (spoke p i) = true)
    (hj : theta2610SimpleGraph.mustCross f (spoke p j) = true) :
    (guardBanks p f i j).eval a s = true ↔
      ¬ StrictGap (hitRank pat p f i) (hitRank pat p f (third i j)) (hitRank pat p f j) := by
  rw [hitRank_cross pat hi, hitRank_cross pat hj]
  unfold guardBanks
  dsimp only
  split
  · rename_i hk
    obtain ⟨ik, jk, _⟩ := third_spec i j ne
    have xk := spoke_ne_of_ne p ik
    have yk := spoke_ne_of_ne p jk
    rw [hitRank_cross pat hk, outsideGuard, B.eval, E.eval, E.eval,
      ord_rank keep s hi hk xk, ord_rank keep s hj hk yk]
    rw [← xor_gap (crossRank_ne pat hi hk xk) (crossRank_ne pat hj hk yk)]
    simp
  · rename_i hk
    have bx := crossRank_bounds pat hi
    have by' := crossRank_bounds pat hj
    rw [B.eval, hitRank, dite_eq_right hk, StrictGap]
    refine iff_of_true rfl ?_
    split <;> omega

private theorem guardTip_eval {k : Arm} (keep : Agrees 1939 (primaryAssign pat) a)
    (s : Sides) (tail : Bool) (ne : j ≠ k)
    (hj : theta2610SimpleGraph.mustCross f (spoke p j) = true)
    (hk : theta2610SimpleGraph.mustCross f (spoke p k) = true) :
    (guardTip p f j k tail).eval a s = true ↔
      ¬ StrictGap (if tail then 0 else 20) (hitRank pat p f k) (hitRank pat p f j) := by
  have jk := spoke_ne_of_ne p ne
  have neq := crossRank_ne pat hj hk jk
  have bj := crossRank_bounds pat hj
  have bk := crossRank_bounds pat hk
  rw [hitRank_cross pat hj, hitRank_cross pat hk]
  unfold guardTip
  split
  · cases tail <;>
      simp only [Bool.false_eq_true, ↓reduceIte, B.eval, E.eval, StrictGap,
        ord_rank keep s hj hk jk, Bool.not_eq_true', decide_eq_false_iff_not,
        decide_eq_true_eq] <;> omega
  · cases tail <;>
      simp only [Bool.false_eq_true, ↓reduceIte, B.eval, E.eval, StrictGap,
        ord_rank keep s hk hj jk.symm, Bool.not_eq_true', decide_eq_false_iff_not,
        decide_eq_true_eq] <;> omega

private theorem third_comm (i j : Arm) : third i j = third j i := by revert i j; decide

private theorem Form.active (form : Form p f c) (lt : c.x.k < c.y.k)
    (keep : Agrees 1939 (primaryAssign pat) a) (s : Sides) :
    c.active.eval a s = true ↔ c.Consecutive pat p := by
  rw [Chord.consecutive_iff pat lt.ne]
  cases form with
  | banks i j h hi hj => exact guardBanks_eval keep s h.ne hi hj
  | tip i j tail ne hr hj hk =>
    have iff := guardTip_eval keep s tail (third_spec i j ne).2.1 hj hk
    rw [← hr pat] at iff
    by_cases ij : i < j
    · simpa only [tipChord, Chord.f, ite_eq_left ij] using iff
    · simp only [tipChord, Chord.f, ite_eq_right ij, third_comm j i]
      rw [strictGap_comm]
      exact iff

theorem chord_active (mem : c ∈ chords p)
    (keep : Agrees 1939 (primaryAssign pat) a) (s : Sides) :
    c.active.eval a s = true ↔ c.Consecutive pat p :=
  (chord_form mem).active (chord_lt mem) keep s

private theorem Form.delta (form : Form p f c) (keep : Agrees 1939 (primaryAssign pat) a)
    (s : Sides) :
    c.delta.eval a s = decide (hitRank pat p c.f c.x.k < hitRank pat p c.f c.y.k) := by
  cases form with
  | banks i j lt hi hj =>
    simp only [bankChord, Chord.f, B.eval, hitRank_cross pat hi, hitRank_cross pat hj,
      ord_rank keep s hi hj (spoke_ne_of_ne p lt.ne)]
  | tip i j tail ne hr hj hk =>
    have b := crossRank_bounds pat hj
    apply Bool.eq_iff_iff.mpr
    rcases lt_or_gt_of_ne ne with lt | gt <;> cases tail <;>
      simp only [tipChord, Chord.f, B.eval, Bool.false_eq_true, ↓reduceIte,
        decide_eq_true_eq, hr pat, hitRank_cross pat hj, *, lt_asymm]

theorem chord_delta (mem : c ∈ chords p) (keep : Agrees 1939 (primaryAssign pat) a)
    (s : Sides) :
    c.delta.eval a s = decide (hitRank pat p c.f c.x.k < hitRank pat p c.f c.y.k) :=
  (chord_form mem).delta keep s

private theorem sign_eval (keep : Agrees 1939 (primaryAssign pat) a) (s : Sides)
    (hi : theta2610SimpleGraph.mustCross f (spoke p i) = true) :
    (along p f i).eval a s = D2Orientation.along (outward p) (pat.sgn f (spoke p i)) :=
  D2Orientation.sgnAlong_eval keep (outward p)
    ((theta2610SimpleGraph.mustCross_symm _ _).trans hi)

private theorem Form.banks_eval (form : Form p f c) (keep : Agrees 1939 (primaryAssign pat) a)
    (s : Sides) :
    (theta2610SimpleGraph.mustCross c.f (spoke p c.x.k) = true →
      c.x.bank.map (E.eval a s) = some (D2Intervals.queryBank (c.delta.eval a s)
        (D2Orientation.along (outward p) (pat.sgn c.f (spoke p c.x.k))))) ∧
    (theta2610SimpleGraph.mustCross c.f (spoke p c.y.k) = true →
      c.y.bank.map (E.eval a s) = some (D2Intervals.queryBank (!c.delta.eval a s)
        (D2Orientation.along (outward p) (pat.sgn c.f (spoke p c.y.k))))) := by
  cases form with
  | banks i j lt hi hj =>
    simp only [bankChord, Chord.f, B.eval, Option.map_some, E.eval, sign_eval keep s hi,
      sign_eval keep s hj, hi, hj, true_implies]
    cases (ord f (spoke p i) (spoke p j)).eval a s <;>
      cases D2Orientation.along (outward p) (pat.sgn f (spoke p i)) <;>
      cases D2Orientation.along (outward p) (pat.sgn f (spoke p j)) <;>
      exact ⟨rfl, rfl⟩
  | tip i j tail ne hr hj hk =>
    have no : ¬ theta2610SimpleGraph.mustCross f (spoke p i) = true := by
      intro hi
      have b := crossRank_bounds pat hi
      have h := hr pat
      rw [hitRank_cross pat hi] at h
      split at h <;> omega
    rcases lt_or_gt_of_ne ne with lt | gt
    · cases tail <;>
        simp [tipChord, Chord.f, B.eval, lt, lt.not_gt, no, hj, E.eval,
          sign_eval keep s hj, D2Intervals.queryBank]
    · cases tail <;>
        simp [tipChord, Chord.f, B.eval, gt, gt.not_gt, no, hj, E.eval,
          sign_eval keep s hj, D2Intervals.queryBank]

theorem chord_x_bank (mem : c ∈ chords p) (keep : Agrees 1939 (primaryAssign pat) a)
    (s : Sides) (hx : theta2610SimpleGraph.mustCross c.f (spoke p c.x.k) = true) :
    c.x.bank.map (E.eval a s) = some (D2Intervals.queryBank (c.delta.eval a s)
      (D2Orientation.along (outward p) (pat.sgn c.f (spoke p c.x.k)))) :=
  ((chord_form mem).banks_eval keep s).1 hx

theorem chord_y_bank (mem : c ∈ chords p) (keep : Agrees 1939 (primaryAssign pat) a)
    (s : Sides) (hy : theta2610SimpleGraph.mustCross c.f (spoke p c.y.k) = true) :
    c.y.bank.map (E.eval a s) = some (D2Intervals.queryBank (!c.delta.eval a s)
      (D2Orientation.along (outward p) (pat.sgn c.f (spoke p c.y.k)))) :=
  ((chord_form mem).banks_eval keep s).2 hy

/-- The meeting test concerns only the open interval between the two
chosen encounters. Activity of this particular chord is a separate guard. -/
private theorem Form.meets (form : Form p f c) (keep : Agrees 1939 (primaryAssign pat) a)
    (s : Sides) (hg : isSpoke p g = false)
    (hc : theta2610SimpleGraph.mustCross f g = true) :
    (c.meets g).eval a s = true ↔
      StrictGap (hitRank pat p f c.x.k) (crossRank pat hc) (hitRank pat p f c.y.k) := by
  cases form with
  | banks i j lt hi hj =>
    have ngi := (residual_ne_spoke hg i).symm
    have ngj := (residual_ne_spoke hg j).symm
    simp only [Chord.meets, Chord.f, bankChord, E.eval, hitRank_cross pat hi,
      hitRank_cross pat hj, ord_rank keep s hi hc ngi, ord_rank keep s hj hc ngj]
    exact xor_gap (crossRank_ne pat hi hc ngi) (crossRank_ne pat hj hc ngj)
  | tip i j tail ne hr hj hk =>
    have ngj := residual_ne_spoke hg j
    have bg := crossRank_bounds pat hc
    have bj := crossRank_bounds pat hj
    by_cases h : i < j <;> cases tail <;>
      simp only [Chord.meets, Chord.f, tipChord, h, Bool.false_eq_true, ↓reduceIte,
        hitRank_cross pat hj, hr pat, ord_rank keep s hj hc ngj.symm,
        ord_rank keep s hc hj ngj, decide_eq_true_eq, StrictGap] <;> omega

theorem chord_meets (mem : c ∈ chords p) (keep : Agrees 1939 (primaryAssign pat) a)
    (s : Sides) (hg : isSpoke p g = false)
    (hc : theta2610SimpleGraph.mustCross c.f g = true) :
    (c.meets g).eval a s = true ↔
      StrictGap (hitRank pat p c.f c.x.k) (crossRank pat hc) (hitRank pat p c.f c.y.k) :=
  (chord_form mem).meets keep s hg hc

end Db666.K13

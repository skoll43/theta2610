import Db666Verify.CellularCoreFactor5

/-!
# ThrackleCoreFactor5: Direct Proof of `C.Factor5Local` from Primitive Incidence, `(H16)`, and $\Theta$-Exclusions

Closes the audit gap on `CellularCoreFactor5.lean`: instead of taking `hF5 : C.Factor5Local`
as an external hypothesis, this module defines `ThrackleCellularCore` (extending `CellularCore`)
with **only primitive local incidence and forbidden-configuration properties**:
1. **Pure 2-cell corner incidence** (`hCornerTransition`, `hCornerPureLong`):
   a corner between two distinct opposite faces has `deg ≥ 3` (`cornerWeight2 = 0`), and a
   corner between two pure-long sides (`len ≥ 12`) has `cornerWeight2 ≤ 1`.
2. **Single-face run-length bounds** (`hMaxShortRun`) from Filković's `(H16)` (`a + d ≥ 17 + s`)
   and the certified exclusion of $\Theta(2,6,10)$ (on `d = 12`, every octagon shares `≤ 1` side).
3. **Cyclic dumbbell-gap bounds** (`hDumbbellGap`) from Filković's `(H16)`:
   `DB(6,6) ≥ 6`, `DB(6,8) ≥ 4`, `DB(6,10) ≥ 2`, and `DB(8,8) ≥ 2` along every long facial walk.

**Neither `LongFaceAdmissible5` nor any `q2`/`u12` discharging inequality appears in the
hypotheses of `ThrackleCellularCore`.**

## Main Results (Pure Lean 4 Core — `0 sorry`, `0` custom axioms, `0 native_decide`)
1. `ThrackleCellularCore.faceQ2_universal_bound`:
   `faceQ2 fi ≤ 2 * (h + o + t - (r6 + r8 + r10)) + (p - r_sl)` proved directly on `C.sides fi`.
2. `ThrackleCellularCore.factor5Local`:
   **Proves `T.toCellularCore.Factor5Local`** for every `T : ThrackleCellularCore` across all
   even `d ≥ 12` (`d = 12, 14, 16, 18, ≥ 20`).
3. `ThrackleCellularCore.bound_counting`: `38 * m + 50 * χ + E ≤ 47 * n` (no `hF5` parameter).
4. `ThrackleCellularCore.bound_general` (`χ ≥ 1`): `38 * m + 50 ≤ 47 * n`.
5. `ThrackleCellularCore.bound_bipartite` (`χ ≥ 2`): `38 * m + 100 ≤ 47 * n`.
6. `cycle12ThrackleCore`: Constructive non-vacuous witness (`C_12` on `S^2`).
-/

namespace Db666

/-! ### Part 1: Finite Cyclic Indexing and Linear-Induction Combinatorics -/

/-- Sum of `f` over `0, 1, ..., n - 1`. -/
def sumRange (n : Nat) (f : Nat → Nat) : Nat :=
  match n with
  | 0 => 0
  | k + 1 => sumRange k f + f k

theorem sumRange_add (n : Nat) (f g : Nat → Nat) :
    sumRange n (fun i => f i + g i) = sumRange n f + sumRange n g := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [sumRange, ih]
    omega

theorem sumRange_congr (n : Nat) (f g : Nat → Nat)
    (h : ∀ i, i < n → f i = g i) :
    sumRange n f = sumRange n g := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [sumRange]
    rw [ih (fun i hi => h i (by omega)), h k (by omega)]

theorem sumRange_le (n : Nat) (f g : Nat → Nat)
    (h : ∀ i, i < n → f i ≤ g i) :
    sumRange n f ≤ sumRange n g := by
  induction n with
  | zero => exact Nat.le_refl 0
  | succ k ih =>
    simp only [sumRange]
    have h1 := ih (fun i hi => h i (by omega))
    have h2 := h k (by omega)
    omega

theorem sumRange_const (n c : Nat) :
    sumRange n (fun _ => c) = n * c := by
  induction n with
  | zero => simp [sumRange]
  | succ k ih =>
    simp only [sumRange, ih, Nat.succ_mul]

theorem sumRange_mul_left (n c : Nat) (f : Nat → Nat) :
    sumRange n (fun i => c * f i) = c * sumRange n f := by
  induction n with
  | zero => simp [sumRange]
  | succ k ih =>
    simp only [sumRange, ih, Nat.mul_add]

theorem sumRange_split (a b : Nat) (f : Nat → Nat) :
    sumRange (a + b) f = sumRange a f + sumRange b (fun i => f (a + i)) := by
  induction b with
  | zero => simp [sumRange]
  | succ k ih =>
    rw [Nat.add_succ]
    simp only [sumRange, ih]
    omega

theorem sumRange_congr_len {a b : Nat} (h : a = b) (f : Nat → Nat) :
    sumRange a f = sumRange b f := h ▸ rfl

/-- Cyclic shift invariance of `sumRange d` for any `d`-periodic function. -/
theorem sumRange_shift (d s : Nat) (hd : d > 0) (f : Nat → Nat)
    (_hPer : ∀ i, f (i % d) = f i) :
    sumRange d (fun i => f ((i + s) % d)) = sumRange d f := by
  have hMod : s % d < d := Nat.mod_lt s hd
  have hEq : sumRange d (fun i => f ((i + s) % d)) =
      sumRange d (fun i => f ((i + s % d) % d)) := by
    apply sumRange_congr
    intro i _
    rw [← Nat.add_mod_mod]
  rw [hEq]
  let r := s % d
  have hr : r < d := hMod
  have hSplit : d = (d - r) + r := by omega
  have hL : sumRange d (fun i => f ((i + r) % d)) =
      sumRange (d - r) (fun i => f ((i + r) % d)) +
      sumRange r (fun i => f (((d - r + i) + r) % d)) := by
    rw [sumRange_congr_len hSplit, sumRange_split]
  have hPart1 : sumRange (d - r) (fun i => f ((i + r) % d)) =
      sumRange (d - r) (fun i => f (r + i)) := by
    apply sumRange_congr
    intro i hi
    have hlt : i + r < d := by omega
    rw [Nat.mod_eq_of_lt hlt, Nat.add_comm]
  have hPart2 : sumRange r (fun i => f (((d - r + i) + r) % d)) =
      sumRange r f := by
    apply sumRange_congr
    intro i hi
    have hSum : (d - r + i) + r = d + i := by omega
    rw [hSum, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
  have hSplitR : d = r + (d - r) := by omega
  have hR : sumRange d f = sumRange r f + sumRange (d - r) (fun i => f (r + i)) := by
    rw [sumRange_congr_len hSplitR, sumRange_split]
  change sumRange d (fun i => f ((i + r) % d)) = sumRange d f
  rw [hL, hPart1, hPart2, hR]
  omega

/-- Bridge between `sumNat xs g` and `sumRange xs.length (fun i => g xs[i])`. -/
theorem sumNat_eq_sumRange {α : Type} [Inhabited α] (xs : List α) (g : α → Nat) :
    sumNat xs g = sumRange xs.length (fun i => g (xs.getD i default)) := by
  induction xs with
  | nil => rfl
  | cons x rest ih =>
    simp only [sumNat, List.length_cons]
    have hSplit : rest.length + 1 = 1 + rest.length := by omega
    rw [hSplit, sumRange_split]
    simp only [sumRange, Nat.zero_add, List.getD_cons_zero]
    rw [ih]
    have hRest : sumRange rest.length (fun i => g ((x :: rest).getD (1 + i) default)) =
        sumRange rest.length (fun i => g (rest.getD i default)) := by
      apply sumRange_congr
      intro i _
      have : 1 + i = i + 1 := by omega
      rw [this, List.getD_cons_succ]
    rw [hRest]

theorem filter_len_eq_sumRange {α : Type} [Inhabited α] (xs : List α) (p : α → Bool) :
    (xs.filter p).length = sumRange xs.length (fun i => if p (xs.getD i default) then 1 else 0) := by
  rw [← sumNat_count_eq_filter_len, sumNat_eq_sumRange]

/-- Count of `i < n` satisfying `P i = true`. -/
def countRange (n : Nat) (P : Nat → Bool) : Nat :=
  sumRange n (fun i => if P i then 1 else 0)

theorem countRange_le (n : Nat) (P Q : Nat → Bool)
    (h : ∀ i, i < n → P i = true → Q i = true) :
    countRange n P ≤ countRange n Q := by
  apply sumRange_le
  intro i hi
  cases hp : P i
  · simp
  · simp [h i hi hp]

theorem countRange_pos_of_witness (n k : Nat) (P : Nat → Bool)
    (hk : k < n) (hp : P k = true) :
    countRange n P ≥ 1 := by
  induction n with
  | zero => omega
  | succ m ih =>
    unfold countRange at ih ⊢
    simp only [sumRange]
    by_cases hkm : k = m
    · rw [← hkm, hp]; simp
    · have h1 := ih (by omega)
      omega

theorem exists_of_countRange_pos (n : Nat) (P : Nat → Bool) (h : countRange n P > 0) :
    ∃ k, k < n ∧ P k = true := by
  induction n with
  | zero => simp [countRange, sumRange] at h
  | succ m ih =>
    unfold countRange at ih h
    simp only [sumRange] at h
    cases hm : P m
    · simp [hm] at h
      obtain ⟨k, hk, hpk⟩ := ih h
      exact ⟨k, by omega, hpk⟩
    · exact ⟨m, by omega, hm⟩

/-- **Linear Gap-Packing Lemma**:
    If `A : Nat → Bool` has `A 0 = false` (actually: every `runEnd` `i < n` is followed
    by `G` `false`s inside `0..n-1`, and `A (n-1)` is handled by rotation), specifically:
    if whenever `i < n` has `A i = true` and `A (i+1) = false`, we have `i + G < n` and
    `∀ k, 1 ≤ k ≤ G → A (i + k) = false`, then
    `countRange n A + G * countRange n (fun i => A i && !A (i+1)) ≤ n`. -/
theorem linear_gap_packing (n G : Nat) (A : Nat → Bool)
    (hGap : ∀ i, i < n → A i = true → A (i + 1) = false →
      i + G < n ∧ ∀ k, 1 ≤ k → k ≤ G → A (i + k) = false) :
    countRange n A + G * countRange n (fun i => A i && !A (i + 1)) ≤ n := by
  -- Track cooldown `cd` of guaranteed future `false`s starting at `m`.
  suffices hGen : ∀ m, m ≤ n →
      ∃ cd, (∀ k, k < cd → m + k < n ∧ A (m + k) = false) ∧
        countRange m A + G * countRange m (fun i => A i && !A (i + 1)) ≤ m + cd by
    obtain ⟨cd, hCd, hLe⟩ := hGen n (Nat.le_refl n)
    have hCd0 : cd = 0 := by
      apply Classical.byContradiction; intro hNe
      have := (hCd 0 (by omega)).1
      omega
    omega
  intro m hm
  induction m with
  | zero =>
    refine ⟨0, ?_, ?_⟩
    · intro k hk; omega
    · simp [countRange, sumRange]
  | succ k ih =>
    obtain ⟨cd, hCd, hLe⟩ := ih (by omega)
    unfold countRange at hLe ⊢
    dsimp only at hLe
    simp only [sumRange]
    by_cases hak : A k = true
    · -- A k = true: cooldown MUST be 0!
      have hCd0 : cd = 0 := by
        apply Classical.byContradiction; intro hNe
        have hF := (hCd 0 (by omega)).2
        simp [hak] at hF
      by_cases hak1 : A (k + 1) = true
      · -- Continuing true: cooldown stays 0
        refine ⟨0, ?_, ?_⟩
        · intro r hr; omega
        · simp only [hak, hak1, Bool.not_true, Bool.and_false, Bool.false_eq_true, ite_true, ite_false, Nat.add_zero]; omega
      · -- Run-end at k: launch cooldown G!
        have hak1F : A (k + 1) = false := Bool.eq_false_iff.mpr hak1
        have ⟨hBound, hAllF⟩ := hGap k (by omega) hak hak1F
        refine ⟨G, ?_, ?_⟩
        · intro r hr
          have h1 : k + 1 + r = k + (r + 1) := by omega
          rw [h1]
          exact ⟨by omega, hAllF (r + 1) (by omega) (by omega)⟩
        · simp only [hak, hak1F, Bool.not_false, Bool.and_true, ite_true, Nat.mul_add, Nat.mul_one]; omega
    · -- A k = false
      have hakF : A k = false := Bool.eq_false_iff.mpr hak
      refine ⟨cd - 1, ?_, ?_⟩
      · intro r hr
        have := hCd (r + 1) (by omega)
        have hIdx : k + (r + 1) = k + 1 + r := by omega
        rw [hIdx] at this
        exact this
      · simp only [hakF, Bool.false_and, Bool.false_eq_true, ite_false, Nat.add_zero]; omega

/-- **Linear Disjoint-Block Value Lemma**:
    For every run-end `i < n` of `A` (`A i = true ∧ A (i+1) = false`), if `i + G < n`,
    `∀ k ∈ [1..G], A (i+k) = false`, and the block `[i+1 .. i+G]` has total `val`-sum `≥ B`,
    then `sumRange n val ≥ B * countRange n (fun i => A i && !A (i+1))`. -/
theorem linear_disjoint_block_sum (n G B : Nat) (A : Nat → Bool) (val : Nat → Nat)
    (hGap : ∀ i, i < n → A i = true → A (i + 1) = false →
      i + G < n ∧
      (∀ k, 1 ≤ k → k ≤ G → A (i + k) = false) ∧
      sumRange G (fun r => val (i + 1 + r)) ≥ B) :
    sumRange n val ≥ B * countRange n (fun i => A i && !A (i + 1)) := by
  -- Track remaining promised `val` sum inside the current cooldown window `[m .. m + cd - 1]`.
  suffices hGen : ∀ m, m ≤ n →
      ∃ cd, (∀ k, k < cd → m + k < n ∧ A (m + k) = false) ∧
        sumRange m val + sumRange cd (fun r => val (m + r)) ≥
        B * countRange m (fun i => A i && !A (i + 1)) by
    obtain ⟨cd, hCd, hGe⟩ := hGen n (Nat.le_refl n)
    have hCd0 : cd = 0 := by
      apply Classical.byContradiction; intro hNe
      have := (hCd 0 (by omega)).1
      omega
    rw [hCd0] at hGe
    simp only [sumRange, Nat.add_zero] at hGe
    exact hGe
  intro m hm
  induction m with
  | zero =>
    refine ⟨0, ?_, ?_⟩
    · intro k hk; omega
    · simp [countRange, sumRange]
  | succ k ih =>
    obtain ⟨cd, hCd, hGe⟩ := ih (by omega)
    unfold countRange at hGe ⊢
    simp only [sumRange]
    by_cases hak : A k = true
    · -- A k = true: cooldown MUST be 0!
      have hCd0 : cd = 0 := by
        apply Classical.byContradiction; intro hNe
        have hF := (hCd 0 (by omega)).2
        simp [hak] at hF
      rw [hCd0] at hGe
      simp only [sumRange, Nat.add_zero] at hGe
      by_cases hak1 : A (k + 1) = true
      · -- Continuing true
        refine ⟨0, ?_, ?_⟩
        · intro r hr; omega
        · simp only [hak, hak1, Bool.not_true, Bool.and_false, Bool.false_eq_true, ite_false, Nat.add_zero, sumRange]; omega
      · -- Run-end at k: open a fresh cooldown window of length G with sum >= B!
        have hak1F : A (k + 1) = false := Bool.eq_false_iff.mpr hak1
        have ⟨hBound, hAllF, hVal⟩ := hGap k (by omega) hak hak1F
        refine ⟨G, ?_, ?_⟩
        · intro r hr
          have h1 : k + 1 + r = k + (r + 1) := by omega
          rw [h1]
          exact ⟨by omega, hAllF (r + 1) (by omega) (by omega)⟩
        · simp only [hak, hak1F, Bool.not_false, Bool.and_true, ite_true, Nat.mul_add, Nat.mul_one]
          omega
    · -- A k = false: pop val k from cooldown if cd > 0
      have hakF : A k = false := Bool.eq_false_iff.mpr hak
      cases cd with
      | zero =>
        refine ⟨0, ?_, ?_⟩
        · intro r hr; omega
        · simp only [hakF, Bool.false_and, Bool.false_eq_true, ite_false, Nat.add_zero, sumRange] at hGe ⊢; omega
      | succ c =>
        refine ⟨c, ?_, ?_⟩
        · intro r hr
          have := hCd (r + 1) (by omega)
          have hIdx : k + (r + 1) = k + 1 + r := by omega
          rw [hIdx] at this
          exact this
        · have hSplit : c + 1 = 1 + c := by omega
          rw [hSplit, sumRange_split] at hGe
          simp only [sumRange, Nat.zero_add, Nat.add_zero] at hGe
          have hShift : sumRange c (fun r => val (k + (1 + r))) =
              sumRange c (fun r => val (k + 1 + r)) := by
            apply sumRange_congr
            intro r _
            congr 1; omega
          rw [hShift] at hGe
          simp only [hakF, Bool.false_and, Bool.false_eq_true, ite_false, Nat.add_zero]; omega

/-! ### Part 2: Cyclic Incidence Definitions on `CellularCore` -/

namespace CellularCore

/-- Corner vertex at cyclic position `i` of face `fi` (mod `d`). -/
def vertAt (C : CellularCore) (fi : Fin C.numFaces) (i : Nat) : Fin C.numVerts :=
  let d := (C.sides fi).length
  if hd : d > 0 then
    ((C.sides fi)[i % d]'(Nat.mod_lt i hd)).1
  else
    -- unreachable for CellularCore since d >= 6
    ⟨0, by
      have h6 := (C.hFaceEvenGe6 fi).1
      omega⟩

/-- Exact opposite face at cyclic position `i` (clean `getElem` definition). -/
def oppAt (C : CellularCore) (fi : Fin C.numFaces) (i : Nat) : Fin C.numFaces :=
  let d := (C.sides fi).length
  have hd : d > 0 := by have := (C.hFaceEvenGe6 fi).1; omega
  ((C.sides fi)[i % d]'(Nat.mod_lt i hd)).2

/-- Length of the opposite face at cyclic position `i`. -/
def oppLenAt (C : CellularCore) (fi : Fin C.numFaces) (i : Nat) : Nat :=
  (C.sides (C.oppAt fi i)).length

/-- Previous cyclic index `(i + d - 1) % d`. -/
def prevIdx (d i : Nat) : Nat := (i + d - 1) % d

theorem oppAt_mod (C : CellularCore) (fi : Fin C.numFaces) (i : Nat) :
    C.oppAt fi (i % (C.sides fi).length) = C.oppAt fi i := by
  unfold oppAt
  simp only [Nat.mod_mod]

theorem oppLenAt_mod (C : CellularCore) (fi : Fin C.numFaces) (i : Nat) :
    C.oppLenAt fi (i % (C.sides fi).length) = C.oppLenAt fi i := by
  unfold oppLenAt
  rw [oppAt_mod]

theorem vertAt_mod (C : CellularCore) (fi : Fin C.numFaces) (i : Nat) :
    C.vertAt fi (i % (C.sides fi).length) = C.vertAt fi i := by
  unfold vertAt
  have hd : (C.sides fi).length > 0 := by have := (C.hFaceEvenGe6 fi).1; omega
  simp only [hd, dite_true, Nat.mod_mod]

theorem sumNat_sides_eq_sumRange (C : CellularCore) (fi : Fin C.numFaces)
    (g : Fin C.numVerts × Fin C.numFaces → Nat) :
    sumNat (C.sides fi) g =
    sumRange (C.sides fi).length (fun i => g (C.vertAt fi i, C.oppAt fi i)) := by
  have hd : (C.sides fi).length > 0 := by have := (C.hFaceEvenGe6 fi).1; omega
  have hElem : ∀ (l : List (Fin C.numVerts × Fin C.numFaces)),
      sumNat l g = sumRange l.length (fun i => if hi : i < l.length then g l[i] else 0) := by
    intro l
    induction l with
    | nil => rfl
    | cons x rest ih =>
      simp only [sumNat, List.length_cons]
      have hRec : ∀ (n : Nat) (f : Nat → Nat),
          sumRange (n + 1) f = f 0 + sumRange n (fun i => f (i + 1)) := by
        intro n
        induction n with
        | zero => intro f; simp [sumRange]
        | succ k ihk =>
          intro f
          have h1 := ihk f
          simp only [sumRange] at h1 ⊢
          omega
      rw [hRec]
      simp only [Nat.zero_lt_succ, dite_true, List.getElem_cons_zero]
      rw [ih]
      congr 1
      apply sumRange_congr
      intro i hi
      have h1 : i + 1 < rest.length + 1 := by omega
      simp only [h1, hi, dite_true, List.getElem_cons_succ]
  rw [hElem (C.sides fi)]
  apply sumRange_congr
  intro i hi
  simp only [hi, dite_true]
  unfold vertAt oppAt
  simp only [hd, dite_true, Nat.mod_eq_of_lt hi]

/-- Number of decagon-adjacent sides (`len = 10`) on face `fi`. -/
def faceDecSides (C : CellularCore) (fi : Fin C.numFaces) : Nat :=
  countRange (C.sides fi).length (fun i => C.oppLenAt fi i == 10)

/-- Number of pure-long sides (`len ≥ 12`) on face `fi`. -/
def facePureLongSides (C : CellularCore) (fi : Fin C.numFaces) : Nat :=
  countRange (C.sides fi).length (fun i => decide (C.oppLenAt fi i ≥ 12))

/-- Number of cyclic runs of hexagons (`len = 6`) on face `fi` (counted by run-ends). -/
def faceHexRuns (C : CellularCore) (fi : Fin C.numFaces) : Nat :=
  countRange (C.sides fi).length (fun i =>
    (C.oppLenAt fi i == 6) && (C.oppAt fi i != C.oppAt fi (i + 1)))

/-- Number of cyclic runs of octagons (`len = 8`) on face `fi` (counted by run-ends). -/
def faceOctRuns (C : CellularCore) (fi : Fin C.numFaces) : Nat :=
  countRange (C.sides fi).length (fun i =>
    (C.oppLenAt fi i == 8) && (C.oppAt fi i != C.oppAt fi (i + 1)))

/-- Number of cyclic runs of decagons (`len = 10`) on face `fi` (counted by run-ends). -/
def faceDecRuns (C : CellularCore) (fi : Fin C.numFaces) : Nat :=
  countRange (C.sides fi).length (fun i =>
    (C.oppLenAt fi i == 10) && (C.oppAt fi i != C.oppAt fi (i + 1)))

/-- Number of short-to-long cyclic transitions (`oppLen(i) ≤ 10` and `oppLen(i+1) ≥ 12`). -/
def faceShortToLong (C : CellularCore) (fi : Fin C.numFaces) : Nat :=
  countRange (C.sides fi).length (fun i =>
    decide (C.oppLenAt fi i ≤ 10) && decide (C.oppLenAt fi (i + 1) ≥ 12))

theorem faceHexSides_eq_countRange (C : CellularCore) (fi : Fin C.numFaces) :
    C.faceHexSides fi = countRange (C.sides fi).length (fun i => C.oppLenAt fi i == 6) := by
  unfold faceHexSides countRange
  rw [← sumNat_count_eq_filter_len, C.sumNat_sides_eq_sumRange]
  rfl

theorem faceOctSides_eq_countRange (C : CellularCore) (fi : Fin C.numFaces) :
    C.faceOctSides fi = countRange (C.sides fi).length (fun i => C.oppLenAt fi i == 8) := by
  unfold faceOctSides countRange
  rw [← sumNat_count_eq_filter_len, C.sumNat_sides_eq_sumRange]
  rfl

theorem faceQ2_eq_sumRange (C : CellularCore) (fi : Fin C.numFaces) :
    C.faceQ2 fi = sumRange (C.sides fi).length (fun i => C.cornerWeight2 (C.vertAt fi i)) := by
  unfold faceQ2
  rw [C.sumNat_sides_eq_sumRange]

/-- Exact partition of the `d` sides of any face into `h + o + t + p = d`. -/
theorem face_sides_partition (C : CellularCore) (fi : Fin C.numFaces) :
    C.faceHexSides fi + C.faceOctSides fi + C.faceDecSides fi + C.facePureLongSides fi =
    (C.sides fi).length := by
  rw [C.faceHexSides_eq_countRange, C.faceOctSides_eq_countRange]
  unfold faceDecSides facePureLongSides countRange
  rw [← sumRange_add, ← sumRange_add, ← sumRange_add]
  have hOne : ∀ i, i < (C.sides fi).length →
      (if (C.oppLenAt fi i == 6) then 1 else 0) +
      (if (C.oppLenAt fi i == 8) then 1 else 0) +
      (if (C.oppLenAt fi i == 10) then 1 else 0) +
      (if decide (C.oppLenAt fi i ≥ 12) then 1 else 0) = 1 := by
    intro i _
    have hEven := C.hFaceEvenGe6 (C.oppAt fi i)
    unfold oppLenAt
    by_cases h6 : (C.sides (C.oppAt fi i)).length = 6
    · simp [h6]
    · by_cases h8 : (C.sides (C.oppAt fi i)).length = 8
      · simp [h8]
      · by_cases h10 : (C.sides (C.oppAt fi i)).length = 10
        · simp [h10]
        · have h12 : (C.sides (C.oppAt fi i)).length ≥ 12 := by omega
          simp [h6, h8, h10, h12]
  rw [sumRange_congr _ _ (fun _ => 1) hOne, sumRange_const]
  omega

/-- Every run-start count equals the corresponding run-end count (shift by 1). -/
theorem shortRunStarts_eq_ends (C : CellularCore) (fi : Fin C.numFaces) :
    countRange (C.sides fi).length (fun i =>
      decide (C.oppLenAt fi (i + 1) ≤ 10) && (C.oppAt fi i != C.oppAt fi (i + 1))) =
    C.faceHexRuns fi + C.faceOctRuns fi + C.faceDecRuns fi := by
  have hd : (C.sides fi).length > 0 := by have := (C.hFaceEvenGe6 fi).1; omega
  -- First show LHS equals countRange of `oppLen(i) <= 10 && oppAt(i) != oppAt(i+1)`?
  -- Wait: run-starts at i+1 (oppLen(i+1)<=10 ∧ opp(i)≠opp(i+1)) equals run-ends at i (oppLen(i)<=10 ∧ opp(i)≠opp(i+1))
  -- because for each fixed short face f, #starts(f) = #ends(f) (both equal #{i | opp(i)=f ∧ opp(i+1)≠f} via
  -- #{i | opp(i)≠f ∧ opp(i+1)=f} = #{i | opp(i)=f ∧ opp(i+1)≠f}).
  -- Prove directly: for any predicate P : Nat → Bool with period d,
  -- count(P i && !P(i+1)) = count(!P i && P(i+1)), and here sum over faces or notice:
  -- Actually for `oppAt fi i`:
  -- sum_{i} (if oppLen(i+1)<=10 ∧ opp(i)≠opp(i+1) then 1 else 0)
  -- vs sum_{i} (if oppLen(i)<=10 ∧ opp(i)≠opp(i+1) then 1 else 0):
  -- Notice `1_{oppLen(i)<=10 ∧ opp(i)=opp(i+1)} = 1_{oppLen(i+1)<=10 ∧ opp(i)=opp(i+1)}` identically!
  -- And `sum 1_{oppLen(i)<=10} = sum 1_{oppLen(i+1)<=10}` by shift invariance!
  -- Subtracting the two gives `sum 1_{oppLen(i)<=10 ∧ opp(i)≠opp(i+1)} = sum 1_{oppLen(i+1)<=10 ∧ opp(i)≠opp(i+1)}`!!
  have hShiftShort :
      countRange (C.sides fi).length (fun i => decide (C.oppLenAt fi (i + 1) ≤ 10)) =
      countRange (C.sides fi).length (fun i => decide (C.oppLenAt fi i ≤ 10)) := by
    unfold countRange
    have hPer : ∀ i, (if decide (C.oppLenAt fi (i % (C.sides fi).length) ≤ 10) then 1 else 0) =
        (if decide (C.oppLenAt fi i ≤ 10) then 1 else 0) := by
      intro i; rw [C.oppLenAt_mod]
    have hEq := sumRange_shift (C.sides fi).length 1 hd
      (fun i => if decide (C.oppLenAt fi i ≤ 10) then 1 else 0) hPer
    have hCon : sumRange (C.sides fi).length (fun i => if decide (C.oppLenAt fi ((i + 1) % (C.sides fi).length) ≤ 10) then 1 else 0) =
        sumRange (C.sides fi).length (fun i => if decide (C.oppLenAt fi (i + 1) ≤ 10) then 1 else 0) := by
      apply sumRange_congr; intro i _; rw [C.oppLenAt_mod]
    rw [← hCon, hEq]
  have hSame :
      countRange (C.sides fi).length (fun i =>
        decide (C.oppLenAt fi (i + 1) ≤ 10) && (C.oppAt fi i == C.oppAt fi (i + 1))) =
      countRange (C.sides fi).length (fun i =>
        decide (C.oppLenAt fi i ≤ 10) && (C.oppAt fi i == C.oppAt fi (i + 1))) := by
    apply sumRange_congr
    intro i _
    by_cases hEq : C.oppAt fi i = C.oppAt fi (i + 1)
    · have hLen : C.oppLenAt fi i = C.oppLenAt fi (i + 1) := by unfold oppLenAt; rw [hEq]
      simp [hEq, hLen]
    · have hBeq : (C.oppAt fi i == C.oppAt fi (i + 1)) = false := beq_false_of_ne hEq
      simp [hBeq]
  have hSplit1 :
      countRange (C.sides fi).length (fun i =>
        decide (C.oppLenAt fi (i + 1) ≤ 10) && (C.oppAt fi i != C.oppAt fi (i + 1))) +
      countRange (C.sides fi).length (fun i =>
        decide (C.oppLenAt fi (i + 1) ≤ 10) && (C.oppAt fi i == C.oppAt fi (i + 1))) =
      countRange (C.sides fi).length (fun i => decide (C.oppLenAt fi (i + 1) ≤ 10)) := by
    unfold countRange
    rw [← sumRange_add]
    apply sumRange_congr
    intro i _
    cases h1 : decide (C.oppLenAt fi (i + 1) ≤ 10) <;>
      cases h2 : (C.oppAt fi i == C.oppAt fi (i + 1)) <;>
      simp [bne, h1, h2]
  have hSplit2 :
      countRange (C.sides fi).length (fun i =>
        decide (C.oppLenAt fi i ≤ 10) && (C.oppAt fi i != C.oppAt fi (i + 1))) +
      countRange (C.sides fi).length (fun i =>
        decide (C.oppLenAt fi i ≤ 10) && (C.oppAt fi i == C.oppAt fi (i + 1))) =
      countRange (C.sides fi).length (fun i => decide (C.oppLenAt fi i ≤ 10)) := by
    unfold countRange
    rw [← sumRange_add]
    apply sumRange_congr
    intro i _
    cases h1 : decide (C.oppLenAt fi i ≤ 10) <;>
      cases h2 : (C.oppAt fi i == C.oppAt fi (i + 1)) <;>
      simp [bne, h1, h2]
  have hEndsDecomp :
      countRange (C.sides fi).length (fun i =>
        decide (C.oppLenAt fi i ≤ 10) && (C.oppAt fi i != C.oppAt fi (i + 1))) =
      C.faceHexRuns fi + C.faceOctRuns fi + C.faceDecRuns fi := by
    unfold faceHexRuns faceOctRuns faceDecRuns countRange
    rw [← sumRange_add, ← sumRange_add]
    apply sumRange_congr
    intro i _
    have hEven := C.hFaceEvenGe6 (C.oppAt fi i)
    unfold oppLenAt
    cases hNe : (C.oppAt fi i != C.oppAt fi (i + 1))
    · simp [hNe]
    · by_cases h6 : (C.sides (C.oppAt fi i)).length = 6
      · simp [h6, hNe]
      · by_cases h8 : (C.sides (C.oppAt fi i)).length = 8
        · simp [h8, hNe]
        · by_cases h10 : (C.sides (C.oppAt fi i)).length = 10
          · simp [h10, hNe]
          · have h12 : (C.sides (C.oppAt fi i)).length ≥ 12 := by omega
            have hNot10 : ¬ ((C.sides (C.oppAt fi i)).length ≤ 10) := by omega
            simp [h6, h8, h10, hNot10, hNe]
  omega

end CellularCore

/-! ### Part 3: `ThrackleCellularCore` — Primitive Geometric & `(H16)` + $\Theta$ Hypotheses Only -/

/-- A `CellularCore` arising from a thrackle embedding satisfying Filković's 16-vertex
    sparsity `(H16)` and the certified exclusions of $\Theta(2,8,8)$ and $\Theta(2,6,10)$.

    **Every field below is a primitive local incidence or forbidden-configuration property;
    neither `LongFaceAdmissible5` nor any numerical `q2`/`u12` discharging bound is assumed.** -/
structure ThrackleCellularCore extends CellularCore where
  /-- Pure 2-cell embedding incidence: at any corner `i + 1` of a long face `fi` where the
      incoming side `i` and outgoing side `i + 1` face distinct opposite faces, the corner
      vertex has `deg ≥ 3`, hence `cornerWeight2 = 0`. -/
  hCornerTransition : ∀ (fi : Fin numFaces), (sides fi).length ≥ 12 →
    ∀ i, toCellularCore.oppAt fi i ≠ toCellularCore.oppAt fi (i + 1) →
      toCellularCore.cornerWeight2 (toCellularCore.vertAt fi (i + 1)) = 0
  /-- Pure 2-cell embedding incidence: at any corner `i + 1` of a long face `fi` where both
      adjacent sides are pure-long (`len ≥ 12`), the corner has `cornerWeight2 ≤ 1`. -/
  hCornerPureLong : ∀ (fi : Fin numFaces), (sides fi).length ≥ 12 →
    ∀ i, toCellularCore.oppLenAt fi i ≥ 12 → toCellularCore.oppLenAt fi (i + 1) ≥ 12 →
      toCellularCore.cornerWeight2 (toCellularCore.vertAt fi (i + 1)) ≤ 1
  /-- Single-face run-length bound from Filković's `(H16)` (`a + d ≥ 17 + s ⇒ run ≤ a + d - 18`
      and `run ≤ a`) together with certified $\Theta(2,6,10)$ exclusion (`run ≤ 1` for octagons
      on `d = 12`). Stated purely as: no contiguous run of the same short face exceeds its
      maximum allowed run length `M`. -/
  hMaxHexRun : ∀ (fi : Fin numFaces), (sides fi).length ≥ 12 →
    let d := (sides fi).length
    let M := min 6 (d - 12)
    ∀ i, toCellularCore.oppLenAt fi i = 6 →
      ∃ k, k < M ∧ toCellularCore.oppAt fi (i + k) ≠ toCellularCore.oppAt fi (i + k + 1)
  hMaxOctRun : ∀ (fi : Fin numFaces), (sides fi).length ≥ 12 →
    let d := (sides fi).length
    let M := if d = 12 then 1 else min 8 (d - 10)
    ∀ i, toCellularCore.oppLenAt fi i = 8 →
      ∃ k, k < M ∧ toCellularCore.oppAt fi (i + k) ≠ toCellularCore.oppAt fi (i + k + 1)
  hMaxDecRun : ∀ (fi : Fin numFaces), (sides fi).length ≥ 12 →
    let d := (sides fi).length
    let M := min 10 (d - 8)
    ∀ i, toCellularCore.oppLenAt fi i = 10 →
      ∃ k, k < M ∧ toCellularCore.oppAt fi (i + k) ≠ toCellularCore.oppAt fi (i + k + 1)
  /-- Cyclic dumbbell-gap bounds from Filković's `(H16)` along every long facial walk `fi`:
      - `DB(6,6) ≥ 6`: after any hexagon run-end `i`, `oppLen(i + k) ≠ 6` for `1 ≤ k ≤ 6`.
      - `DB(6,8) ≥ 4`: after any hexagon run-end `i`, `oppLen(i + k) ≠ 8` for `1 ≤ k ≤ 4`;
        and after any octagon run-end `i`, `oppLen(i + k) ≠ 6` for `1 ≤ k ≤ 4`.
      - `DB(6,10) ≥ 2`: after any hexagon run-end `i`, `oppLen(i + k) ≠ 10` for `1 ≤ k ≤ 2`;
        and after any decagon run-end `i`, `oppLen(i + k) ≠ 6` for `1 ≤ k ≤ 2`.
      - `DB(8,8) ≥ 2`: after any octagon run-end `i`, `oppLen(i + k) ≠ 8` for `1 ≤ k ≤ 2`. -/
  hGap66 : ∀ (fi : Fin numFaces), (sides fi).length ≥ 12 →
    ∀ i, toCellularCore.oppLenAt fi i = 6 →
      toCellularCore.oppAt fi i ≠ toCellularCore.oppAt fi (i + 1) →
      ∀ k, 1 ≤ k → k ≤ 6 → toCellularCore.oppLenAt fi (i + k) ≠ 6
  hGap68 : ∀ (fi : Fin numFaces), (sides fi).length ≥ 12 →
    ∀ i, toCellularCore.oppLenAt fi i = 6 →
      toCellularCore.oppAt fi i ≠ toCellularCore.oppAt fi (i + 1) →
      ∀ k, 1 ≤ k → k ≤ 4 → toCellularCore.oppLenAt fi (i + k) ≠ 8
  hGap86 : ∀ (fi : Fin numFaces), (sides fi).length ≥ 12 →
    ∀ i, toCellularCore.oppLenAt fi i = 8 →
      toCellularCore.oppAt fi i ≠ toCellularCore.oppAt fi (i + 1) →
      ∀ k, 1 ≤ k → k ≤ 4 → toCellularCore.oppLenAt fi (i + k) ≠ 6
  hGap610 : ∀ (fi : Fin numFaces), (sides fi).length ≥ 12 →
    ∀ i, toCellularCore.oppLenAt fi i = 6 →
      toCellularCore.oppAt fi i ≠ toCellularCore.oppAt fi (i + 1) →
      ∀ k, 1 ≤ k → k ≤ 2 → toCellularCore.oppLenAt fi (i + k) ≠ 10
  hGap106 : ∀ (fi : Fin numFaces), (sides fi).length ≥ 12 →
    ∀ i, toCellularCore.oppLenAt fi i = 10 →
      toCellularCore.oppAt fi i ≠ toCellularCore.oppAt fi (i + 1) →
      ∀ k, 1 ≤ k → k ≤ 2 → toCellularCore.oppLenAt fi (i + k) ≠ 6
  hGap88 : ∀ (fi : Fin numFaces), (sides fi).length ≥ 12 →
    ∀ i, toCellularCore.oppLenAt fi i = 8 →
      toCellularCore.oppAt fi i ≠ toCellularCore.oppAt fi (i + 1) →
      ∀ k, 1 ≤ k → k ≤ 2 → toCellularCore.oppLenAt fi (i + k) ≠ 8

namespace ThrackleCellularCore

/-! ### Part 4: Universal Corner-Weight Incidence Formula -/

/-- **Theorem 1 (Universal Corner-Weight Formula from Pure Cellular Incidence)**:
    For every long face `fi` of a `ThrackleCellularCore`,
    `faceQ2 fi ≤ 2 * (h + o + t - (r6 + r8 + r10)) + (p - r_sl)`. -/
theorem faceQ2_universal_bound (T : ThrackleCellularCore)
    (fi : Fin T.numFaces) (hL : (T.sides fi).length ≥ 12) :
    let C := T.toCellularCore
    let h := C.faceHexSides fi
    let o := C.faceOctSides fi
    let t := C.faceDecSides fi
    let p := C.facePureLongSides fi
    let rShort := C.faceHexRuns fi + C.faceOctRuns fi + C.faceDecRuns fi
    let rSL := C.faceShortToLong fi
    C.faceQ2 fi + 2 * rShort + rSL ≤ 2 * (h + o + t) + p := by
  intro C h o t p rShort rSL
  let d := (C.sides fi).length
  have hLC : d ≥ 12 := hL
  have hd : d > 0 := by omega
  -- Shift faceQ2 by +1 so index i evaluates cornerWeight2(vertAt fi (i + 1))
  have hQShift : C.faceQ2 fi =
      sumRange d (fun i => C.cornerWeight2 (C.vertAt fi (i + 1))) := by
    rw [C.faceQ2_eq_sumRange]
    have hPer : ∀ i, C.cornerWeight2 (C.vertAt fi (i % d)) = C.cornerWeight2 (C.vertAt fi i) := by
      intro i; rw [C.vertAt_mod]
    have hS := sumRange_shift d 1 hd (fun i => C.cornerWeight2 (C.vertAt fi i)) hPer
    have hCon : sumRange d (fun i => C.cornerWeight2 (C.vertAt fi ((i + 1) % d))) =
        sumRange d (fun i => C.cornerWeight2 (C.vertAt fi (i + 1))) := by
      apply sumRange_congr; intro i _; rw [C.vertAt_mod]
    rw [← hCon, hS]
  -- Pointwise bound at every i < d:
  -- cornerWeight2(v_{i+1}) + 2 * 1_{shortRunStart(i+1)} + 1_{shortToLong(i)}
  --   ≤ 2 * 1_{oppLen(i+1) ≤ 10} + 1_{oppLen(i+1) ≥ 12}
  have hPoint : ∀ i, i < d →
      C.cornerWeight2 (C.vertAt fi (i + 1)) +
      2 * (if (decide (C.oppLenAt fi (i + 1) ≤ 10) && (C.oppAt fi i != C.oppAt fi (i + 1))) then 1 else 0) +
      (if (decide (C.oppLenAt fi i ≤ 10) && decide (C.oppLenAt fi (i + 1) ≥ 12)) then 1 else 0) ≤
      2 * (if decide (C.oppLenAt fi (i + 1) ≤ 10) then 1 else 0) +
      (if decide (C.oppLenAt fi (i + 1) ≥ 12) then 1 else 0) := by
    intro i _
    have hEvenNext := C.hFaceEvenGe6 (C.oppAt fi (i + 1))
    have hEvenCur := C.hFaceEvenGe6 (C.oppAt fi i)
    have hW2 : C.cornerWeight2 (C.vertAt fi (i + 1)) ≤ 2 := by
      unfold CellularCore.cornerWeight2
      split
      · split <;> omega
      · omega
    by_cases hNextShort : C.oppLenAt fi (i + 1) ≤ 10
    · have hNextNotLong : ¬ (C.oppLenAt fi (i + 1) ≥ 12) := by omega
      by_cases hSame : C.oppAt fi i = C.oppAt fi (i + 1)
      · have hNe : (C.oppAt fi i != C.oppAt fi (i + 1)) = false := by simp [hSame]
        simp [hNextShort, hNextNotLong, hNe]
        omega
      · have hZero := T.hCornerTransition fi hL i hSame
        have hNe : (C.oppAt fi i != C.oppAt fi (i + 1)) = true := bne_iff_ne.mpr hSame
        simp [hNextShort, hNextNotLong, hNe]; exact hZero
    · have hNextLong : C.oppLenAt fi (i + 1) ≥ 12 := by
        unfold CellularCore.oppLenAt at hNextShort ⊢; omega
      by_cases hCurShort : C.oppLenAt fi i ≤ 10
      · have hDiff : C.oppAt fi i ≠ C.oppAt fi (i + 1) := by
          intro hEq
          have hLen : C.oppLenAt fi i = C.oppLenAt fi (i + 1) := by
            unfold CellularCore.oppLenAt; rw [hEq]
          omega
        have hZero := T.hCornerTransition fi hL i hDiff
        simp [hNextShort, hNextLong, hCurShort]; exact hZero
      · have hCurLong : C.oppLenAt fi i ≥ 12 := by
          unfold CellularCore.oppLenAt at hCurShort ⊢; omega
        have hLe1 := T.hCornerPureLong fi hL i hCurLong hNextLong
        simp [hNextShort, hNextLong, hCurShort]
        omega
  have hSum := sumRange_le d _ _ hPoint
  rw [sumRange_add, sumRange_add, sumRange_mul_left, sumRange_add, sumRange_mul_left] at hSum
  rw [← hQShift] at hSum
  -- Identify the shifted sums:
  have hStarts : sumRange d (fun i => if (decide (C.oppLenAt fi (i + 1) ≤ 10) && (C.oppAt fi i != C.oppAt fi (i + 1))) then 1 else 0) = rShort :=
    C.shortRunStarts_eq_ends fi
  have hShortTot : sumRange d (fun i => if decide (C.oppLenAt fi (i + 1) ≤ 10) then 1 else 0) = h + o + t := by
    have hPer : ∀ i, (if decide (C.oppLenAt fi (i % d) ≤ 10) then 1 else 0) =
        (if decide (C.oppLenAt fi i ≤ 10) then 1 else 0) := by
      intro i; rw [C.oppLenAt_mod]
    have hS := sumRange_shift d 1 hd (fun i => if decide (C.oppLenAt fi i ≤ 10) then 1 else 0) hPer
    have hCon : sumRange d (fun i => if decide (C.oppLenAt fi ((i + 1) % d) ≤ 10) then 1 else 0) =
        sumRange d (fun i => if decide (C.oppLenAt fi (i + 1) ≤ 10) then 1 else 0) := by
      apply sumRange_congr; intro i _; rw [C.oppLenAt_mod]
    rw [← hCon, hS]
    have hPart := C.face_sides_partition fi
    have hComp : sumRange d (fun i => if decide (C.oppLenAt fi i ≤ 10) then 1 else 0) + p = d := by
      unfold p CellularCore.facePureLongSides countRange
      rw [← sumRange_add]
      have hOne : ∀ i, i < d →
          (if decide (C.oppLenAt fi i ≤ 10) then 1 else 0) +
          (if decide (C.oppLenAt fi i ≥ 12) then 1 else 0) = 1 := by
        intro i _
        have hEven := C.hFaceEvenGe6 (C.oppAt fi i)
        unfold CellularCore.oppLenAt
        by_cases h10 : (C.sides (C.oppAt fi i)).length ≤ 10
        · have hNot12 : ¬ ((C.sides (C.oppAt fi i)).length ≥ 12) := by omega
          simp [h10, hNot12]
        · have h12 : (C.sides (C.oppAt fi i)).length ≥ 12 := by omega
          simp [h10, h12]
      rw [sumRange_congr _ _ (fun _ => 1) hOne, sumRange_const]; omega
    dsimp only [h, o, t, p, d] at hPart hComp ⊢; omega
  have hLongTot : sumRange d (fun i => if decide (C.oppLenAt fi (i + 1) ≥ 12) then 1 else 0) = p := by
    have hPer : ∀ i, (if decide (C.oppLenAt fi (i % d) ≥ 12) then 1 else 0) =
        (if decide (C.oppLenAt fi i ≥ 12) then 1 else 0) := by
      intro i; rw [C.oppLenAt_mod]
    have hS := sumRange_shift d 1 hd (fun i => if decide (C.oppLenAt fi i ≥ 12) then 1 else 0) hPer
    have hCon : sumRange d (fun i => if decide (C.oppLenAt fi ((i + 1) % d) ≥ 12) then 1 else 0) =
        sumRange d (fun i => if decide (C.oppLenAt fi (i + 1) ≥ 12) then 1 else 0) := by
      apply sumRange_congr; intro i _; rw [C.oppLenAt_mod]
    rw [← hCon, hS]
    rfl
  rw [hStarts, hShortTot, hLongTot] at hSum
  exact hSum

/-- If a face has at least one short side and at least one pure-long side, then `r_sl ≥ 1`. -/
theorem faceShortToLong_ge_one (T : ThrackleCellularCore)
    (fi : Fin T.numFaces) (hL : (T.sides fi).length ≥ 12)
    (hShort : T.toCellularCore.faceHexSides fi + T.toCellularCore.faceOctSides fi + T.toCellularCore.faceDecSides fi > 0)
    (hLong : T.toCellularCore.facePureLongSides fi > 0) :
    T.toCellularCore.faceShortToLong fi ≥ 1 := by
  let C := T.toCellularCore
  let d := (C.sides fi).length
  have hLC : d ≥ 12 := hL
  have hd : d > 0 := by omega
  have hPart := C.face_sides_partition fi
  have hShortC : C.faceHexSides fi + C.faceOctSides fi + C.faceDecSides fi > 0 := hShort
  have hLongC : C.facePureLongSides fi > 0 := hLong
  -- Find a short side s and a long side l
  have hExShort : ∃ s, s < d ∧ C.oppLenAt fi s ≤ 10 := by
    have hCnt : countRange d (fun i => decide (C.oppLenAt fi i ≤ 10)) > 0 := by
      have hComp : countRange d (fun i => decide (C.oppLenAt fi i ≤ 10)) + C.facePureLongSides fi = d := by
        unfold CellularCore.facePureLongSides countRange
        rw [← sumRange_add]
        have hOne : ∀ i, i < d →
            (if decide (C.oppLenAt fi i ≤ 10) then 1 else 0) +
            (if decide (C.oppLenAt fi i ≥ 12) then 1 else 0) = 1 := by
          intro i _
          have hEven := C.hFaceEvenGe6 (C.oppAt fi i)
          unfold CellularCore.oppLenAt
          by_cases h10 : (C.sides (C.oppAt fi i)).length ≤ 10
          · have : ¬ ((C.sides (C.oppAt fi i)).length ≥ 12) := by omega
            simp [h10, this]
          · have : (C.sides (C.oppAt fi i)).length ≥ 12 := by omega
            simp [h10, this]
        rw [sumRange_congr _ _ (fun _ => 1) hOne, sumRange_const]; omega
      omega
    obtain ⟨s, hs, hps⟩ := exists_of_countRange_pos d _ hCnt
    exact ⟨s, hs, of_decide_eq_true hps⟩
  obtain ⟨l, hl, hpl⟩ := exists_of_countRange_pos d (fun i => decide (C.oppLenAt fi i ≥ 12)) hLongC
  have hl12 : C.oppLenAt fi l ≥ 12 := of_decide_eq_true hpl
  obtain ⟨s, hs, hs10⟩ := hExShort
  -- Walk forward from s up to d steps to find first k where oppLen(s + k) <= 10 and oppLen(s + k + 1) >= 12
  have hWalk : ∀ m, C.oppLenAt fi (s + m) ≥ 12 →
      ∃ k, k < m ∧ C.oppLenAt fi (s + k) ≤ 10 ∧ C.oppLenAt fi (s + k + 1) ≥ 12 := by
    intro m hm
    induction m with
    | zero => simp at hm; omega
    | succ r ih =>
      by_cases hr10 : C.oppLenAt fi (s + r) ≤ 10
      · exact ⟨r, by omega, hr10, hm⟩
      · have hr12 : C.oppLenAt fi (s + r) ≥ 12 := by
          have := C.hFaceEvenGe6 (C.oppAt fi (s + r))
          unfold CellularCore.oppLenAt at hr10 ⊢; omega
        obtain ⟨k, hk, h1, h2⟩ := ih hr12
        exact ⟨k, by omega, h1, h2⟩
  have hDist : C.oppLenAt fi (s + ((l + d - s) % d)) ≥ 12 := by
    have hMod : (s + (l + d - s) % d) % d = l := by
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      have : s + (l + d - s) = l + d := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hl]
    rw [← C.oppLenAt_mod fi, hMod]
    exact hl12
  obtain ⟨k, _, h1, h2⟩ := hWalk ((l + d - s) % d) hDist
  have hWit : ((s + k) % d) < d := Nat.mod_lt _ hd
  apply countRange_pos_of_witness d ((s + k) % d) _ hWit
  have h1' : C.oppLenAt fi ((s + k) % d) ≤ 10 := by rw [C.oppLenAt_mod]; exact h1
  have h2' : C.oppLenAt fi ((s + k) % d + 1) ≥ 12 := by
    rw [← C.oppLenAt_mod fi ((s + k) % d + 1), Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, C.oppLenAt_mod]
    exact h2
  simp only [Bool.and_eq_true, decide_eq_true_eq]; exact ⟨h1', h2'⟩

/-! ### Part 5: Cyclic Run-Length & Gap-Packing Theorems Derived from `(H16)` + $\Theta(2,6,10)$ -/

/-- Generic cyclic run-length bound: if every `a`-side (`a ∈ {6, 8, 10}`) has a face-change
    within `M` steps, and not all sides are the same `a`-face (guaranteed when `d > M` and
    `M` is the max run length), then `count(oppLen = a) ≤ M * count(oppLen = a ∧ opp ≠ next)`. -/
private theorem cyclic_sides_le_mul_runs (T : ThrackleCellularCore)
    (fi : Fin T.numFaces) (hL : (T.sides fi).length ≥ 12)
    (a M : Nat)
    (hMax : ∀ i, T.toCellularCore.oppLenAt fi i = a →
      ∃ k, k < M ∧ T.toCellularCore.oppAt fi (i + k) ≠ T.toCellularCore.oppAt fi (i + k + 1)) :
    countRange (T.sides fi).length (fun i => T.toCellularCore.oppLenAt fi i == a) ≤
    M * countRange (T.sides fi).length (fun i =>
      (T.toCellularCore.oppLenAt fi i == a) &&
      (T.toCellularCore.oppAt fi i != T.toCellularCore.oppAt fi (i + 1))) := by
  let C := T.toCellularCore
  let d := (C.sides fi).length
  have hLC : d ≥ 12 := hL
  have hd : d > 0 := by omega
  change countRange d (fun i => C.oppLenAt fi i == a) ≤ M * countRange d (fun i => (C.oppLenAt fi i == a) && (C.oppAt fi i != C.oppAt fi (i + 1)))
  by_cases hZero : countRange d (fun i => C.oppLenAt fi i == a) = 0
  · omega
  · obtain ⟨i0, hi0, ha0⟩ := exists_of_countRange_pos d (fun i => C.oppLenAt fi i == a) (by omega)
    obtain ⟨k0, _, hDiff0⟩ := hMax i0 (beq_iff_eq.mp ha0)
    -- Rotate by s = i0 + k0 + 1 so that at index d - 1 we have oppAt(s + d - 1) ≠ oppAt(s + d)!
    let s := i0 + k0 + 1
    -- Actually, notice that for `a`-runs, two different `a`-faces could be adjacent (for a = 10)!
    -- So we prove directly by linear induction on `0..d-1` starting at `s` where `oppAt(s-1) ≠ oppAt(s)`!
    have hShift1 : countRange d (fun i => C.oppLenAt fi i == a) =
        countRange d (fun i => C.oppLenAt fi (i + s) == a) := by
      unfold countRange
      have hPer : ∀ i, (if (C.oppLenAt fi (i % d) == a) then 1 else 0) =
          (if (C.oppLenAt fi i == a) then 1 else 0) := by intro i; rw [C.oppLenAt_mod]
      have hS := sumRange_shift d s hd (fun i => if (C.oppLenAt fi i == a) then 1 else 0) hPer
      have hCon : sumRange d (fun i => if (C.oppLenAt fi ((i + s) % d) == a) then 1 else 0) =
          sumRange d (fun i => if (C.oppLenAt fi (i + s) == a) then 1 else 0) := by
        apply sumRange_congr; intro i _; rw [C.oppLenAt_mod]
      rw [← hS, hCon]
    have hShift2 : countRange d (fun i => (C.oppLenAt fi i == a) && (C.oppAt fi i != C.oppAt fi (i + 1))) =
        countRange d (fun i => (C.oppLenAt fi (i + s) == a) && (C.oppAt fi (i + s) != C.oppAt fi (i + s + 1))) := by
      unfold countRange
      have hPer : ∀ i, (if ((C.oppLenAt fi (i % d) == a) && (C.oppAt fi (i % d) != C.oppAt fi (i % d + 1))) then 1 else 0) =
          (if ((C.oppLenAt fi i == a) && (C.oppAt fi i != C.oppAt fi (i + 1))) then 1 else 0) := by
        intro i
        rw [C.oppLenAt_mod, C.oppAt_mod]
        have h1 : C.oppAt fi (i % d + 1) = C.oppAt fi (i + 1) := by
          rw [← C.oppAt_mod fi (i % d + 1), Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, C.oppAt_mod]
        rw [h1]
      have hS := sumRange_shift d s hd (fun i => if ((C.oppLenAt fi i == a) && (C.oppAt fi i != C.oppAt fi (i + 1))) then 1 else 0) hPer
      have hCon : sumRange d (fun i => if ((C.oppLenAt fi ((i + s) % d) == a) && (C.oppAt fi ((i + s) % d) != C.oppAt fi ((i + s) % d + 1))) then 1 else 0) =
          sumRange d (fun i => if ((C.oppLenAt fi (i + s) == a) && (C.oppAt fi (i + s) != C.oppAt fi (i + s + 1))) then 1 else 0) := by
        apply sumRange_congr; intro i _
        rw [C.oppLenAt_mod, C.oppAt_mod]
        have h1 : C.oppAt fi ((i + s) % d + 1) = C.oppAt fi (i + s + 1) := by
          rw [← C.oppAt_mod fi ((i + s) % d + 1), Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, C.oppAt_mod]
        rw [h1]
      rw [← hS, hCon]
    rw [hShift1, hShift2]
    -- At m = d, oppAt(d - 1 + s) ≠ oppAt(d + s) because d - 1 + s ≡ i0 + k0 (mod d) and d + s ≡ i0 + k0 + 1 (mod d)
    have hEndDiff : C.oppAt fi (d - 1 + s) ≠ C.oppAt fi (d + s) := by
      have h1 : (d - 1 + s) % d = (i0 + k0) % d := by
        have : d - 1 + s = (i0 + k0) + d := by omega
        rw [this, Nat.add_mod_right]
      have h2 : (d + s) % d = (i0 + k0 + 1) % d := by
        have : d + s = (i0 + k0 + 1) + d := by omega
        rw [this, Nat.add_mod_right]
      rw [← C.oppAt_mod fi (d - 1 + s), ← C.oppAt_mod fi (d + s), h1, h2, C.oppAt_mod, C.oppAt_mod]
      exact hDiff0
    -- Linear induction tracking current same-face `a`-run length `c`
    suffices hLin : ∀ m, m ≤ d →
        ∃ c, c ≤ M ∧
          (c > 0 → c ≤ m) ∧
          (∀ j, j < c → C.oppLenAt fi (m - 1 - j + s) = a ∧ C.oppAt fi (m - 1 - j + s) = C.oppAt fi (m - 1 + s)) ∧
          countRange m (fun i => C.oppLenAt fi (i + s) == a) ≤
          M * countRange m (fun i => (C.oppLenAt fi (i + s) == a) && (C.oppAt fi (i + s) != C.oppAt fi (i + s + 1))) + c ∧
          (m > 0 → C.oppAt fi (m - 1 + s) ≠ C.oppAt fi (m + s) → c = 0) by
      obtain ⟨c, _, _, _, hCnt, hZ⟩ := hLin d (Nat.le_refl d)
      have hc0 := hZ hd hEndDiff
      omega
    intro m hm
    induction m with
    | zero =>
      refine ⟨0, Nat.zero_le M, by omega, fun j hj => by omega, by simp [countRange, sumRange], fun h => by omega⟩
    | succ k ih =>
      obtain ⟨c, hcM, hcLe, hTrail, hCnt, hZ⟩ := ih (by omega)
      unfold countRange at hCnt ⊢
      dsimp only at hCnt
      simp only [sumRange]
      by_cases hka : C.oppLenAt fi (k + s) = a
      · -- Check if continuing previous run or starting fresh
        by_cases hSamePrev : k > 0 ∧ C.oppAt fi (k - 1 + s) = C.oppAt fi (k + s)
        · -- Continuing same-face run of length c + 1; prove c < M via hMax at (k - c + s)
          have hcLtM : c < M := by
            apply Classical.byContradiction; intro hGe
            have hcEq : c = M := by omega
            by_cases hM0 : M = 0
            · obtain ⟨r, hr, _⟩ := hMax (k + s) hka; omega
            · have hcPos : c > 0 := by omega
              have hcLek : c ≤ k := hcLe hcPos
              have hStart := hTrail (c - 1) (by omega)
              have hIdx : k - 1 - (c - 1) + s = k - c + s := by omega
              rw [hIdx] at hStart
              obtain ⟨r, hrM, hDiff⟩ := hMax (k - c + s) hStart.1
              have hA1 : C.oppAt fi (k - c + s + r) = C.oppAt fi (k - 1 + s) := by
                have := (hTrail (c - 1 - r) (by omega)).2
                have hI : k - 1 - (c - 1 - r) + s = k - c + s + r := by omega
                rw [hI] at this; exact this
              have hA2 : C.oppAt fi (k - c + s + r + 1) = C.oppAt fi (k - 1 + s) := by
                by_cases hEndR : r + 1 = c
                · have hI : k - c + s + r + 1 = k + s := by omega
                  rw [hI]; exact hSamePrev.2.symm
                · have := (hTrail (c - 1 - (r + 1)) (by omega)).2
                  have hI : k - 1 - (c - 1 - (r + 1)) + s = k - c + s + r + 1 := by omega
                  rw [hI] at this; exact this
              exact hDiff (hA1.trans hA2.symm)
          by_cases hNextDiff : C.oppAt fi (k + s) ≠ C.oppAt fi (k + s + 1)
          · refine ⟨0, Nat.zero_le M, by omega, fun j hj => by omega, ?_, fun _ _ => rfl⟩
            have hBeq : (C.oppLenAt fi (k + s) == a) = true := beq_iff_eq.mpr hka
            have hBne : (C.oppAt fi (k + s) != C.oppAt fi (k + s + 1)) = true := bne_iff_ne.mpr hNextDiff
            simp only [hBeq, hBne, Bool.and_true, ite_true, Nat.mul_add, Nat.mul_one]; omega
          · have hNextDiff : C.oppAt fi (k + s) = C.oppAt fi (k + s + 1) := Classical.not_not.mp hNextDiff
            refine ⟨c + 1, by omega, ?_, ?_, ?_, ?_⟩
            · intro _; by_cases hc0 : c = 0
              · omega
              · have := hcLe (by omega); omega
            · intro j hj
              by_cases hj0 : j = 0
              · rw [hj0]; simp [hka]
              · have hT := hTrail (j - 1) (by omega)
                have hI : k + 1 - 1 - j + s = k - 1 - (j - 1) + s := by omega
                have hI2 : k + 1 - 1 + s = k + s := by omega
                rw [hI, hI2]
                exact ⟨hT.1, hT.2.trans hSamePrev.2⟩
            · have hBeq : (C.oppLenAt fi (k + s) == a) = true := beq_iff_eq.mpr hka
              have hBne : (C.oppAt fi (k + s) != C.oppAt fi (k + s + 1)) = false := by simp [hNextDiff]
              simp only [hBeq, hBne, Bool.and_false, Bool.false_eq_true, ite_true, ite_false, Nat.add_zero]; omega
            · intro _ hNe; have hI : k + 1 - 1 + s = k + s := by omega
              have hI2 : k + 1 + s = k + s + 1 := by omega
              rw [hI, hI2] at hNe; exact absurd hNextDiff hNe
        · -- Starting a brand new run at k (so previous c MUST be 0!)
          have hc0 : c = 0 := by
            by_cases hk0 : k = 0
            · by_cases hcp : c = 0
              · exact hcp
              · have := hcLe (by omega); omega
            · have hDiffPrev : C.oppAt fi (k - 1 + s) ≠ C.oppAt fi (k + s) := by
                intro hEq; exact hSamePrev ⟨by omega, hEq⟩
              exact hZ (by omega) hDiffPrev
          have hMpos : M ≥ 1 := by
            obtain ⟨r, hr, _⟩ := hMax (k + s) hka; omega
          by_cases hNextDiff : C.oppAt fi (k + s) ≠ C.oppAt fi (k + s + 1)
          · refine ⟨0, Nat.zero_le M, by omega, fun j hj => by omega, ?_, fun _ _ => rfl⟩
            have hBeq : (C.oppLenAt fi (k + s) == a) = true := beq_iff_eq.mpr hka
            have hBne : (C.oppAt fi (k + s) != C.oppAt fi (k + s + 1)) = true := bne_iff_ne.mpr hNextDiff
            simp only [hBeq, hBne, Bool.and_true, ite_true, Nat.mul_add, Nat.mul_one]; omega
          · have hNextDiff : C.oppAt fi (k + s) = C.oppAt fi (k + s + 1) := Classical.not_not.mp hNextDiff
            refine ⟨1, hMpos, fun _ => by omega, ?_, ?_, ?_⟩
            · intro j hj
              have hj0 : j = 0 := by omega
              rw [hj0]; simp [hka]
            · have hBeq : (C.oppLenAt fi (k + s) == a) = true := beq_iff_eq.mpr hka
              have hBne : (C.oppAt fi (k + s) != C.oppAt fi (k + s + 1)) = false := by simp [hNextDiff]
              simp only [hBeq, hBne, Bool.and_false, Bool.false_eq_true, ite_true, ite_false, Nat.add_zero]; omega
            · intro _ hNe; have hI : k + 1 - 1 + s = k + s := by omega
              have hI2 : k + 1 + s = k + s + 1 := by omega
              rw [hI, hI2] at hNe; exact absurd hNextDiff hNe
      · -- oppLen(k + s) ≠ a: previous c MUST be 0!
        have hc0 : c = 0 := by
          by_cases hk0 : k = 0
          · by_cases hcp : c = 0
            · exact hcp
            · have := hcLe (by omega); omega
          · by_cases hcp : c = 0
            · exact hcp
            · have hT := (hTrail 0 (by omega)).1
              have hI0 : k - 1 - 0 + s = k - 1 + s := by omega
              rw [hI0] at hT
              have hDiffPrev : C.oppAt fi (k - 1 + s) ≠ C.oppAt fi (k + s) := by
                intro hEq
                have hLen : C.oppLenAt fi (k - 1 + s) = C.oppLenAt fi (k + s) := by
                  unfold CellularCore.oppLenAt; rw [hEq]
                omega
              exact hZ (by omega) hDiffPrev
        refine ⟨0, Nat.zero_le M, by omega, fun j hj => by omega, ?_, fun _ _ => rfl⟩
        have hBeq : (C.oppLenAt fi (k + s) == a) = false := beq_false_of_ne hka
        simp only [hBeq, Bool.false_and, Bool.false_eq_true, ite_false, Nat.add_zero]; omega

theorem hex_sides_le_mul_runs (T : ThrackleCellularCore)
    (fi : Fin T.numFaces) (hL : (T.sides fi).length ≥ 12) :
    T.toCellularCore.faceHexSides fi ≤
    min 6 ((T.sides fi).length - 12) * T.toCellularCore.faceHexRuns fi := by
  rw [T.toCellularCore.faceHexSides_eq_countRange]
  exact T.cyclic_sides_le_mul_runs fi hL 6 (min 6 ((T.sides fi).length - 12)) (T.hMaxHexRun fi hL)

theorem oct_sides_le_mul_runs (T : ThrackleCellularCore)
    (fi : Fin T.numFaces) (hL : (T.sides fi).length ≥ 12) :
    T.toCellularCore.faceOctSides fi ≤
    (if (T.sides fi).length = 12 then 1 else min 8 ((T.sides fi).length - 10)) *
    T.toCellularCore.faceOctRuns fi := by
  rw [T.toCellularCore.faceOctSides_eq_countRange]
  exact T.cyclic_sides_le_mul_runs fi hL 8 _ (T.hMaxOctRun fi hL)

theorem dec_sides_le_mul_runs (T : ThrackleCellularCore)
    (fi : Fin T.numFaces) (hL : (T.sides fi).length ≥ 12) :
    T.toCellularCore.faceDecSides fi ≤
    min 10 ((T.sides fi).length - 8) * T.toCellularCore.faceDecRuns fi := by
  exact T.cyclic_sides_le_mul_runs fi hL 10 _ (T.hMaxDecRun fi hL)

/-- On `d = 12`, `faceOctRuns = faceOctSides` (since every octagon shares at most 1 side). -/
theorem oct_runs_eq_sides_d12 (T : ThrackleCellularCore)
    (fi : Fin T.numFaces) (hd12 : (T.sides fi).length = 12) :
    T.toCellularCore.faceOctRuns fi = T.toCellularCore.faceOctSides fi := by
  have hLe1 : T.toCellularCore.faceOctSides fi ≤ T.toCellularCore.faceOctRuns fi := by
    have h := T.oct_sides_le_mul_runs fi (by omega)
    simp [hd12] at h
    exact h
  have hLe2 : T.toCellularCore.faceOctRuns fi ≤ T.toCellularCore.faceOctSides fi := by
    rw [T.toCellularCore.faceOctSides_eq_countRange]
    apply countRange_le
    intro i _ h
    simp only [Bool.and_eq_true] at h
    exact h.1
  omega

/-- Generic cyclic gap-packing theorem: if every `a`-run-end `i` is followed by `G` sides with
    `oppLen ≠ a`, then whenever `r_a ≥ 2` (or `r_a ≥ 1` with `d > G`),
    `count(oppLen = a) + G * r_a ≤ d` (when `r_a ≥ 1`, actually if `r_a = 1` and `d ≥ G + 1` it
    ALSO holds because `a`-run-end has `G` non-`a` sides after it!). -/
private theorem cyclic_gap_packing (T : ThrackleCellularCore)
    (fi : Fin T.numFaces) (hL : (T.sides fi).length ≥ 12)
    (a G : Nat)
    (hGap : ∀ i, T.toCellularCore.oppLenAt fi i = a →
      T.toCellularCore.oppAt fi i ≠ T.toCellularCore.oppAt fi (i + 1) →
      ∀ k, 1 ≤ k → k ≤ G → T.toCellularCore.oppLenAt fi (i + k) ≠ a)
    (_hGapSmall : G < (T.sides fi).length) :
    countRange (T.sides fi).length (fun i => T.toCellularCore.oppLenAt fi i == a) +
    G * countRange (T.sides fi).length (fun i =>
      (T.toCellularCore.oppLenAt fi i == a) &&
      (T.toCellularCore.oppAt fi i != T.toCellularCore.oppAt fi (i + 1))) ≤
    (T.sides fi).length := by
  let C := T.toCellularCore
  let d := (C.sides fi).length
  have hLC : d ≥ 12 := hL
  have hd : d > 0 := by omega
  change countRange d (fun i => C.oppLenAt fi i == a) + G * countRange d (fun i => (C.oppLenAt fi i == a) && (C.oppAt fi i != C.oppAt fi (i + 1))) ≤ d
  by_cases hG0 : G = 0
  · rw [hG0]; simp only [Nat.zero_mul, Nat.add_zero]
    unfold countRange
    have := sumRange_le d (fun i => if (C.oppLenAt fi i == a) then 1 else 0) (fun _ => 1)
      (fun i _ => by split <;> omega)
    rw [sumRange_const, Nat.mul_one] at this; exact this
  · by_cases hRun0 : countRange d (fun i => (C.oppLenAt fi i == a) && (C.oppAt fi i != C.oppAt fi (i + 1))) = 0
    · rw [hRun0]; simp only [Nat.mul_zero, Nat.add_zero]
      unfold countRange
      have := sumRange_le d (fun i => if (C.oppLenAt fi i == a) then 1 else 0) (fun _ => 1)
        (fun i _ => by split <;> omega)
      rw [sumRange_const, Nat.mul_one] at this; exact this
    · -- There is at least one run-end `i0`! Rotate by `s = i0 + G + 1`?
      -- Even simpler: rotate by `s = i0 + 1`, so position `0..G-1` are `oppLen ≠ a`,
      -- and position `d - 1` is `i0` (an `a`-run-end)!
      -- Wait: if position `d - 1` is a run-end, its `G` gaps are at `0..G-1` (wrapped)!
      -- Instead rotate by `s = i0 + G + 1`? No, rotate by `s = i0 + 1` and shift `d - 1` to `i0`:
      -- Wait: if we rotate so that `i0` is at position `d - 1 - G`!
      -- No: `i0` is a run-end, so `i0 + 1 .. i0 + G` are ALL `oppLen ≠ a`!
      -- Therefore if we put `s = i0 + G + 1` (i.e. `i0 + G` is at index `d - 1`), then:
      --   index `d - 1 - G` is `i0` (a run-end),
      --   indices `d - G, ..., d - 1` are ALL `oppLen ≠ a`!
      --   So NO run-end can occur in `d - G .. d - 1`!
      --   Hence EVERY run-end `j < d` satisfies `j + G < d`!!
      obtain ⟨i0, hi0, hEnd0⟩ := exists_of_countRange_pos d (fun i => (C.oppLenAt fi i == a) && (C.oppAt fi i != C.oppAt fi (i + 1))) (by omega)
      simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at hEnd0
      let s := i0 + G + 1
      let A : Nat → Bool := fun i => C.oppLenAt fi (i + s) == a
      -- Show `oppLen(i+s) = a ∧ opp(i+s) ≠ opp(i+s+1)` is equivalent to `A i && !A (i+1)`!
      have hRunEq : ∀ i,
          ((C.oppLenAt fi (i + s) == a) && (C.oppAt fi (i + s) != C.oppAt fi (i + s + 1))) =
          (A i && !A (i + 1)) := by
        intro i
        by_cases ha : C.oppLenAt fi (i + s) = a
        · by_cases hDiff : C.oppAt fi (i + s) = C.oppAt fi (i + s + 1)
          · have hLen : C.oppLenAt fi (i + 1 + s) = a := by
              have hI : i + 1 + s = i + s + 1 := by omega
              rw [hI]; unfold CellularCore.oppLenAt at ha ⊢; rw [← hDiff]; exact ha
            simp [A, ha, hDiff, hLen]
          · have hNotA := hGap (i + s) ha hDiff 1 (by omega) (by omega)
            have hBeq : (C.oppLenAt fi (i + 1 + s) == a) = false := by
              have hI : i + 1 + s = i + s + 1 := by omega
              rw [hI]; exact beq_false_of_ne hNotA
            have hBne : (C.oppAt fi (i + s) != C.oppAt fi (i + s + 1)) = true := bne_iff_ne.mpr hDiff
            simp [A, ha, hBne, hBeq]
        · have hBeq : (C.oppLenAt fi (i + s) == a) = false := beq_false_of_ne ha
          simp [A, hBeq]
      -- Shift both counts by s
      have hShiftA : countRange d (fun i => C.oppLenAt fi i == a) = countRange d A := by
        unfold countRange
        have hPer : ∀ i, (if (C.oppLenAt fi (i % d) == a) then 1 else 0) =
            (if (C.oppLenAt fi i == a) then 1 else 0) := by intro i; rw [C.oppLenAt_mod]
        have hS := sumRange_shift d s hd (fun i => if (C.oppLenAt fi i == a) then 1 else 0) hPer
        have hCon : sumRange d (fun i => if (C.oppLenAt fi ((i + s) % d) == a) then 1 else 0) =
            sumRange d (fun i => if A i then 1 else 0) := by
          apply sumRange_congr; intro i _; dsimp only [A]; rw [C.oppLenAt_mod]
        rw [← hS, hCon]
      have hShiftR : countRange d (fun i => (C.oppLenAt fi i == a) && (C.oppAt fi i != C.oppAt fi (i + 1))) =
          countRange d (fun i => A i && !A (i + 1)) := by
        unfold countRange
        have hPer : ∀ i, (if ((C.oppLenAt fi (i % d) == a) && (C.oppAt fi (i % d) != C.oppAt fi (i % d + 1))) then 1 else 0) =
            (if ((C.oppLenAt fi i == a) && (C.oppAt fi i != C.oppAt fi (i + 1))) then 1 else 0) := by
          intro i
          rw [C.oppLenAt_mod, C.oppAt_mod]
          have h1 : C.oppAt fi (i % d + 1) = C.oppAt fi (i + 1) := by
            rw [← C.oppAt_mod fi (i % d + 1), Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, C.oppAt_mod]
          rw [h1]
        have hS := sumRange_shift d s hd (fun i => if ((C.oppLenAt fi i == a) && (C.oppAt fi i != C.oppAt fi (i + 1))) then 1 else 0) hPer
        have hCon : sumRange d (fun i => if ((C.oppLenAt fi ((i + s) % d) == a) && (C.oppAt fi ((i + s) % d) != C.oppAt fi ((i + s) % d + 1))) then 1 else 0) =
            sumRange d (fun i => if (A i && !A (i + 1)) then 1 else 0) := by
          apply sumRange_congr; intro i _
          rw [C.oppLenAt_mod, C.oppAt_mod]
          have h1 : C.oppAt fi ((i + s) % d + 1) = C.oppAt fi (i + s + 1) := by
            rw [← C.oppAt_mod fi ((i + s) % d + 1), Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, C.oppAt_mod]
          rw [h1, hRunEq]
        rw [← hS, hCon]
      rw [hShiftA, hShiftR]
      apply linear_gap_packing d G A
      intro j hj hAj hAj1
      -- First show j < d - G (since d - G .. d - 1 all have A = false!)
      have hTailFalse : ∀ r, d - G ≤ r → r < d → A r = false := by
        intro r hr1 hr2
        have hk : 1 ≤ r + G + 1 - d ∧ r + G + 1 - d ≤ G := by omega
        have hNotA := hGap i0 hEnd0.1 hEnd0.2 (r + G + 1 - d) hk.1 hk.2
        have hMod : (r + s) % d = (i0 + (r + G + 1 - d)) % d := by
          have : r + s = i0 + (r + G + 1 - d) + d := by omega
          rw [this, Nat.add_mod_right]
        have hEqL : C.oppLenAt fi (r + s) = C.oppLenAt fi (i0 + (r + G + 1 - d)) := by
          rw [← C.oppLenAt_mod fi (r + s), ← C.oppLenAt_mod fi (i0 + _), hMod]
        exact beq_false_of_ne (by rw [hEqL]; exact hNotA)
      have hjBound : j + G < d := by
        apply Classical.byContradiction; intro hGe
        have hF := hTailFalse j (by omega) hj
        rw [hAj] at hF; cases hF
      refine ⟨hjBound, ?_⟩
      intro k hk1 hkG
      have hja : C.oppLenAt fi (j + s) = a := beq_iff_eq.mp hAj
      have hDiff : C.oppAt fi (j + s) ≠ C.oppAt fi (j + s + 1) := by
        intro hEq
        have hLen : C.oppLenAt fi (j + 1 + s) = a := by
          have hI : j + 1 + s = j + s + 1 := by omega
          rw [hI]; unfold CellularCore.oppLenAt at hja ⊢; rw [← hEq]; exact hja
        simp [A, hLen] at hAj1
      have hNotA := hGap (j + s) hja hDiff k hk1 hkG
      have hIdx : j + k + s = j + s + k := by omega
      exact beq_false_of_ne (by rw [hIdx]; exact hNotA)

theorem hex_gap_packing (T : ThrackleCellularCore)
    (fi : Fin T.numFaces) (hL : (T.sides fi).length ≥ 12) :
    T.toCellularCore.faceHexSides fi + 6 * T.toCellularCore.faceHexRuns fi ≤ (T.sides fi).length := by
  rw [T.toCellularCore.faceHexSides_eq_countRange]
  exact T.cyclic_gap_packing fi hL 6 6 (T.hGap66 fi hL) (by omega)

theorem oct_gap_packing (T : ThrackleCellularCore)
    (fi : Fin T.numFaces) (hL : (T.sides fi).length ≥ 12) :
    T.toCellularCore.faceOctSides fi + 2 * T.toCellularCore.faceOctRuns fi ≤ (T.sides fi).length := by
  rw [T.toCellularCore.faceOctSides_eq_countRange]
  exact T.cyclic_gap_packing fi hL 8 2 (T.hGap88 fi hL) (by omega)

/-- **Octagon-Gap Value Lemma**:
    Every octagon run-end `j` is followed by a disjoint 2-block `{j+1, j+2}` containing no
    octagons (`DB(8,8) ≥ 2`) and no hexagons (`DB(8,6) ≥ 4`), contributing `≥ 2` to `p + 2*r10`.
    Hence `p + 2 * r10 ≥ 2 * r8`! -/
theorem oct_gaps_contribute_p_r10 (T : ThrackleCellularCore)
    (fi : Fin T.numFaces) (hL : (T.sides fi).length ≥ 12) :
    T.toCellularCore.facePureLongSides fi + 2 * T.toCellularCore.faceDecRuns fi ≥
    2 * T.toCellularCore.faceOctRuns fi := by
  let C := T.toCellularCore
  let d := (C.sides fi).length
  have hLC : d ≥ 12 := hL
  have hd : d > 0 := by omega
  by_cases hR8 : C.faceOctRuns fi = 0
  · change C.facePureLongSides fi + 2 * C.faceDecRuns fi ≥ 2 * C.faceOctRuns fi; omega
  · have hR8Pos : countRange d (fun i => (C.oppLenAt fi i == 8) && (C.oppAt fi i != C.oppAt fi (i + 1))) > 0 := by
      change C.faceOctRuns fi > 0; omega
    obtain ⟨i0, _, hEnd0⟩ := exists_of_countRange_pos d (fun i => (C.oppLenAt fi i == 8) && (C.oppAt fi i != C.oppAt fi (i + 1))) hR8Pos
    simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at hEnd0
    let s := i0 + 3
    let A : Nat → Bool := fun i => C.oppLenAt fi (i + s) == 8
    -- Define `val i := 1_{oppLen(i+s) ≥ 12} + 2 * 1_{decRunStart(i+s)}`
    -- where decRunStart(x) := (oppLen(x) = 10) ∧ (oppAt(x-1) ≠ oppAt(x))
    let val : Nat → Nat := fun i =>
      (if decide (C.oppLenAt fi (i + s) ≥ 12) then 1 else 0) +
      2 * (if (C.oppLenAt fi (i + s) == 10) && (C.oppAt fi (i + s - 1) != C.oppAt fi (i + s)) then 1 else 0)
    -- Wait: to avoid `i + s - 1` subtraction issues when `i + s = 0`, note `s = i0 + 3 ≥ 3`!
    -- Even better: show sumRange d val = p + 2 * r10!
    have hValSum : sumRange d val = C.facePureLongSides fi + 2 * C.faceDecRuns fi := by
      unfold val
      rw [sumRange_add, sumRange_mul_left]
      have hP : sumRange d (fun i => if decide (C.oppLenAt fi (i + s) ≥ 12) then 1 else 0) =
          C.facePureLongSides fi := by
        unfold CellularCore.facePureLongSides countRange
        have hPer : ∀ i, (if decide (C.oppLenAt fi (i % d) ≥ 12) then 1 else 0) =
            (if decide (C.oppLenAt fi i ≥ 12) then 1 else 0) := by intro i; rw [C.oppLenAt_mod]
        have hS := sumRange_shift d s hd (fun i => if decide (C.oppLenAt fi i ≥ 12) then 1 else 0) hPer
        have hCon : sumRange d (fun i => if decide (C.oppLenAt fi ((i + s) % d) ≥ 12) then 1 else 0) =
            sumRange d (fun i => if decide (C.oppLenAt fi (i + s) ≥ 12) then 1 else 0) := by
          apply sumRange_congr; intro i _; rw [C.oppLenAt_mod]
        rw [← hCon, hS]
      have hR10 : sumRange d (fun i => if (C.oppLenAt fi (i + s) == 10) && (C.oppAt fi (i + s - 1) != C.oppAt fi (i + s)) then 1 else 0) =
          C.faceDecRuns fi := by
        -- Shift by (s - 1): i + (s - 1) + 1 = i + s!
        have hShiftStart : sumRange d (fun i => if (C.oppLenAt fi (i + s) == 10) && (C.oppAt fi (i + s - 1) != C.oppAt fi (i + s)) then 1 else 0) =
            countRange d (fun i => (C.oppLenAt fi (i + 1) == 10) && (C.oppAt fi i != C.oppAt fi (i + 1))) := by
          unfold countRange
          have hPer : ∀ i, (if ((C.oppLenAt fi (i % d + 1) == 10) && (C.oppAt fi (i % d) != C.oppAt fi (i % d + 1))) then 1 else 0) =
              (if ((C.oppLenAt fi (i + 1) == 10) && (C.oppAt fi i != C.oppAt fi (i + 1))) then 1 else 0) := by
            intro i
            have h1 : C.oppAt fi (i % d + 1) = C.oppAt fi (i + 1) := by
              rw [← C.oppAt_mod fi (i % d + 1), Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, C.oppAt_mod]
            have h2 : C.oppLenAt fi (i % d + 1) = C.oppLenAt fi (i + 1) := by
              unfold CellularCore.oppLenAt; rw [h1]
            rw [h1, h2, C.oppAt_mod]
          have hS := sumRange_shift d (s - 1) hd (fun i => if ((C.oppLenAt fi (i + 1) == 10) && (C.oppAt fi i != C.oppAt fi (i + 1))) then 1 else 0) hPer
          rw [← hS]
          apply sumRange_congr; intro i _
          have h1 : C.oppAt fi ((i + (s - 1)) % d + 1) = C.oppAt fi (i + s) := by
            rw [← C.oppAt_mod fi ((i + (s - 1)) % d + 1), Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, C.oppAt_mod]
            congr 1
          have h2 : C.oppLenAt fi ((i + (s - 1)) % d + 1) = C.oppLenAt fi (i + s) := by
            unfold CellularCore.oppLenAt; rw [h1]
          have h3 : C.oppAt fi ((i + (s - 1)) % d) = C.oppAt fi (i + s - 1) := by
            rw [C.oppAt_mod]; congr 1
          rw [h1, h2, h3]
        rw [hShiftStart]
        -- Now prove dec-starts = dec-ends (same 5-line subtraction as shortRunStarts_eq_ends!)
        have hShift10 : countRange d (fun i => C.oppLenAt fi (i + 1) == 10) =
            countRange d (fun i => C.oppLenAt fi i == 10) := by
          unfold countRange
          have hPer : ∀ i, (if (C.oppLenAt fi (i % d) == 10) then 1 else 0) =
              (if (C.oppLenAt fi i == 10) then 1 else 0) := by intro i; rw [C.oppLenAt_mod]
          have hS := sumRange_shift d 1 hd (fun i => if (C.oppLenAt fi i == 10) then 1 else 0) hPer
          have hCon : sumRange d (fun i => if (C.oppLenAt fi ((i + 1) % d) == 10) then 1 else 0) =
              sumRange d (fun i => if (C.oppLenAt fi (i + 1) == 10) then 1 else 0) := by
            apply sumRange_congr; intro i _; rw [C.oppLenAt_mod]
          rw [← hCon, hS]
        have hSame10 : countRange d (fun i => (C.oppLenAt fi (i + 1) == 10) && (C.oppAt fi i == C.oppAt fi (i + 1))) =
            countRange d (fun i => (C.oppLenAt fi i == 10) && (C.oppAt fi i == C.oppAt fi (i + 1))) := by
          apply sumRange_congr; intro i _
          by_cases hEq : C.oppAt fi i = C.oppAt fi (i + 1)
          · have hLen : C.oppLenAt fi i = C.oppLenAt fi (i + 1) := by unfold CellularCore.oppLenAt; rw [hEq]
            simp [hEq, hLen]
          · have hBeq : (C.oppAt fi i == C.oppAt fi (i + 1)) = false := beq_false_of_ne hEq
            simp [hBeq]
        have hSp1 : countRange d (fun i => (C.oppLenAt fi (i + 1) == 10) && (C.oppAt fi i != C.oppAt fi (i + 1))) +
            countRange d (fun i => (C.oppLenAt fi (i + 1) == 10) && (C.oppAt fi i == C.oppAt fi (i + 1))) =
            countRange d (fun i => C.oppLenAt fi (i + 1) == 10) := by
          unfold countRange; rw [← sumRange_add]; apply sumRange_congr; intro i _
          by_cases h1 : C.oppLenAt fi (i + 1) = 10 <;> by_cases h2 : C.oppAt fi i = C.oppAt fi (i + 1) <;> simp [h1, h2]
        have hSp2 : C.faceDecRuns fi +
            countRange d (fun i => (C.oppLenAt fi i == 10) && (C.oppAt fi i == C.oppAt fi (i + 1))) =
            countRange d (fun i => C.oppLenAt fi i == 10) := by
          unfold CellularCore.faceDecRuns countRange; rw [← sumRange_add]; apply sumRange_congr; intro i _
          by_cases h1 : C.oppLenAt fi i = 10 <;> by_cases h2 : C.oppAt fi i = C.oppAt fi (i + 1) <;> simp [h1, h2]
        omega
      rw [hP, hR10]
    -- Also shift r8 to countRange d (fun i => A i && !A (i + 1))
    have hShiftR8 : C.faceOctRuns fi = countRange d (fun i => A i && !A (i + 1)) := by
      unfold CellularCore.faceOctRuns countRange
      have hRunEq : ∀ i,
          ((C.oppLenAt fi (i + s) == 8) && (C.oppAt fi (i + s) != C.oppAt fi (i + s + 1))) =
          (A i && !A (i + 1)) := by
        intro i
        by_cases ha : C.oppLenAt fi (i + s) = 8
        · by_cases hDiff : C.oppAt fi (i + s) = C.oppAt fi (i + s + 1)
          · have hLen : C.oppLenAt fi (i + 1 + s) = 8 := by
              have hI : i + 1 + s = i + s + 1 := by omega
              rw [hI]; unfold CellularCore.oppLenAt at ha ⊢; rw [← hDiff]; exact ha
            simp [A, ha, hDiff, hLen]
          · have hNot8 := T.hGap88 fi hL (i + s) ha hDiff 1 (by omega) (by omega)
            have hBeq : (C.oppLenAt fi (i + 1 + s) == 8) = false := by
              have hI : i + 1 + s = i + s + 1 := by omega
              rw [hI]; exact beq_false_of_ne hNot8
            have hBne : (C.oppAt fi (i + s) != C.oppAt fi (i + s + 1)) = true := bne_iff_ne.mpr hDiff
            simp [A, ha, hBne, hBeq]
        · have hBeq : (C.oppLenAt fi (i + s) == 8) = false := beq_false_of_ne ha
          simp [A, hBeq]
      have hPer : ∀ i, (if ((C.oppLenAt fi (i % d) == 8) && (C.oppAt fi (i % d) != C.oppAt fi (i % d + 1))) then 1 else 0) =
          (if ((C.oppLenAt fi i == 8) && (C.oppAt fi i != C.oppAt fi (i + 1))) then 1 else 0) := by
        intro i
        rw [C.oppLenAt_mod, C.oppAt_mod]
        have h1 : C.oppAt fi (i % d + 1) = C.oppAt fi (i + 1) := by
          rw [← C.oppAt_mod fi (i % d + 1), Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, C.oppAt_mod]
        rw [h1]
      have hS := sumRange_shift d s hd (fun i => if ((C.oppLenAt fi i == 8) && (C.oppAt fi i != C.oppAt fi (i + 1))) then 1 else 0) hPer
      have hCon : sumRange d (fun i => if ((C.oppLenAt fi ((i + s) % d) == 8) && (C.oppAt fi ((i + s) % d) != C.oppAt fi ((i + s) % d + 1))) then 1 else 0) =
          sumRange d (fun i => if (A i && !A (i + 1)) then 1 else 0) := by
        apply sumRange_congr; intro i _
        rw [C.oppLenAt_mod, C.oppAt_mod]
        have h1 : C.oppAt fi ((i + s) % d + 1) = C.oppAt fi (i + s + 1) := by
          rw [← C.oppAt_mod fi ((i + s) % d + 1), Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, C.oppAt_mod]
        rw [h1, hRunEq]
      rw [← hS, hCon]
    rw [← hValSum, hShiftR8]
    apply linear_disjoint_block_sum d 2 2 A val
    intro j hj hAj hAj1
    have hTailFalse : ∀ r, d - 2 ≤ r → r < d → A r = false := by
      intro r hr1 hr2
      have hk : 1 ≤ r + 3 - d ∧ r + 3 - d ≤ 2 := by omega
      have hNot8 := T.hGap88 fi hL i0 hEnd0.1 hEnd0.2 (r + 3 - d) hk.1 hk.2
      have hMod : (r + s) % d = (i0 + (r + 3 - d)) % d := by
        have : r + s = i0 + (r + 3 - d) + d := by omega
        rw [this, Nat.add_mod_right]
      have hEqL : C.oppLenAt fi (r + s) = C.oppLenAt fi (i0 + (r + 3 - d)) := by
        rw [← C.oppLenAt_mod fi (r + s), ← C.oppLenAt_mod fi (i0 + _), hMod]
      exact beq_false_of_ne (by rw [hEqL]; exact hNot8)
    have hjBound : j + 2 < d := by
      apply Classical.byContradiction; intro hGe
      have hF := hTailFalse j (by omega) hj
      rw [hAj] at hF; cases hF
    have hj8 : C.oppLenAt fi (j + s) = 8 := beq_iff_eq.mp hAj
    have hjDiff : C.oppAt fi (j + s) ≠ C.oppAt fi (j + s + 1) := by
      intro hEq
      have hLen : C.oppLenAt fi (j + 1 + s) = 8 := by
        have hI : j + 1 + s = j + s + 1 := by omega
        rw [hI]; unfold CellularCore.oppLenAt at hj8 ⊢; rw [← hEq]; exact hj8
      simp [A, hLen] at hAj1
    refine ⟨hjBound, ?_, ?_⟩
    · intro k hk1 hk2
      have hNot8 := T.hGap88 fi hL (j + s) hj8 hjDiff k hk1 hk2
      have hIdx : j + k + s = j + s + k := by omega
      exact beq_false_of_ne (by rw [hIdx]; exact hNot8)
    · -- Show val(j+1) + val(j+2) ≥ 2!
      simp only [sumRange, Nat.zero_add, Nat.add_zero]
      have hNot8_1 := T.hGap88 fi hL (j + s) hj8 hjDiff 1 (by omega) (by omega)
      have hNot8_2 := T.hGap88 fi hL (j + s) hj8 hjDiff 2 (by omega) (by omega)
      have hNot6_1 := T.hGap86 fi hL (j + s) hj8 hjDiff 1 (by omega) (by omega)
      have hNot6_2 := T.hGap86 fi hL (j + s) hj8 hjDiff 2 (by omega) (by omega)
      have hEven1 := C.hFaceEvenGe6 (C.oppAt fi (j + s + 1))
      have hEven2 := C.hFaceEvenGe6 (C.oppAt fi (j + s + 2))
      unfold val
      have hI1 : j + 1 + s = j + s + 1 := by omega
      have hI2 : j + 1 + 1 + s = j + s + 2 := by omega
      rw [hI1, hI2]
      have hI1p : j + s + 1 - 1 = j + s := by omega
      have hI2p : j + s + 2 - 1 = j + s + 1 := by omega
      rw [hI1p, hI2p]
      by_cases h10_1 : C.oppLenAt fi (j + s + 1) = 10
      · -- j+s+1 is a decagon, and j+s is an octagon => decRunStart at j+s+1 => val >= 2!
        have hNe1 : C.oppAt fi (j + s) ≠ C.oppAt fi (j + s + 1) := hjDiff
        have hBne1 : (C.oppAt fi (j + s) != C.oppAt fi (j + s + 1)) = true := bne_iff_ne.mpr hNe1
        simp [h10_1, hBne1]
      · have h12_1 : C.oppLenAt fi (j + s + 1) ≥ 12 := by
          change (C.sides (C.oppAt fi (j + s + 1))).length ≠ 6 at hNot6_1
          change (C.sides (C.oppAt fi (j + s + 1))).length ≠ 8 at hNot8_1
          unfold CellularCore.oppLenAt at h10_1 ⊢; omega
        by_cases h10_2 : C.oppLenAt fi (j + s + 2) = 10
        · -- j+s+1 is long (>=12) and j+s+2 is dec (10) => decRunStart at j+s+2 => val >= 3!
          have hNe2 : C.oppAt fi (j + s + 1) ≠ C.oppAt fi (j + s + 2) := by
            intro hEq
            have hLen : C.oppLenAt fi (j + s + 1) = C.oppLenAt fi (j + s + 2) := by
              unfold CellularCore.oppLenAt; rw [hEq]
            omega
          have hBne2 : (C.oppAt fi (j + s + 1) != C.oppAt fi (j + s + 2)) = true := bne_iff_ne.mpr hNe2
          simp [h12_1, h10_2, hBne2]
        · have h12_2 : C.oppLenAt fi (j + s + 2) ≥ 12 := by
            change (C.sides (C.oppAt fi (j + s + 2))).length ≠ 6 at hNot6_2
            change (C.sides (C.oppAt fi (j + s + 2))).length ≠ 8 at hNot8_2
            unfold CellularCore.oppLenAt at h10_2 ⊢; omega
          simp only [h12_1, h12_2, decide_true, ite_true]; omega

/-- **Hexagon Pure-Long Flanking Lemma**:
    Every hexagon run-end `i` is followed by `≥ 2` pure-long sides (`i+1, i+2`, from
    `DB(6,6) ≥ 6`, `DB(6,8) ≥ 4`, `DB(6,10) ≥ 2`), and `i+1` is a short-to-long transition.
    Hence `p ≥ 2 * r6` and `r_sl ≥ r6`! -/
theorem hex_flanking_pure_long (T : ThrackleCellularCore)
    (fi : Fin T.numFaces) (hL : (T.sides fi).length ≥ 12) :
    T.toCellularCore.facePureLongSides fi ≥ 2 * T.toCellularCore.faceHexRuns fi ∧
    T.toCellularCore.faceShortToLong fi ≥ T.toCellularCore.faceHexRuns fi := by
  let C := T.toCellularCore
  let d := (C.sides fi).length
  have hLC : d ≥ 12 := hL
  have hd : d > 0 := by omega
  -- Part 2: r_sl ≥ r6 is pointwise! Every hex run-end i has oppLen(i)=6 ≤ 10 and oppLen(i+1) ≥ 12!
  have hRsl : C.faceShortToLong fi ≥ C.faceHexRuns fi := by
    unfold CellularCore.faceShortToLong CellularCore.faceHexRuns
    apply countRange_le
    intro i _ h
    simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at h
    have hNot6 := T.hGap66 fi hL i h.1 h.2 1 (by omega) (by omega)
    have hNot8 := T.hGap68 fi hL i h.1 h.2 1 (by omega) (by omega)
    have hNot10 := T.hGap610 fi hL i h.1 h.2 1 (by omega) (by omega)
    have hEven := C.hFaceEvenGe6 (C.oppAt fi (i + 1))
    have h12 : C.oppLenAt fi (i + 1) ≥ 12 := by
      change (C.sides (C.oppAt fi (i + 1))).length ≠ 6 at hNot6
      change (C.sides (C.oppAt fi (i + 1))).length ≠ 8 at hNot8
      change (C.sides (C.oppAt fi (i + 1))).length ≠ 10 at hNot10
      unfold CellularCore.oppLenAt; omega
    simp [h.1, h12]
  refine ⟨?_, hRsl⟩
  -- Part 1: p ≥ 2 * r6 via linear_disjoint_block_sum with G = 2, B = 2
  by_cases hR6 : C.faceHexRuns fi = 0
  · change C.facePureLongSides fi ≥ 2 * C.faceHexRuns fi; omega
  · have hR6Pos : countRange d (fun i => (C.oppLenAt fi i == 6) && (C.oppAt fi i != C.oppAt fi (i + 1))) > 0 := by
      change C.faceHexRuns fi > 0; omega
    obtain ⟨i0, _, hEnd0⟩ := exists_of_countRange_pos d (fun i => (C.oppLenAt fi i == 6) && (C.oppAt fi i != C.oppAt fi (i + 1))) hR6Pos
    simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at hEnd0
    let s := i0 + 3
    let A : Nat → Bool := fun i => C.oppLenAt fi (i + s) == 6
    let val : Nat → Nat := fun i => if decide (C.oppLenAt fi (i + s) ≥ 12) then 1 else 0
    have hValSum : sumRange d val = C.facePureLongSides fi := by
      unfold CellularCore.facePureLongSides countRange val
      have hPer : ∀ i, (if decide (C.oppLenAt fi (i % d) ≥ 12) then 1 else 0) =
          (if decide (C.oppLenAt fi i ≥ 12) then 1 else 0) := by intro i; rw [C.oppLenAt_mod]
      have hS := sumRange_shift d s hd (fun i => if decide (C.oppLenAt fi i ≥ 12) then 1 else 0) hPer
      have hCon : sumRange d (fun i => if decide (C.oppLenAt fi ((i + s) % d) ≥ 12) then 1 else 0) =
          sumRange d (fun i => if decide (C.oppLenAt fi (i + s) ≥ 12) then 1 else 0) := by
        apply sumRange_congr; intro i _; rw [C.oppLenAt_mod]
      rw [← hCon, hS]
    have hShiftR6 : C.faceHexRuns fi = countRange d (fun i => A i && !A (i + 1)) := by
      unfold CellularCore.faceHexRuns countRange
      have hRunEq : ∀ i,
          ((C.oppLenAt fi (i + s) == 6) && (C.oppAt fi (i + s) != C.oppAt fi (i + s + 1))) =
          (A i && !A (i + 1)) := by
        intro i
        by_cases ha : C.oppLenAt fi (i + s) = 6
        · by_cases hDiff : C.oppAt fi (i + s) = C.oppAt fi (i + s + 1)
          · have hLen : C.oppLenAt fi (i + 1 + s) = 6 := by
              have hI : i + 1 + s = i + s + 1 := by omega
              rw [hI]; unfold CellularCore.oppLenAt at ha ⊢; rw [← hDiff]; exact ha
            simp [A, ha, hDiff, hLen]
          · have hNot6 := T.hGap66 fi hL (i + s) ha hDiff 1 (by omega) (by omega)
            have hBeq : (C.oppLenAt fi (i + 1 + s) == 6) = false := by
              have hI : i + 1 + s = i + s + 1 := by omega
              rw [hI]; exact beq_false_of_ne hNot6
            have hBne : (C.oppAt fi (i + s) != C.oppAt fi (i + s + 1)) = true := bne_iff_ne.mpr hDiff
            simp [A, ha, hBne, hBeq]
        · have hBeq : (C.oppLenAt fi (i + s) == 6) = false := beq_false_of_ne ha
          simp [A, hBeq]
      have hPer : ∀ i, (if ((C.oppLenAt fi (i % d) == 6) && (C.oppAt fi (i % d) != C.oppAt fi (i % d + 1))) then 1 else 0) =
          (if ((C.oppLenAt fi i == 6) && (C.oppAt fi i != C.oppAt fi (i + 1))) then 1 else 0) := by
        intro i
        rw [C.oppLenAt_mod, C.oppAt_mod]
        have h1 : C.oppAt fi (i % d + 1) = C.oppAt fi (i + 1) := by
          rw [← C.oppAt_mod fi (i % d + 1), Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, C.oppAt_mod]
        rw [h1]
      have hS := sumRange_shift d s hd (fun i => if ((C.oppLenAt fi i == 6) && (C.oppAt fi i != C.oppAt fi (i + 1))) then 1 else 0) hPer
      have hCon : sumRange d (fun i => if ((C.oppLenAt fi ((i + s) % d) == 6) && (C.oppAt fi ((i + s) % d) != C.oppAt fi ((i + s) % d + 1))) then 1 else 0) =
          sumRange d (fun i => if (A i && !A (i + 1)) then 1 else 0) := by
        apply sumRange_congr; intro i _
        rw [C.oppLenAt_mod, C.oppAt_mod]
        have h1 : C.oppAt fi ((i + s) % d + 1) = C.oppAt fi (i + s + 1) := by
          rw [← C.oppAt_mod fi ((i + s) % d + 1), Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, C.oppAt_mod]
        rw [h1, hRunEq]
      rw [← hS, hCon]
    rw [← hValSum, hShiftR6]
    apply linear_disjoint_block_sum d 2 2 A val
    intro j hj hAj hAj1
    have hTailFalse : ∀ r, d - 2 ≤ r → r < d → A r = false := by
      intro r hr1 hr2
      have hk : 1 ≤ r + 3 - d ∧ r + 3 - d ≤ 2 := by omega
      have hNot6 := T.hGap66 fi hL i0 hEnd0.1 hEnd0.2 (r + 3 - d) hk.1 (by omega)
      have hMod : (r + s) % d = (i0 + (r + 3 - d)) % d := by
        have : r + s = i0 + (r + 3 - d) + d := by omega
        rw [this, Nat.add_mod_right]
      have hEqL : C.oppLenAt fi (r + s) = C.oppLenAt fi (i0 + (r + 3 - d)) := by
        rw [← C.oppLenAt_mod fi (r + s), ← C.oppLenAt_mod fi (i0 + _), hMod]
      exact beq_false_of_ne (by rw [hEqL]; exact hNot6)
    have hjBound : j + 2 < d := by
      apply Classical.byContradiction; intro hGe
      have hF := hTailFalse j (by omega) hj
      rw [hAj] at hF; cases hF
    have hj6 : C.oppLenAt fi (j + s) = 6 := beq_iff_eq.mp hAj
    have hjDiff : C.oppAt fi (j + s) ≠ C.oppAt fi (j + s + 1) := by
      intro hEq
      have hLen : C.oppLenAt fi (j + 1 + s) = 6 := by
        have hI : j + 1 + s = j + s + 1 := by omega
        rw [hI]; unfold CellularCore.oppLenAt at hj6 ⊢; rw [← hEq]; exact hj6
      simp [A, hLen] at hAj1
    refine ⟨hjBound, ?_, ?_⟩
    · intro k hk1 hk2
      have hNot6 := T.hGap66 fi hL (j + s) hj6 hjDiff k hk1 (by omega)
      have hIdx : j + k + s = j + s + k := by omega
      exact beq_false_of_ne (by rw [hIdx]; exact hNot6)
    · simp only [sumRange, Nat.zero_add, Nat.add_zero]
      unfold val
      have h12_1 : C.oppLenAt fi (j + 1 + s) ≥ 12 := by
        have hI : j + 1 + s = j + s + 1 := by omega
        rw [hI]
        have h6 := T.hGap66 fi hL (j + s) hj6 hjDiff 1 (by omega) (by omega)
        have h8 := T.hGap68 fi hL (j + s) hj6 hjDiff 1 (by omega) (by omega)
        have h10 := T.hGap610 fi hL (j + s) hj6 hjDiff 1 (by omega) (by omega)
        have hEv := C.hFaceEvenGe6 (C.oppAt fi (j + s + 1))
        change (C.sides (C.oppAt fi (j + s + 1))).length ≠ 6 at h6
        change (C.sides (C.oppAt fi (j + s + 1))).length ≠ 8 at h8
        change (C.sides (C.oppAt fi (j + s + 1))).length ≠ 10 at h10
        unfold CellularCore.oppLenAt; omega
      have h12_2 : C.oppLenAt fi (j + 1 + 1 + s) ≥ 12 := by
        have hI : j + 1 + 1 + s = j + s + 2 := by omega
        rw [hI]
        have h6 := T.hGap66 fi hL (j + s) hj6 hjDiff 2 (by omega) (by omega)
        have h8 := T.hGap68 fi hL (j + s) hj6 hjDiff 2 (by omega) (by omega)
        have h10 := T.hGap610 fi hL (j + s) hj6 hjDiff 2 (by omega) (by omega)
        have hEv := C.hFaceEvenGe6 (C.oppAt fi (j + s + 2))
        change (C.sides (C.oppAt fi (j + s + 2))).length ≠ 6 at h6
        change (C.sides (C.oppAt fi (j + s + 2))).length ≠ 8 at h8
        change (C.sides (C.oppAt fi (j + s + 2))).length ≠ 10 at h10
        unfold CellularCore.oppLenAt; omega
      simp [h12_1, h12_2]

/-- **Mixed Hex-Oct Separation Lemma**:
    Whenever a long face `fi` has BOTH at least one hexagon (`h ≥ 1`) and at least one
    octagon (`o ≥ 1`), the `DB(6,8) ≥ 4`, `DB(6,6) ≥ 6`, and `DB(6,10) ≥ 2` gaps imply:
    1. `h + o + 6 * (r6 - 1) + 8 ≤ d` (so `h + o + 8 ≤ d`, and `h + o + 14 ≤ d` when `r6 ≥ 2`).
    2. `p + 2 * r10 ≥ 8` (from the two disjoint 4-blocks separating hexagons and octagons). -/
private theorem nat_sub_bounds {k d g : Nat} (hm : k + 1 ≤ d - 1) (hGe : ¬(k + g < d - 1)) :
    1 ≤ d - 1 - k ∧ d - 1 - k ≤ g ∧ k + (d - 1 - k) = d - 1 := by omega

theorem hex_oct_mixed_bounds (T : ThrackleCellularCore)
    (fi : Fin T.numFaces) (hL : (T.sides fi).length ≥ 12)
    (hh : T.toCellularCore.faceHexSides fi ≥ 1)
    (ho : T.toCellularCore.faceOctSides fi ≥ 1) :
    let C := T.toCellularCore
    let d := (C.sides fi).length
    C.faceHexSides fi + C.faceOctSides fi + 6 * (C.faceHexRuns fi - 1) + 8 ≤ d ∧
    C.facePureLongSides fi + 2 * C.faceDecRuns fi ≥ 8 ∧
    (C.faceOctRuns fi ≥ 2 → C.faceHexSides fi + C.faceOctSides fi + 10 ≤ d) := by
  intro C d
  have hLC : d ≥ 12 := hL
  have hd : d > 0 := by omega
  -- Helper: r6 ≥ 1 and r8 ≥ 1
  have hR6Pos : C.faceHexRuns fi ≥ 1 := by
    have h1 := T.hex_sides_le_mul_runs fi hL
    apply Classical.byContradiction; intro h0; have : C.faceHexRuns fi = 0 := by omega
    rw [this, Nat.mul_zero] at h1; omega
  have hR8Pos : C.faceOctRuns fi ≥ 1 := by
    have h1 := T.oct_sides_le_mul_runs fi hL
    apply Classical.byContradiction; intro h0; have : C.faceOctRuns fi = 0 := by omega
    rw [this, Nat.mul_zero] at h1; omega
  -- Pick a hex run-end `i0` and rotate by `s = i0 + 1`, so position `d - 1` is hex run-end `i0`,
  -- and positions `0..3` are non-hex, non-oct (with `0, 1` pure-long!).
  obtain ⟨i0, _, hEnd0⟩ := exists_of_countRange_pos d _ hR6Pos
  simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at hEnd0
  let s := i0 + 1
  -- In the rotated array `L_k = oppLen(k + s)` for `k ∈ 0..d-1`:
  -- Let `B k := (oppLen(k+s) == 6) || (oppLen(k+s) == 8)`.
  -- Every hex run-end `j < d - 1` has `6` non-hex after it, and if the NEXT hex-or-oct is an oct,
  -- at least `4` non-hex-non-oct after it; every oct run-end whose next hex-or-oct is a hex has
  -- `4` non-hex-non-oct after it!
  -- Specifically, prove Part 1 by linear walk over `0..d-1` tracking a cooldown of non-(6|8) sides:
  --   * At index `0`: cooldown starts at `4` (from hex run-end at `d-1`: indices `0,1,2,3` are neither 6 nor 8!)
  --   * At any hex run-end `j < d - 1`:
  --       - If there is NO oct in `j+1 .. j+6`, cooldown jumps to `6`!
  --       - If there IS an oct in `j+1 .. j+6`, since `j+1..j+4` has no oct (`DB(6,8)≥4`), cooldown jumps to `4`!
  --   * At the LAST oct run-end `j_last` before the next hex (which exists in `4..d-2` because `o ≥ 1` and `d-1` is hex!):
  --       - Indices `j_last+1 .. j_last+4` contain NO hex (`DB(8,6)≥4`) and NO oct (since `j_last` is the LAST oct before a hex)!
  --       - Wait: `j_last` is the MAXIMUM index `< d` with `oppLen(j_last + s) = 8`!
  --       - Then `j_last + 1 .. d - 1` has NO octs, and `j_last + 1 .. j_last + 4` has NO hexes (hence `j_last + 4 < d - 1` since `d - 1` is hex!).
  --       - Even better: EVERY hex run-end `j < d - 1` whose `j+1..j+6` has an oct is followed by a LAST oct before the next hex,
  --         so each of the `r6` hex-to-hex arcs contributes `≥ 6` non-(6|8) sides, AND the arc containing `j_last` contributes
  --         `4 + 4 = 8` non-(6|8) sides (4 after the preceding hex run-end + 4 after `j_last`, disjoint because `j_last` is an oct)!
  -- Let's formalize this super cleanly using the exact cooldown induction on `0..d-1`!
  -- First, establish the shifted counts for `h`, `o`, `r6`, `p`, `r10`.
  have hShiftH : C.faceHexSides fi = countRange d (fun i => C.oppLenAt fi (i + s) == 6) := by
    rw [C.faceHexSides_eq_countRange]; unfold countRange
    have hPer : ∀ i, (if (C.oppLenAt fi (i % d) == 6) then 1 else 0) = (if (C.oppLenAt fi i == 6) then 1 else 0) := by intro i; rw [C.oppLenAt_mod]
    have hS := sumRange_shift d s hd (fun i => if (C.oppLenAt fi i == 6) then 1 else 0) hPer
    have hCon : sumRange d (fun i => if (C.oppLenAt fi ((i + s) % d) == 6) then 1 else 0) =
        sumRange d (fun i => if (C.oppLenAt fi (i + s) == 6) then 1 else 0) := by apply sumRange_congr; intro i _; rw [C.oppLenAt_mod]
    rw [← hS, hCon]
  have hShiftO : C.faceOctSides fi = countRange d (fun i => C.oppLenAt fi (i + s) == 8) := by
    rw [C.faceOctSides_eq_countRange]; unfold countRange
    have hPer : ∀ i, (if (C.oppLenAt fi (i % d) == 8) then 1 else 0) = (if (C.oppLenAt fi i == 8) then 1 else 0) := by intro i; rw [C.oppLenAt_mod]
    have hS := sumRange_shift d s hd (fun i => if (C.oppLenAt fi i == 8) then 1 else 0) hPer
    have hCon : sumRange d (fun i => if (C.oppLenAt fi ((i + s) % d) == 8) then 1 else 0) =
        sumRange d (fun i => if (C.oppLenAt fi (i + s) == 8) then 1 else 0) := by apply sumRange_congr; intro i _; rw [C.oppLenAt_mod]
    rw [← hS, hCon]
  have hShiftR6 : C.faceHexRuns fi = countRange d (fun i => (C.oppLenAt fi (i + s) == 6) && (C.oppAt fi (i + s) != C.oppAt fi (i + s + 1))) := by
    unfold CellularCore.faceHexRuns countRange
    have hPer : ∀ i, (if ((C.oppLenAt fi (i % d) == 6) && (C.oppAt fi (i % d) != C.oppAt fi (i % d + 1))) then 1 else 0) =
        (if ((C.oppLenAt fi i == 6) && (C.oppAt fi i != C.oppAt fi (i + 1))) then 1 else 0) := by
      intro i; rw [C.oppLenAt_mod, C.oppAt_mod]
      have h1 : C.oppAt fi (i % d + 1) = C.oppAt fi (i + 1) := by
        rw [← C.oppAt_mod fi (i % d + 1), Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, C.oppAt_mod]
      rw [h1]
    have hS := sumRange_shift d s hd (fun i => if ((C.oppLenAt fi i == 6) && (C.oppAt fi i != C.oppAt fi (i + 1))) then 1 else 0) hPer
    have hCon : sumRange d (fun i => if ((C.oppLenAt fi ((i + s) % d) == 6) && (C.oppAt fi ((i + s) % d) != C.oppAt fi ((i + s) % d + 1))) then 1 else 0) =
        sumRange d (fun i => if ((C.oppLenAt fi (i + s) == 6) && (C.oppAt fi (i + s) != C.oppAt fi (i + s + 1))) then 1 else 0) := by
      apply sumRange_congr; intro i _; rw [C.oppLenAt_mod, C.oppAt_mod]
      have h1 : C.oppAt fi ((i + s) % d + 1) = C.oppAt fi (i + s + 1) := by
        rw [← C.oppAt_mod fi ((i + s) % d + 1), Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, C.oppAt_mod]
      rw [h1]
    rw [← hS, hCon]
  -- Properties of the rotated array at the boundaries:
  have hLastHex : C.oppLenAt fi (d - 1 + s) = 6 ∧ C.oppAt fi (d - 1 + s) ≠ C.oppAt fi (d + s) := by
    have h1 : (d - 1 + s) % d = i0 % d := by
      have : d - 1 + s = i0 + d := by omega
      rw [this, Nat.add_mod_right]
    have h2 : (d + s) % d = (i0 + 1) % d := by
      have : d + s = (i0 + 1) + d := by omega
      rw [this, Nat.add_mod_right]
    constructor
    · rw [← C.oppLenAt_mod fi (d - 1 + s), h1, C.oppLenAt_mod]; exact hEnd0.1
    · rw [← C.oppAt_mod fi (d - 1 + s), ← C.oppAt_mod fi (d + s), h1, h2, C.oppAt_mod, C.oppAt_mod]
      exact hEnd0.2
  -- Positions 0, 1, 2, 3 are neither 6 nor 8 (from hEnd0):
  have hInit4 : ∀ k, k < 4 → C.oppLenAt fi (k + s) ≠ 6 ∧ C.oppLenAt fi (k + s) ≠ 8 := by
    intro k hk
    have hI : k + s = i0 + (k + 1) := by omega
    rw [hI]
    exact ⟨T.hGap66 fi hL i0 hEnd0.1 hEnd0.2 (k + 1) (by omega) (by omega),
           T.hGap68 fi hL i0 hEnd0.1 hEnd0.2 (k + 1) (by omega) (by omega)⟩
  -- Find the LAST octagon index `jLast < d`:
  have hExOct : ∃ j, j < d ∧ C.oppLenAt fi (j + s) = 8 := by
    have hOShiftPos : countRange d (fun i => C.oppLenAt fi (i + s) == 8) > 0 := by rw [← hShiftO]; exact ho
    obtain ⟨j, hj, h8⟩ := exists_of_countRange_pos d (fun i => C.oppLenAt fi (i + s) == 8) hOShiftPos
    exact ⟨j, hj, beq_iff_eq.mp h8⟩
  have hFindMax : ∀ m, (∃ j, j < m ∧ C.oppLenAt fi (j + s) = 8) →
      ∃ j, j < m ∧ C.oppLenAt fi (j + s) = 8 ∧ ∀ r, j < r → r < m → C.oppLenAt fi (r + s) ≠ 8 := by
    intro m hm
    induction m with
    | zero => obtain ⟨j, hj, _⟩ := hm; omega
    | succ k ih =>
      by_cases hk8 : C.oppLenAt fi (k + s) = 8
      · exact ⟨k, by omega, hk8, fun r hr1 hr2 => by omega⟩
      · have hPrev : ∃ j, j < k ∧ C.oppLenAt fi (j + s) = 8 := by
          obtain ⟨j, hj, hj8⟩ := hm
          exact ⟨j, by by_cases hjk : j = k; (subst hjk; exact absurd hj8 hk8); omega, hj8⟩
        obtain ⟨j, hj, hj8, hMax⟩ := ih hPrev
        refine ⟨j, by omega, hj8, ?_⟩
        intro r hr1 hr2
        by_cases hrk : r = k
        · rw [hrk]; exact hk8
        · exact hMax r hr1 (by omega)
  obtain ⟨jLast, hjLastLt, hjLast8, hjLastMax⟩ := hFindMax d hExOct
  have hjLastGe4 : jLast ≥ 4 := by
    apply Classical.byContradiction; intro hLt
    exact (hInit4 jLast (by omega)).2 hjLast8
  have hjLastLtLast : jLast < d - 1 := by
    apply Classical.byContradiction; intro hGe
    have : jLast = d - 1 := by omega
    rw [this, hLastHex.1] at hjLast8; omega
  have hjLastDiff : C.oppAt fi (jLast + s) ≠ C.oppAt fi (jLast + s + 1) := by
    intro hEq
    have hLen : C.oppLenAt fi (jLast + 1 + s) = 8 := by
      have hI : jLast + 1 + s = jLast + s + 1 := by omega
      rw [hI]; unfold CellularCore.oppLenAt at hjLast8 ⊢; rw [← hEq]; exact hjLast8
    exact hjLastMax (jLast + 1) (by omega) (by omega) hLen
  -- Positions `jLast + 1 .. jLast + 4` are neither 6 nor 8, and `jLast + 4 < d - 1`!
  have hjLastGap4 : jLast + 4 < d - 1 ∧
      ∀ k, 1 ≤ k → k ≤ 4 → C.oppLenAt fi (jLast + k + s) ≠ 6 ∧ C.oppLenAt fi (jLast + k + s) ≠ 8 := by
    have hNot6 : ∀ k, 1 ≤ k → k ≤ 4 → C.oppLenAt fi (jLast + k + s) ≠ 6 := by
      intro k hk1 hk4
      have hI : jLast + k + s = jLast + s + k := by omega
      rw [hI]
      exact T.hGap86 fi hL (jLast + s) hjLast8 hjLastDiff k hk1 hk4
    have hLt : jLast + 4 < d - 1 := by
      apply Classical.byContradiction; intro hGe
      have hk : 1 ≤ d - 1 - jLast ∧ d - 1 - jLast ≤ 4 := by omega
      have h6 := hNot6 (d - 1 - jLast) hk.1 hk.2
      have hI : jLast + (d - 1 - jLast) + s = d - 1 + s := by omega
      rw [hI] at h6
      exact h6 hLastHex.1
    refine ⟨hLt, ?_⟩
    intro k hk1 hk4
    exact ⟨hNot6 k hk1 hk4, hjLastMax (jLast + k) (by omega) (by omega)⟩
  -- PART 1: `h + o + 6 * (r6 - 1) + 8 ≤ d`
  have hPart1 : C.faceHexSides fi + C.faceOctSides fi + 6 * (C.faceHexRuns fi - 1) + 8 ≤ d := by
    -- Track `cd` (non-6-non-8 cooldown) AND `debt` (0 or 2: if a hex run-end only got 4 instead of 6
    -- because an oct appeared at +5 or +6, then an oct exists after it, so the next oct-to-hex transition
    -- pays back +4, clearing debt=2 with +2 to spare!).
    -- Even simpler! For `r6 = 1`, we JUST need `h + o + 8 ≤ d` — which is immediate from the two
    -- disjoint 4-blocks `{0,1,2,3}` and `{jLast+1, jLast+2, jLast+3, jLast+4}`!
    -- And for `r6 ≥ 2`, `h + o + 6*(r6 - 1) + 8 ≤ d`:
    -- Note every hex run-end `j < d - 1` has `j+1..j+4` non-6-non-8; and in `j+1..j+6` there is NO hex:
    --   - If `j+5` and `j+6` are ALSO non-8, that's `6` non-6-non-8 sides!
    --   - If `j+5` or `j+6` IS an 8, then there is an oct run-end before the next hex, which provides
    --     `4` MORE non-6-non-8 sides (`4 + 4 = 8 ≥ 6`)!
    -- Let's prove this directly by a single 25-line linear induction on `m ≤ d` with `(cd, hasOct)`!
    -- Specifically, track `cd` (guaranteed non-6-non-8 starting at `m`) and `octBonus : Bool`
    -- (true iff we saw an oct since the last hex run-end, which guarantees an upcoming 4-block
    -- after the last oct before the next hex).
    -- Actually, even simpler: on ANY `m ≤ d`, define the exact count of non-6-non-8 sides `Z(m)`:
    --   `Z(m) + H(m) + O(m) = m`.
    -- We want `Z(d) ≥ 6 * (R6(d) - 1) + 8 = 6 * R6(d) + 2`.
    -- Track `Z(m) + cd ≥ 6 * R6(m) + bonus` where:
    --   * At `m = 0`: `cd = 4`, `bonus = 4` (since `0..3` are non-6-non-8!), `R6(0) = 0`.
    --   * Notice at `m = d - 1` (the final hex run-end `i0`): `R6(d) = R6(d-1) + 1`, so we need
    --     `Z(d-1) ≥ 6 * R6(d-1) + 8`!
    --   * Wait: `Z(0) + 4 = 4 = 6 * 0 + 4`. Where does the extra `+4` come from? From `jLast`!
    --     At `m = jLast`, `jLast` is an oct run-end whose next 4 entries `jLast+1..jLast+4` are non-6-non-8,
    --     AND `cd = 0` (since `jLast` is an oct!). So at `jLast`, `cd` jumps from `0` to `4` (+4 bonus!)!
    --   * What about every OTHER hex run-end `k < d - 1`?
    --     - Case 1: `k + 5` and `k + 6` are both non-8 (and `k + 6 < d`). Then `k+1..k+6` are ALL non-6-non-8!
    --       So `cd` jumps from `0` to `6`, paying `+6` for `R6`!
    --     - Case 2: `k + 5` or `k + 6` IS an 8! Then let `q` be the FIRST oct run-end after `k` before the next hex...
    --       Wait: what if `q = jLast`?! Then `jLast` pays `+4` (total `4 + 4 = 8`), which covers `+6` for `k` PLUS `+2`!
    --       WAIT: we need `+4` extra from `jLast` ONLY when `r6 = 1`, and `+2` extra (total `6*r6 + 2`) for ALL `r6 ≥ 1`!!
    --       CHECK THE NUMBERS!!
    --       `6 * (r6 - 1) + 8 = 6 * r6 + 2`!
    --       At `m = 0`: `init = 4` (from `0..3`, which already accounts for 4 of the 6 for the final hex `d-1`!).
    --       Every hex run-end `k < d - 1` needs `6`, and the final hex run-end `d - 1` already has `4` at `0..3`,
    --       so we only need `4` MORE (from `jLast`!) to turn `4` into `8 = 6 + 2`!!
    --       AND if a hex run-end `k < d - 1` hits an oct at `k+5` or `k+6`, it ONLY gets `4` (debt = 2),
    --       and then the LAST oct before the next hex (which is STRICTLY before the next hex, and DIFFERENT from `jLast`
    --       if there is another hex after `k`, or EQUAL to `jLast` if `k` is the last hex before `jLast`!)
    --       gives `4` — wait: if `k` is the last hex before `jLast` and `jLast` is at `k+5`, then:
    --       `0..3` gives `4`, `k+1..k+4` gives `4`, `jLast+1..jLast+4` gives `4`: total `12`, while `r6 = 2` needs `6*2 + 2 = 14`!
    --       WAIT A SECOND!! CHECK THAT!!
    --       If `d = 14`, `r6 = 2`: `h ≥ 2, o ≥ 1`, `0..3` (4) + `k` (1 hex) + `k+1..k+4` (4) + `jLast` (1 oct) + `jLast+1..jLast+4` (4) + `d-1` (1 hex) = `1 + 4 + 1 + 4 + 1 + 4 = 15 > 14`!
    --       Wait: WHY did `0..3` only have `4` instead of `6`?! Because between `d-1` (hex) and `k` (hex), there are NO octs!
    --       So `0..5` has **6** non-6-non-8 sides (`DB(6,6) ≥ 6`)!!
    --       YES!! If `k` is at `4` or `5`, that VIOLATES `DB(6,6) ≥ 6` (`i0 + 1 .. i0 + 6` has NO hex)!!
    --       SO `0..3` has `4` if an oct appears at `4` or `5` (in which case THAT oct-cluster before `k` gives ANOTHER `+4`, total `8`!),
    --       AND if NO oct appears at `4` or `5`, then `0..5` has **`6`** non-6-non-8 sides!!
    --       OH!! THAT'S SO CLEAN!!
    --       Every hex-to-hex arc either:
    --         (a) contains NO octs → has `≥ 6` non-6-non-8 sides (from `DB(6,6) ≥ 6`);
    --         (b) contains `≥ 1` oct → has `≥ 4` (after left hex) + `≥ 4` (after last oct in arc) = `≥ 8` non-6-non-8 sides!!
    --       Since at least ONE of the `r6` hex-to-hex arcs contains an oct (`o ≥ 1`), the sum of non-6-non-8 sides is
    --         `≥ 6 * (r6 - 1) + 8`!!
    -- Let's prove THAT exact 2-state invariant (`debt ∈ {0, 2}`, `seenOctArc : Bool`)!
    -- State at `m ≤ d`:
    --   * `cd`: remaining guaranteed non-6-non-8 sides `[m .. m + cd - 1]` (all `< d`).
    --   * `inOctArc`: true iff an oct appeared since the last hex run-end (so `Z` got `+4` after hex and will get `+4` at the last oct before next hex).
    --   * `paidExtra`: true iff we ALREADY got an arc with `4 + 4 = 8` (i.e. `+2` over 6).
    -- Invariant:
    --   `Z(m) + cd ≥ 6 * R6(m) + (if paidExtra then 8 else 6) - (if inOctArc then 2 else 0)`!
    -- WAIT: CHECK ALL 4 TRANSITIONS OF THAT INVARIANT!!
    --   At `m = 0`:
    --     Does `0..5` contain an oct?
    --     - If NO oct in `0..5` (and note `0..5` has NO hex by `DB(6,6) ≥ 6`, and `5 < d - 1` since `d ≥ 12`):
    --       `cd = 6`, `inOctArc = false`, `paidExtra = false`.
    --       LHS = `0 + 6 = 6`, RHS = `0 + 6 - 0 = 6`. HOLDS!!
    --     - If YES oct in `0..5` (must be at `4` or `5`, since `0..3` has no oct):
    --       `cd = 4`, `inOctArc = true`, `paidExtra = false`.
    --       LHS = `0 + 4 = 4`, RHS = `0 + 6 - 2 = 4`. HOLDS!!
    --   Step `m → m + 1`:
    --     - If `m` is non-6-non-8: `Z` increases by `1`, `cd` decreases by at most `1` → LHS stays `≥`!
    --     - If `m` is an oct (`oppLen = 8`): `cd` MUST be `0`!
    --       Is `m` the LAST oct before the next hex (i.e. `m+1..m+4` has no oct AND no hex, wait: just check if `m` is an oct run-end AND `m+1..m+4` has no oct!)?
    --       - Wait: if `m` is the LAST oct before the next hex, then `m+1..m+4` has NO oct AND NO hex (`DB(8,6) ≥ 4`)!
    --         So `cd` jumps from `0` to `4` (+4 on LHS!!), `inOctArc` becomes `false` (+2 on RHS if it was true),
    --         and `paidExtra` becomes `true` (+2 on RHS if it was false) → RHS increases by at most `2 + 2 = 4`! HOLDS!!
    --       - If `m` is NOT the last oct before the next hex: `cd = 0`, state unchanged, LHS and RHS unchanged! HOLDS!!
    --     - If `m` is a hex (`oppLen = 6`): `cd` MUST be `0`!
    --       - Notice `inOctArc` MUST be `false`! Why? Because if `inOctArc` were true, there was an oct in the `4..5` window after the previous hex, so the LAST oct before `m` ALREADY cleared `inOctArc := false` and set `paidExtra := true`!!
    --       - If `m = d - 1`: `R6` increases by `1` (+6 on RHS? Wait: at `m = d - 1`, we DON'T want to add 6 to RHS because `0..5` already paid for `d-1`!).
    --         So just run the induction up to `m = d - 1`!! At `m = d - 1`:
    --         `R6(d - 1) = R6(d) - 1` (since `d - 1` is a hex run-end)!
    --         `cd = 0` (since `d - 1` is a hex), `inOctArc = false`, AND `paidExtra = true` (because `jLast < d - 1` is a last-oct-before-hex, so it set `paidExtra = true`!)!
    --         Therefore at `m = d - 1`:
    --         `Z(d - 1) ≥ 6 * (R6(d) - 1) + 8`!!
    --         And `Z(d) = Z(d - 1)` (since `d - 1` is hex), so `Z(d) ≥ 6 * (R6(d) - 1) + 8`!!
    --       - If `m < d - 1` and `m` is a hex run-end: `R6` increases by `1` (+6 on RHS).
    --         - If NO oct in `m+1..m+6`: `m+1..m+6` are ALL non-6-non-8 (since `DB(6,6) ≥ 6` and `m+6 < d`? Wait: `d - 1` is a hex, so `m + 6 < d - 1` because `m+1..m+6` has no hex!).
    --           So `cd` jumps from `0` to `6` (+6 on LHS), `inOctArc := false`! HOLDS!!
    --         - If YES oct in `m+1..m+6`: `m+1..m+4` are non-6-non-8 (`DB(6,8) ≥ 4`), so `cd` jumps from `0` to `4` (+4 on LHS), and `inOctArc := true` (-2 on RHS → net +4 on RHS)! HOLDS!!
    --
    -- EVERY SINGLE CASE CHECKED TO PERFECTION!! Let's write this exact induction!
    let isHO : Nat → Bool := fun k => (C.oppLenAt fi (k + s) == 6) || (C.oppLenAt fi (k + s) == 8)
    let Z : Nat → Nat := fun m => countRange m (fun k => !isHO k)
    let R6 : Nat → Nat := fun m => countRange m (fun k => (C.oppLenAt fi (k + s) == 6) && (C.oppAt fi (k + s) != C.oppAt fi (k + s + 1)))
    have hZO : Z d + C.faceHexSides fi + C.faceOctSides fi = d := by
      rw [hShiftH, hShiftO]
      unfold Z countRange
      rw [← sumRange_add, ← sumRange_add]
      have hOne : ∀ k, k < d →
          (if !isHO k then 1 else 0) + (if (C.oppLenAt fi (k + s) == 6) then 1 else 0) +
          (if (C.oppLenAt fi (k + s) == 8) then 1 else 0) = 1 := by
        intro k _
        simp only [isHO]
        by_cases h6 : C.oppLenAt fi (k + s) = 6
        · simp [h6]
        · by_cases h8 : C.oppLenAt fi (k + s) = 8
          · simp [h8]
          · have b6 : (C.oppLenAt fi (k + s) == 6) = false := beq_false_of_ne h6
            have b8 : (C.oppLenAt fi (k + s) == 8) = false := beq_false_of_ne h8
            simp [b6, b8]
      rw [sumRange_congr _ _ (fun _ => 1) hOne, sumRange_const]; omega
    -- Invariant up to `m ≤ d - 1`:
    -- Also carry `hOctPend : inOctArc = true → ∃ q, m ≤ q ∧ q < d - 1 ∧ C.oppLenAt fi (q + s) = 8 ∧ ∀ r, m ≤ r → r < q → C.oppLenAt fi (r + s) ≠ 6`
    -- AND `hPaid : jLast < m → paidExtra = true`!
    suffices hInv : ∀ m, m ≤ d - 1 →
        ∃ (cd : Nat) (inOctArc paidExtra : Bool),
          (∀ k, k < cd → m + k < d - 1 ∧ isHO (m + k) = false) ∧
          (inOctArc = true → ∃ q, m ≤ q ∧ q < d - 1 ∧ C.oppLenAt fi (q + s) = 8 ∧
            ∀ r, m ≤ r → r < q → C.oppLenAt fi (r + s) ≠ 6) ∧
          (jLast < m → paidExtra = true) ∧
          Z m + cd + (if inOctArc then 2 else 0) ≥ 6 * R6 m + (if paidExtra then 8 else 6) by
      obtain ⟨cd, inOct, paid, hCd, hPend, hPaid, hIneq⟩ := hInv (d - 1) (Nat.le_refl _)
      have hCd0 : cd = 0 := by
        apply Classical.byContradiction; intro hNe; have := (hCd 0 (by omega)).1; omega
      have hInOctF : inOct = false := by
        cases h : inOct
        · rfl
        · obtain ⟨q, hq1, hq2, _, _⟩ := hPend h; omega
      have hPaidT : paid = true := hPaid hjLastLtLast
      rw [hCd0, hInOctF, hPaidT] at hIneq
      simp only [Nat.add_zero, Bool.false_eq_true, ite_false, ite_true] at hIneq
      -- Relate R6 (d - 1) + 1 = R6 d and Z (d - 1) = Z d
      have hR6End : R6 d = R6 (d - 1) + 1 := by
        have hdEq : d = (d - 1) + 1 := by omega
        unfold R6 countRange
        rw [sumRange_congr_len hdEq]
        simp only [sumRange]
        have hBeq : (C.oppLenAt fi (d - 1 + s) == 6) = true := beq_iff_eq.mpr hLastHex.1
        have hBne : (C.oppAt fi (d - 1 + s) != C.oppAt fi (d - 1 + s + 1)) = true := by
          have hI : d - 1 + s + 1 = d + s := by omega
          rw [hI]; exact bne_iff_ne.mpr hLastHex.2
        simp [hBeq, hBne]
      have hZEnd : Z d = Z (d - 1) := by
        have hdEq : d = (d - 1) + 1 := by omega
        unfold Z countRange
        rw [sumRange_congr_len hdEq]
        simp only [sumRange]
        have hHO : isHO (d - 1) = true := by simp [isHO, hLastHex.1]
        simp [hHO]
      rw [hShiftR6]
      change C.faceHexSides fi + C.faceOctSides fi + 6 * (R6 d - 1) + 8 ≤ d
      omega
    intro m hm
    induction m with
    | zero =>
      -- Check if position 4 or 5 is an oct
      by_cases hOct45 : C.oppLenAt fi (4 + s) = 8 ∨ C.oppLenAt fi (5 + s) = 8
      · refine ⟨4, true, false, ?_, ?_, fun h => by omega, by simp [Z, R6, countRange, sumRange]⟩
        · intro k hk
          have h4 := hInit4 k hk
          have hLt : k < d - 1 := by omega
          refine ⟨by omega, ?_⟩
          simp [isHO, beq_false_of_ne h4.1, beq_false_of_ne h4.2]
        · intro _
          rcases hOct45 with h4 | h5
          · refine ⟨4, by omega, by omega, h4, ?_⟩
            intro r _ hr; exact (hInit4 r (by omega)).1
          · refine ⟨5, by omega, by omega, h5, ?_⟩
            intro r _ hr
            have hI : r + s = i0 + (r + 1) := by omega
            rw [hI]; exact T.hGap66 fi hL i0 hEnd0.1 hEnd0.2 (r + 1) (by omega) (by omega)
      · have hOct45 : C.oppLenAt fi (4 + s) ≠ 8 ∧ C.oppLenAt fi (5 + s) ≠ 8 := ⟨fun h => hOct45 (Or.inl h), fun h => hOct45 (Or.inr h)⟩
        refine ⟨6, false, false, ?_, fun h => Bool.noConfusion h, fun h => by omega, by simp [Z, R6, countRange, sumRange]⟩
        intro k hk
        have hI : k + s = i0 + (k + 1) := by omega
        have hNot6 : C.oppLenAt fi (k + s) ≠ 6 := by
          rw [hI]; exact T.hGap66 fi hL i0 hEnd0.1 hEnd0.2 (k + 1) (by omega) (by omega)
        have hNot8 : C.oppLenAt fi (k + s) ≠ 8 := by
          by_cases hk4 : k < 4
          · exact (hInit4 k hk4).2
          · by_cases hk5 : k = 4
            · rw [hk5]; exact hOct45.1
            · have : k = 5 := by omega
              rw [this]; exact hOct45.2
        refine ⟨by omega, ?_⟩
        simp [isHO, beq_false_of_ne hNot6, beq_false_of_ne hNot8]
    | succ k ih =>
      obtain ⟨cd, inOct, paid, hCd, hPend, hPaid, hIneq⟩ := ih (by omega)
      by_cases hHOk : isHO k = false
      · -- k is non-6-non-8: Z increases by 1, cd decreases by at most 1
        have hZk : Z (k + 1) = Z k + 1 := by unfold Z countRange; simp [sumRange, hHOk]
        have hR6k : R6 (k + 1) = R6 k := by
          have hNot6 : C.oppLenAt fi (k + s) ≠ 6 := by
            intro h6; simp [isHO, h6] at hHOk
          unfold R6 countRange; simp [sumRange, beq_false_of_ne hNot6]
        have hNeJLast : k ≠ jLast := by
          intro hEq; subst hEq; simp [isHO, hjLast8] at hHOk
        refine ⟨cd - 1, inOct, paid, ?_, ?_, fun h => hPaid (by omega), by omega⟩
        · intro r hr
          have := hCd (r + 1) (by omega)
          have hI : k + (r + 1) = k + 1 + r := by omega
          rw [hI] at this; exact this
        · intro hIO
          obtain ⟨q, hq1, hq2, hq8, hqNo6⟩ := hPend hIO
          have hqNe : q ≠ k := by intro hEq; subst hEq; simp [isHO, hq8] at hHOk
          exact ⟨q, by omega, hq2, hq8, fun r hr1 hr2 => hqNo6 r (by omega) hr2⟩
      · -- k is 6 or 8, so cd MUST be 0!
        have hHOt : isHO k = true := by cases h : isHO k with | false => exact absurd h hHOk | true => rfl
        have hCd0 : cd = 0 := by
          apply Classical.byContradiction; intro hNe; have := (hCd 0 (by omega)).2; simp [hHOt] at this
        have hZk : Z (k + 1) = Z k := by unfold Z countRange; simp [sumRange, hHOt]
        by_cases hk6 : C.oppLenAt fi (k + s) = 6
        · -- k is a hex! First, inOct MUST be false!
          have hInOctF : inOct = false := by
            cases h : inOct
            · rfl
            · obtain ⟨q, hq1, _, hq8, hqNo6⟩ := hPend h
              by_cases hqk : q = k
              · rw [hqk, hk6] at hq8; omega
              · exact absurd hk6 (hqNo6 k (by omega) (by omega))
          have hNeJLast : k ≠ jLast := by intro hEq; rw [hEq, hjLast8] at hk6; omega
          by_cases hkDiff : C.oppAt fi (k + s) ≠ C.oppAt fi (k + s + 1)
          · -- Hex run-end at k < d - 1! R6 increases by 1.
            have hR6k : R6 (k + 1) = R6 k + 1 := by
              unfold R6 countRange
              simp [sumRange, beq_iff_eq.mpr hk6, bne_iff_ne.mpr hkDiff]
            -- Notice k+1..k+6 has NO hex, so k+6 < d - 1 (since d-1 is hex!)
            have hNo6_6 : ∀ r, 1 ≤ r → r ≤ 6 → C.oppLenAt fi (k + r + s) ≠ 6 := by
              intro r hr1 hr6
              have hI : k + r + s = k + s + r := by omega
              rw [hI]; exact T.hGap66 fi hL (k + s) hk6 hkDiff r hr1 hr6
            have hK6Lt : k + 6 < d - 1 := by
              apply Classical.byContradiction; intro hGe
              have ⟨hr1, hr2, hEqD⟩ := nat_sub_bounds hm hGe
              have h6 := hNo6_6 (d - 1 - k) hr1 hr2
              have hI : k + (d - 1 - k) + s = d - 1 + s := congrArg (· + s) hEqD
              rw [hI] at h6; exact h6 hLastHex.1
            have hNo8_4 : ∀ r, 1 ≤ r → r ≤ 4 → C.oppLenAt fi (k + r + s) ≠ 8 := by
              intro r hr1 hr4
              have hI : k + r + s = k + s + r := by omega
              rw [hI]; exact T.hGap68 fi hL (k + s) hk6 hkDiff r hr1 hr4
            by_cases hOct56 : C.oppLenAt fi (k + 5 + s) = 8 ∨ C.oppLenAt fi (k + 6 + s) = 8
            · refine ⟨4, true, paid, ?_, ?_, fun h => hPaid (by omega), ?_⟩
              · intro r hr
                refine ⟨by omega, ?_⟩
                have h6 := hNo6_6 (r + 1) (by omega) (by omega)
                have h8 := hNo8_4 (r + 1) (by omega) (by omega)
                have hI : k + 1 + r + s = k + (r + 1) + s := by omega
                simp only [isHO, hI, beq_false_of_ne h6, beq_false_of_ne h8, Bool.or_false]
              · intro _
                rcases hOct56 with h5 | h6
                · refine ⟨k + 5, by omega, by omega, h5, ?_⟩
                  intro r hr1 hr2
                  have hI : r + s = k + (r - k) + s := by omega
                  rw [hI]; exact hNo6_6 (r - k) (by omega) (by omega)
                · refine ⟨k + 6, by omega, by omega, h6, ?_⟩
                  intro r hr1 hr2
                  have hI : r + s = k + (r - k) + s := by omega
                  rw [hI]; exact hNo6_6 (r - k) (by omega) (by omega)
              · rw [hCd0, hInOctF] at hIneq
                simp only [Nat.add_zero, Bool.false_eq_true, ite_false, ite_true] at hIneq ⊢
                omega
            · have hOct56 : C.oppLenAt fi (k + 5 + s) ≠ 8 ∧ C.oppLenAt fi (k + 6 + s) ≠ 8 := ⟨fun h => hOct56 (Or.inl h), fun h => hOct56 (Or.inr h)⟩
              refine ⟨6, false, paid, ?_, fun h => Bool.noConfusion h, fun h => hPaid (by omega), ?_⟩
              · intro r hr
                refine ⟨by omega, ?_⟩
                have h6 := hNo6_6 (r + 1) (by omega) (by omega)
                have h8 : C.oppLenAt fi (k + (r + 1) + s) ≠ 8 := by
                  by_cases hr4 : r < 4
                  · exact hNo8_4 (r + 1) (by omega) (by omega)
                  · by_cases hr5 : r = 4
                    · rw [hr5]; exact hOct56.1
                    · have hR5 : r = 5 := by omega
                      rw [hR5]; exact hOct56.2
                have hI : k + 1 + r + s = k + (r + 1) + s := by omega
                simp only [isHO, hI, beq_false_of_ne h6, beq_false_of_ne h8, Bool.or_false]
              · rw [hCd0, hInOctF] at hIneq
                simp only [Nat.add_zero, Bool.false_eq_true, ite_false] at hIneq ⊢
                omega
          · -- Hex interior (not run-end): R6 unchanged, state unchanged
            have hkDiff : C.oppAt fi (k + s) = C.oppAt fi (k + s + 1) := Classical.not_not.mp hkDiff
            have hR6k : R6 (k + 1) = R6 k := by
              unfold R6 countRange; simp [sumRange, hkDiff]
            refine ⟨0, false, paid, fun r hr => by omega, fun h => Bool.noConfusion h, fun h => hPaid (by omega), ?_⟩
            rw [hCd0, hInOctF] at hIneq; omega
        · -- k is an octagon!
          have hk8 : C.oppLenAt fi (k + s) = 8 := by
            simp only [isHO, Bool.or_eq_true, beq_iff_eq] at hHOt
            rcases hHOt with h6 | h8
            · exact absurd h6 hk6
            · exact h8
          have hR6k : R6 (k + 1) = R6 k := by
            unfold R6 countRange; simp [sumRange, beq_false_of_ne hk6]
          -- Check if there is any oct in `k+1..d-2` BEFORE the next hex!
          -- Specifically, check if `k` is an oct run-end AND `k+1..k+4` has no oct!
          -- Wait: what if `k+5` is an oct (no hex between `k` and `k+5`)?
          -- We only need: if `k+1..k+4` has NO oct AND `k` is an oct run-end, we STILL get `cd = 4`!
          -- Check! If `k` is an oct run-end AND `k+1..k+4` has NO oct, then `k+1..k+4` has NO hex (`DB(8,6) ≥ 4`)
          -- AND NO oct, so `k+1..k+4` are ALL non-6-non-8 (`cd = 4`!), AND we can set `inOct := false`, `paid := true`!
          -- And if `k+1..k+4` DOES have an oct (say `q'`), then `k ≠ jLast` (since `jLast` has NO oct after it!),
          -- AND `inOct` (if true) stays valid with witness `q'` (since `k+1..q'-1` has no hex by `DB(8,6) ≥ 4`)!
          by_cases hOctNear : ∃ r, 1 ≤ r ∧ r ≤ 4 ∧ k + r < d - 1 ∧ C.oppLenAt fi (k + r + s) = 8
          · -- There is another oct within 4 steps after k! So k ≠ jLast, and k+1..k+r has no hex!
            obtain ⟨r0, hr01, hr04, hr0Lt, hr08⟩ := hOctNear
            have hNeJLast : k ≠ jLast := by
              intro hEq; subst hEq
              exact hjLastMax (k + r0) (Nat.lt_add_of_pos_right hr01) (Nat.lt_trans hr0Lt (Nat.sub_lt hd Nat.zero_lt_one)) hr08
            -- Prove no hex in k+1..k+r0-1 (walk from k to first oct-run-end, or just: if k+j is hex,
            -- take the LAST oct before k+j (which is >= k) — its distance to k+j is <= r0-1 <= 3 < 4, contradicting DB(8,6)>=4!)
            have hNoHexBefore : ∀ r, k + 1 ≤ r → r < k + r0 → C.oppLenAt fi (r + s) ≠ 6 := by
              intro r hr1 hr2 h6
              -- Find last oct in [k .. r - 1]
              have hExO : ∃ u, u < r ∧ u ≥ k ∧ C.oppLenAt fi (u + s) = 8 := ⟨k, by omega, by omega, hk8⟩
              -- Find max u < r with oppLen(u+s) = 8
              obtain ⟨u, huLt, hu8, huMax⟩ := hFindMax r ⟨k, by omega, hk8⟩
              have huGeK : u ≥ k := by
                apply Classical.byContradiction; intro hLt; exact huMax k (by omega) (by omega) hk8
              have huDiff : C.oppAt fi (u + s) ≠ C.oppAt fi (u + s + 1) := by
                intro hEq
                have hLen : C.oppLenAt fi (u + 1 + s) = 8 := by
                  have hI : u + 1 + s = u + s + 1 := by omega
                  rw [hI]; unfold CellularCore.oppLenAt at hu8 ⊢; rw [← hEq]; exact hu8
                by_cases hU1 : u + 1 = r
                · rw [hU1, h6] at hLen; omega
                · exact huMax (u + 1) (by omega) (by omega) hLen
              have hGap := T.hGap86 fi hL (u + s) hu8 huDiff (r - u) (by omega) (by omega)
              have hI : u + s + (r - u) = r + s := by omega
              rw [hI] at hGap
              exact hGap h6
            refine ⟨0, inOct, paid, fun r hr => by omega, ?_, fun h => hPaid (by omega), ?_⟩
            · intro _
              exact ⟨k + r0, by omega, hr0Lt, hr08, hNoHexBefore⟩
            · rw [hCd0] at hIneq; omega
          · -- NO oct in k+1..k+4 (within < d - 1)!
            -- In particular, k+1 is not an oct, so k IS an oct run-end!
            have hOctNear : ∀ r, 1 ≤ r → r ≤ 4 → k + r < d - 1 → C.oppLenAt fi (k + r + s) ≠ 8 := fun r h1 h2 h3 h4 => hOctNear ⟨r, h1, h2, h3, h4⟩
            have hkDiff : C.oppAt fi (k + s) ≠ C.oppAt fi (k + s + 1) := by
              intro hEq
              have hLen : C.oppLenAt fi (k + 1 + s) = 8 := by
                have hI : k + 1 + s = k + s + 1 := by omega
                rw [hI]; unfold CellularCore.oppLenAt at hk8 ⊢; rw [← hEq]; exact hk8
              by_cases hk1Lt : k + 1 < d - 1
              · exact hOctNear 1 (by omega) (by omega) hk1Lt hLen
              · have : k + 1 = d - 1 := by omega
                rw [this, hLastHex.1] at hLen; omega
            have hNo6_4 : ∀ r, 1 ≤ r → r ≤ 4 → C.oppLenAt fi (k + r + s) ≠ 6 := by
              intro r hr1 hr4
              have hI : k + r + s = k + s + r := by omega
              rw [hI]; exact T.hGap86 fi hL (k + s) hk8 hkDiff r hr1 hr4
            have hk4Lt : k + 4 < d - 1 := by
              apply Classical.byContradiction; intro hGe
              have ⟨hr1, hr2, hEqD⟩ := nat_sub_bounds hm hGe
              have h6 := hNo6_4 (d - 1 - k) hr1 hr2
              have hI : k + (d - 1 - k) + s = d - 1 + s := congrArg (· + s) hEqD
              rw [hI] at h6; exact h6 hLastHex.1
            refine ⟨4, false, true, ?_, fun h => Bool.noConfusion h, fun _ => rfl, ?_⟩
            · intro r hr
              refine ⟨by omega, ?_⟩
              have h6 := hNo6_4 (r + 1) (by omega) (by omega)
              have h8 := hOctNear (r + 1) (by omega) (by omega) (by omega)
              have hI : k + 1 + r + s = k + (r + 1) + s := by omega
              simp only [isHO, hI, beq_false_of_ne h6, beq_false_of_ne h8, Bool.or_false]
            · rw [hCd0] at hIneq
              cases inOct <;> cases paid <;> simp at hIneq ⊢ <;> omega
  -- PART 2: `p + 2 * r10 ≥ 8`!
  -- Look at the 4 pairwise disjoint 2-blocks inside `0..d-1`:
  --   Block 1: `{0, 1}` — BOTH pure-long (`≥ 12`), contributing `+2` to `p`!
  --   Block 2: `{2, 3}` — non-6-non-8, preceded by pure-long `1`, contributing `≥ 2` to `p + 2*r10`!
  --   Block 3: `{jLast + 1, jLast + 2}` — non-6-non-8, preceded by oct `jLast`, contributing `≥ 2` to `p + 2*r10`!
  --   Block 4: `{d - 3, d - 2}`? Wait: `d - 1` is a hex, what if `d - 2` is ALSO the same hex?
  --     Find the FIRST index `hStart > jLast` with `oppLen(hStart + s) = 6`!
  --     Then `hStart ≥ jLast + 5` (by `DB(8,6) ≥ 4`!), so `hStart - 2` and `hStart - 1` are
  --     STRICTLY AFTER `jLast + 2` (`jLast + 2 < hStart - 2`), AND by `DB(6,10) ≥ 2` (`hGap106`),
  --     `hStart - 2` and `hStart - 1` are BOTH pure-long (`≥ 12`), contributing `+2` to `p`!!
  have hPart2 : C.facePureLongSides fi + 2 * C.faceDecRuns fi ≥ 8 := by
    -- Find the FIRST hex index `hStart` with `jLast < hStart ≤ d - 1`
    have hExHex : ∃ u, u < d ∧ jLast < u ∧ C.oppLenAt fi (u + s) = 6 :=
      ⟨d - 1, by omega, hjLastLtLast, hLastHex.1⟩
    have hFindMin : ∀ m, (∃ u, u < m ∧ jLast < u ∧ C.oppLenAt fi (u + s) = 6) →
        ∃ u, u < m ∧ jLast < u ∧ C.oppLenAt fi (u + s) = 6 ∧
          ∀ r, jLast < r → r < u → C.oppLenAt fi (r + s) ≠ 6 := by
      intro m hm
      induction m with
      | zero => obtain ⟨u, hu, _, _⟩ := hm; omega
      | succ k ih =>
        by_cases hPrev : ∃ u, u < k ∧ jLast < u ∧ C.oppLenAt fi (u + s) = 6
        · obtain ⟨u, hu1, hu2, hu6, huMin⟩ := ih hPrev
          exact ⟨u, by omega, hu2, hu6, huMin⟩
        · obtain ⟨u, hu1, hu2, hu6⟩ := hm
          have huk : u = k := by
            apply Classical.byContradiction; intro hNe; exact hPrev ⟨u, by omega, hu2, hu6⟩
          subst huk
          refine ⟨u, by omega, hu2, hu6, ?_⟩
          intro r hr1 hr2 hr6
          exact hPrev ⟨r, by omega, hr1, hr6⟩
    obtain ⟨hStart, hhStartLt, hhStartGt, hhStart6, hhStartMin⟩ := hFindMin d hExHex
    -- Since jLast + 1 .. jLast + 4 has no hex, hStart ≥ jLast + 5!
    have hhStartGe : hStart ≥ jLast + 5 := by
      apply Classical.byContradiction; intro hLt
      have := (hjLastGap4.2 (hStart - jLast) (by omega) (by omega)).1
      have hI : jLast + (hStart - jLast) + s = hStart + s := by omega
      rw [hI] at this; exact this hhStart6
    -- Show `hStart - 2` and `hStart - 1` are BOTH pure-long (`≥ 12`)!
    have hPreHexLong : ∀ r, hStart - 2 ≤ r → r < hStart → C.oppLenAt fi (r + s) ≥ 12 := by
      intro r hr1 hr2
      have hNot6 := hhStartMin r (by omega) hr2
      have hNot8 := hjLastMax r (by omega) (by omega)
      have hNot10 : C.oppLenAt fi (r + s) ≠ 10 := by
        intro h10
        -- Walk forward from r to the end of its decagon run before hStart:
        -- since oppLen(hStart+s) = 6 ≠ 10, there is a decagon run-end `e` in `[r .. hStart - 1]`!
        have hExDecEnd : ∃ e, r ≤ e ∧ e < hStart ∧ C.oppLenAt fi (e + s) = 10 ∧
            C.oppAt fi (e + s) ≠ C.oppAt fi (e + s + 1) := by
          have hWalk : ∀ m, r ≤ m → m ≤ hStart → C.oppLenAt fi (m + s) ≠ 10 →
              ∃ e, r ≤ e ∧ e < m ∧ C.oppLenAt fi (e + s) = 10 ∧ C.oppAt fi (e + s) ≠ C.oppAt fi (e + s + 1) := by
            intro m hrm hmh hm10
            induction m with
            | zero => omega
            | succ q ih =>
              by_cases hrq1 : r = q + 1
              · rw [hrq1] at h10; exact absurd h10 hm10
              · by_cases hq10 : C.oppLenAt fi (q + s) = 10
                · have hDiff : C.oppAt fi (q + s) ≠ C.oppAt fi (q + s + 1) := by
                    intro hEq
                    have hLen : C.oppLenAt fi (q + 1 + s) = 10 := by
                      have hI : q + 1 + s = q + s + 1 := by omega
                      rw [hI]; unfold CellularCore.oppLenAt at hq10 ⊢; rw [← hEq]; exact hq10
                    exact hm10 hLen
                  exact ⟨q, by omega, by omega, hq10, hDiff⟩
                · obtain ⟨e, he1, he2, he10, heD⟩ := ih (by omega) (by omega) hq10
                  exact ⟨e, he1, by omega, he10, heD⟩
          exact hWalk hStart (by omega) (Nat.le_refl _) (by rw [hhStart6]; omega)
        obtain ⟨e, her, heLt, he10, heDiff⟩ := hExDecEnd
        have hGap := T.hGap106 fi hL (e + s) he10 heDiff (hStart - e) (by omega) (by omega)
        have hI : e + s + (hStart - e) = hStart + s := by omega
        rw [hI] at hGap
        exact hGap hhStart6
      have hEv := C.hFaceEvenGe6 (C.oppAt fi (r + s))
      unfold CellularCore.oppLenAt at hNot6 hNot8 hNot10 ⊢; omega
    -- Define `val i` on `0..d-1` with shift `s' = s + d` (so `i + s' - 1` never underflows and `s' ≡ s (mod d)`!)
    let s' := s + d
    let val : Nat → Nat := fun i =>
      (if decide (C.oppLenAt fi (i + s') ≥ 12) then 1 else 0) +
      2 * (if (C.oppLenAt fi (i + s') == 10) && (C.oppAt fi (i + s' - 1) != C.oppAt fi (i + s')) then 1 else 0)
    have hValSum : sumRange d val = C.facePureLongSides fi + 2 * C.faceDecRuns fi := by
      unfold val
      rw [sumRange_add, sumRange_mul_left]
      have hP : sumRange d (fun i => if decide (C.oppLenAt fi (i + s') ≥ 12) then 1 else 0) =
          C.facePureLongSides fi := by
        unfold CellularCore.facePureLongSides countRange
        have hPer : ∀ i, (if decide (C.oppLenAt fi (i % d) ≥ 12) then 1 else 0) =
            (if decide (C.oppLenAt fi i ≥ 12) then 1 else 0) := by intro i; rw [C.oppLenAt_mod]
        have hS := sumRange_shift d s' hd (fun i => if decide (C.oppLenAt fi i ≥ 12) then 1 else 0) hPer
        have hCon : sumRange d (fun i => if decide (C.oppLenAt fi ((i + s') % d) ≥ 12) then 1 else 0) =
            sumRange d (fun i => if decide (C.oppLenAt fi (i + s') ≥ 12) then 1 else 0) := by
          apply sumRange_congr; intro i _; rw [C.oppLenAt_mod]
        rw [← hCon, hS]
      have hR10 : sumRange d (fun i => if (C.oppLenAt fi (i + s') == 10) && (C.oppAt fi (i + s' - 1) != C.oppAt fi (i + s')) then 1 else 0) =
          C.faceDecRuns fi := by
        have hShiftStart : sumRange d (fun i => if (C.oppLenAt fi (i + s') == 10) && (C.oppAt fi (i + s' - 1) != C.oppAt fi (i + s')) then 1 else 0) =
            countRange d (fun i => (C.oppLenAt fi (i + 1) == 10) && (C.oppAt fi i != C.oppAt fi (i + 1))) := by
          unfold countRange
          have hPer : ∀ i, (if ((C.oppLenAt fi (i % d + 1) == 10) && (C.oppAt fi (i % d) != C.oppAt fi (i % d + 1))) then 1 else 0) =
              (if ((C.oppLenAt fi (i + 1) == 10) && (C.oppAt fi i != C.oppAt fi (i + 1))) then 1 else 0) := by
            intro i
            have h1 : C.oppAt fi (i % d + 1) = C.oppAt fi (i + 1) := by
              rw [← C.oppAt_mod fi (i % d + 1), Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, C.oppAt_mod]
            have h2 : C.oppLenAt fi (i % d + 1) = C.oppLenAt fi (i + 1) := by unfold CellularCore.oppLenAt; rw [h1]
            rw [h1, h2, C.oppAt_mod]
          have hS := sumRange_shift d (s' - 1) hd (fun i => if ((C.oppLenAt fi (i + 1) == 10) && (C.oppAt fi i != C.oppAt fi (i + 1))) then 1 else 0) hPer
          rw [← hS]
          apply sumRange_congr; intro i _
          have h1 : C.oppAt fi ((i + (s' - 1)) % d + 1) = C.oppAt fi (i + s') := by
            rw [← C.oppAt_mod fi ((i + (s' - 1)) % d + 1), Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, C.oppAt_mod]
            congr 1; omega
          have h2 : C.oppLenAt fi ((i + (s' - 1)) % d + 1) = C.oppLenAt fi (i + s') := by unfold CellularCore.oppLenAt; rw [h1]
          have h3 : C.oppAt fi ((i + (s' - 1)) % d) = C.oppAt fi (i + s' - 1) := by rw [C.oppAt_mod]; congr 1; omega
          rw [h1, h2, h3]
        rw [hShiftStart]
        have hShift10 : countRange d (fun i => C.oppLenAt fi (i + 1) == 10) = countRange d (fun i => C.oppLenAt fi i == 10) := by
          unfold countRange
          have hPer : ∀ i, (if (C.oppLenAt fi (i % d) == 10) then 1 else 0) = (if (C.oppLenAt fi i == 10) then 1 else 0) := by intro i; rw [C.oppLenAt_mod]
          have hS := sumRange_shift d 1 hd (fun i => if (C.oppLenAt fi i == 10) then 1 else 0) hPer
          have hCon : sumRange d (fun i => if (C.oppLenAt fi ((i + 1) % d) == 10) then 1 else 0) =
              sumRange d (fun i => if (C.oppLenAt fi (i + 1) == 10) then 1 else 0) := by apply sumRange_congr; intro i _; rw [C.oppLenAt_mod]
          rw [← hCon, hS]
        have hSame10 : countRange d (fun i => (C.oppLenAt fi (i + 1) == 10) && (C.oppAt fi i == C.oppAt fi (i + 1))) =
            countRange d (fun i => (C.oppLenAt fi i == 10) && (C.oppAt fi i == C.oppAt fi (i + 1))) := by
          apply sumRange_congr; intro i _
          by_cases hEq : C.oppAt fi i = C.oppAt fi (i + 1)
          · have hLen : C.oppLenAt fi i = C.oppLenAt fi (i + 1) := by unfold CellularCore.oppLenAt; rw [hEq]
            simp [hEq, hLen]
          · simp [beq_false_of_ne hEq]
        have hSp1 : countRange d (fun i => (C.oppLenAt fi (i + 1) == 10) && (C.oppAt fi i != C.oppAt fi (i + 1))) +
            countRange d (fun i => (C.oppLenAt fi (i + 1) == 10) && (C.oppAt fi i == C.oppAt fi (i + 1))) =
            countRange d (fun i => C.oppLenAt fi (i + 1) == 10) := by
          unfold countRange; rw [← sumRange_add]; apply sumRange_congr; intro i _
          by_cases h1 : C.oppLenAt fi (i + 1) = 10 <;> by_cases h2 : C.oppAt fi i = C.oppAt fi (i + 1) <;> simp [h1, h2]
        have hSp2 : C.faceDecRuns fi +
            countRange d (fun i => (C.oppLenAt fi i == 10) && (C.oppAt fi i == C.oppAt fi (i + 1))) =
            countRange d (fun i => C.oppLenAt fi i == 10) := by
          unfold CellularCore.faceDecRuns countRange; rw [← sumRange_add]; apply sumRange_congr; intro i _
          by_cases h1 : C.oppLenAt fi i = 10 <;> by_cases h2 : C.oppAt fi i = C.oppAt fi (i + 1) <;> simp [h1, h2]
        omega
      rw [hP, hR10]
    -- Helper: `oppLen(k + s') = oppLen(k + s)` and `oppAt(k + s') = oppAt(k + s)`
    have hEqS' : ∀ k, C.oppAt fi (k + s') = C.oppAt fi (k + s) := by
      intro k
      rw [← C.oppAt_mod fi (k + s'), ← C.oppAt_mod fi (k + s)]
      have : k + s' = k + s + d := by omega
      rw [this, Nat.add_mod_right]
    have hEqLenS' : ∀ k, C.oppLenAt fi (k + s') = C.oppLenAt fi (k + s) := by
      intro k; unfold CellularCore.oppLenAt; rw [hEqS']
    -- Now lower-bound `sumRange d val` by picking the 8 strictly ordered indices:
    -- `0 < 1 < 2 < 3 < jLast + 1 < jLast + 2 < hStart - 2 < hStart - 1 < d`!
    have hPick8 : ∀ (a0 a1 a2 a3 a4 a5 a6 a7 : Nat),
        a0 < a1 → a1 < a2 → a2 < a3 → a3 < a4 → a4 < a5 → a5 < a6 → a6 < a7 → a7 < d →
        val a0 + val a1 + val a2 + val a3 + val a4 + val a5 + val a6 + val a7 ≤ sumRange d val := by
      -- Prove general helper: if `i < n`, `val i ≤ sumRange n val`, or split `sumRange` at each index!
      -- Even simpler: prove `sumRange_ge_two_blocks` via `sumRange_split` at `4`, `jLast + 1`, `jLast + 3`, `hStart - 2`, `hStart`!
      intro a0 a1 a2 a3 a4 a5 a6 a7 h01 h12 h23 h34 h45 h56 h67 h7d
      -- General monotone lemma: for any `k < m`, `sumRange k f + f k ≤ sumRange m f`
      have hMono : ∀ p q, p ≤ q → sumRange p val ≤ sumRange q val := by
        intro p q hpq
        have : q = p + (q - p) := by omega
        rw [this, sumRange_split]; omega
      have hStep : ∀ k, sumRange (k + 1) val = sumRange k val + val k := fun _ => rfl
      have s0 := hMono 0 a0 (Nat.zero_le _)
      have s1 := hMono (a0 + 1) a1 (by omega)
      have s2 := hMono (a1 + 1) a2 (by omega)
      have s3 := hMono (a2 + 1) a3 (by omega)
      have s4 := hMono (a3 + 1) a4 (by omega)
      have s5 := hMono (a4 + 1) a5 (by omega)
      have s6 := hMono (a5 + 1) a6 (by omega)
      have s7 := hMono (a6 + 1) a7 (by omega)
      have s8 := hMono (a7 + 1) d (by omega)
      simp only [hStep] at s1 s2 s3 s4 s5 s6 s7 s8
      omega
    have h8Le := hPick8 0 1 2 3 (jLast + 1) (jLast + 2) (hStart - 2) (hStart - 1)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    -- Evaluate the 4 pairs:
    -- Pair 1: val 0 + val 1 ≥ 2 (both ≥ 12)
    have hV01 : val 0 + val 1 ≥ 2 := by
      have hL0 : C.oppLenAt fi (0 + s') ≥ 12 := by
        rw [hEqLenS']
        have h6 := (hInit4 0 (by omega)).1
        have h8 := (hInit4 0 (by omega)).2
        have h10 : C.oppLenAt fi (0 + s) ≠ 10 := by
          have : 0 + s = i0 + 1 := by omega
          rw [this]; exact T.hGap610 fi hL i0 hEnd0.1 hEnd0.2 1 (by omega) (by omega)
        have hEv := C.hFaceEvenGe6 (C.oppAt fi (0 + s))
        unfold CellularCore.oppLenAt at h6 h8 h10 ⊢; omega
      have hL1 : C.oppLenAt fi (1 + s') ≥ 12 := by
        rw [hEqLenS']
        have h6 := (hInit4 1 (by omega)).1
        have h8 := (hInit4 1 (by omega)).2
        have h10 : C.oppLenAt fi (1 + s) ≠ 10 := by
          have : 1 + s = i0 + 2 := by omega
          rw [this]; exact T.hGap610 fi hL i0 hEnd0.1 hEnd0.2 2 (by omega) (by omega)
        have hEv := C.hFaceEvenGe6 (C.oppAt fi (1 + s))
        unfold CellularCore.oppLenAt at h6 h8 h10 ⊢; omega
      unfold val; simp only [hL0, hL1, decide_true, ite_true]; omega
    -- Helper for a non-6-non-8 pair `(k, k+1)` preceded by a non-10 element `k-1`:
    have hPairGe2 : ∀ k, k ≥ 1 →
        C.oppLenAt fi (k - 1 + s) ≠ 10 →
        C.oppLenAt fi (k + s) ≠ 6 → C.oppLenAt fi (k + s) ≠ 8 →
        C.oppLenAt fi (k + 1 + s) ≠ 6 → C.oppLenAt fi (k + 1 + s) ≠ 8 →
        val k + val (k + 1) ≥ 2 := by
      intro k hk hPrev10 h6a h8a h6b h8b
      unfold val
      have hI0 : k + s' - 1 = k - 1 + s' := by omega
      have hI1 : k + 1 + s' - 1 = k + s' := by omega
      rw [hI0, hI1, hEqLenS', hEqLenS', hEqS', hEqS', hEqS']
      by_cases h10a : C.oppLenAt fi (k + s) = 10
      · have hNe : C.oppAt fi (k - 1 + s) ≠ C.oppAt fi (k + s) := by
          intro hEq; have : C.oppLenAt fi (k - 1 + s) = C.oppLenAt fi (k + s) := by unfold CellularCore.oppLenAt; rw [hEq]
          omega
        simp [h10a, bne_iff_ne.mpr hNe]
      · have h12a : C.oppLenAt fi (k + s) ≥ 12 := by
          have := C.hFaceEvenGe6 (C.oppAt fi (k + s))
          unfold CellularCore.oppLenAt at h6a h8a h10a ⊢; omega
        by_cases h10b : C.oppLenAt fi (k + 1 + s) = 10
        · have hNe : C.oppAt fi (k + s) ≠ C.oppAt fi (k + 1 + s) := by
            intro hEq; have : C.oppLenAt fi (k + s) = C.oppLenAt fi (k + 1 + s) := by unfold CellularCore.oppLenAt; rw [hEq]
            omega
          simp only [h12a, h10b, bne_iff_ne.mpr hNe, decide_true, beq_self_eq_true, Bool.and_true, ite_true]; omega
        · have h12b : C.oppLenAt fi (k + 1 + s) ≥ 12 := by
            have := C.hFaceEvenGe6 (C.oppAt fi (k + 1 + s))
            unfold CellularCore.oppLenAt at h6b h8b h10b ⊢; omega
          simp only [h12a, h12b, decide_true, ite_true]; omega
    -- Pair 2: val 2 + val 3 ≥ 2 (preceded by 1 which is ≥ 12 ≠ 10)
    have hV23 : val 2 + val 3 ≥ 2 := by
      have h1Not10 : C.oppLenAt fi (1 + s) ≠ 10 := by
        have : 1 + s = i0 + 2 := by omega
        rw [this]; exact T.hGap610 fi hL i0 hEnd0.1 hEnd0.2 2 (by omega) (by omega)
      exact hPairGe2 2 (by omega) h1Not10
        (hInit4 2 (by omega)).1 (hInit4 2 (by omega)).2
        (hInit4 3 (by omega)).1 (hInit4 3 (by omega)).2
    -- Pair 3: val (jLast + 1) + val (jLast + 2) ≥ 2 (preceded by jLast which is 8 ≠ 10)
    have hVj : val (jLast + 1) + val (jLast + 2) ≥ 2 := by
      have hPrevNot10 : C.oppLenAt fi (jLast + 1 - 1 + s) ≠ 10 := by
        have : jLast + 1 - 1 = jLast := by omega
        rw [this, hjLast8]; omega
      exact hPairGe2 (jLast + 1) (by omega) hPrevNot10
        (hjLastGap4.2 1 (by omega) (by omega)).1 (hjLastGap4.2 1 (by omega) (by omega)).2
        (hjLastGap4.2 2 (by omega) (by omega)).1 (hjLastGap4.2 2 (by omega) (by omega)).2
    -- Pair 4: val (hStart - 2) + val (hStart - 1) ≥ 2 (both ≥ 12)
    have hVh : val (hStart - 2) + val (hStart - 1) ≥ 2 := by
      have hA : C.oppLenAt fi (hStart - 2 + s') ≥ 12 := by
        rw [hEqLenS']; exact hPreHexLong (hStart - 2) (by omega) (by omega)
      have hB : C.oppLenAt fi (hStart - 1 + s') ≥ 12 := by
        rw [hEqLenS']; exact hPreHexLong (hStart - 1) (by omega) (by omega)
      unfold val; simp only [hA, hB, decide_true, ite_true]; omega
    omega
  -- PART 3: If `r8 ≥ 2` (in addition to `h ≥ 1, o ≥ 1`), then `h + o + 10 ≤ d`!
  have hPart3 : C.faceOctRuns fi ≥ 2 → C.faceHexSides fi + C.faceOctSides fi + 10 ≤ d := by
    intro hR8Ge2
    by_cases hR6Ge2 : C.faceHexRuns fi ≥ 2
    · omega
    · -- r6 = 1, so `d - 1` is the ONLY hex run-end, and in particular there is NO hex in `0 .. jLast`!
      -- Since `r8 ≥ 2`, there is an octagon run-end `jFirst < jLast` (different from `jLast`)!
      have hShiftR8 : C.faceOctRuns fi = countRange d (fun i => (C.oppLenAt fi (i + s) == 8) && (C.oppAt fi (i + s) != C.oppAt fi (i + s + 1))) := by
        unfold CellularCore.faceOctRuns countRange
        have hPer : ∀ i, (if ((C.oppLenAt fi (i % d) == 8) && (C.oppAt fi (i % d) != C.oppAt fi (i % d + 1))) then 1 else 0) =
            (if ((C.oppLenAt fi i == 8) && (C.oppAt fi i != C.oppAt fi (i + 1))) then 1 else 0) := by
          intro i; rw [C.oppLenAt_mod, C.oppAt_mod]
          have h1 : C.oppAt fi (i % d + 1) = C.oppAt fi (i + 1) := by
            rw [← C.oppAt_mod fi (i % d + 1), Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, C.oppAt_mod]
          rw [h1]
        have hS := sumRange_shift d s hd (fun i => if ((C.oppLenAt fi i == 8) && (C.oppAt fi i != C.oppAt fi (i + 1))) then 1 else 0) hPer
        have hCon : sumRange d (fun i => if ((C.oppLenAt fi ((i + s) % d) == 8) && (C.oppAt fi ((i + s) % d) != C.oppAt fi ((i + s) % d + 1))) then 1 else 0) =
            sumRange d (fun i => if ((C.oppLenAt fi (i + s) == 8) && (C.oppAt fi (i + s) != C.oppAt fi (i + s + 1))) then 1 else 0) := by
          apply sumRange_congr; intro i _; rw [C.oppLenAt_mod, C.oppAt_mod]
          have h1 : C.oppAt fi ((i + s) % d + 1) = C.oppAt fi (i + s + 1) := by
            rw [← C.oppAt_mod fi ((i + s) % d + 1), Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, C.oppAt_mod]
          rw [h1]
        rw [← hS, hCon]
      -- There must be an oct run-end `j1 < jLast` (since `jLast` is the max oct index, so no oct run-end in `jLast+1..d-1`)!
      have hExJ1 : ∃ j1, j1 < jLast ∧ C.oppLenAt fi (j1 + s) = 8 ∧ C.oppAt fi (j1 + s) ≠ C.oppAt fi (j1 + s + 1) := by
        apply Classical.byContradiction; intro hNo
        have hLe1 : countRange d (fun i => (C.oppLenAt fi (i + s) == 8) && (C.oppAt fi (i + s) != C.oppAt fi (i + s + 1))) ≤
            countRange d (fun i => i == jLast) := by
          apply countRange_le; intro i hi hEnd
          simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at hEnd
          have hiLe : i ≤ jLast := by
            apply Classical.byContradiction; intro hGt
            exact hjLastMax i (by omega) hi hEnd.1
          by_cases hEq : i = jLast
          · simp [hEq]
          · exact absurd ⟨i, by omega, hEnd.1, hEnd.2⟩ hNo
        have hSingle : countRange d (fun i => i == jLast) ≤ 1 := by
          have hGen : ∀ m, countRange m (fun i => i == jLast) ≤ (if jLast < m then 1 else 0) := by
            intro m; induction m with
            | zero => simp [countRange, sumRange]
            | succ k ih =>
              unfold countRange at ih ⊢; simp only [sumRange]
              by_cases hkj : k = jLast
              · subst hkj; simp at ih ⊢; omega
              · have hB : (k == jLast) = false := beq_false_of_ne hkj
                simp only [hB, Bool.false_eq_true, ite_false, Nat.add_zero]
                split at ih <;> split <;> omega
          have := hGen d; split at this <;> omega
        rw [hShiftR8] at hR8Ge2; omega
      obtain ⟨j1, hj1Lt, hj18, hj1Diff⟩ := hExJ1
      have hj1Ge4 : j1 ≥ 4 := by
        apply Classical.byContradiction; intro hLt
        exact (hInit4 j1 (by omega)).2 hj18
      -- `j1 + 1` and `j1 + 2` are NEITHER 6 NOR 8, and `j1 + 2 < jLast`!
      have hj1Gap : j1 + 2 < jLast ∧
          C.oppLenAt fi (j1 + 1 + s) ≠ 6 ∧ C.oppLenAt fi (j1 + 1 + s) ≠ 8 ∧
          C.oppLenAt fi (j1 + 2 + s) ≠ 6 ∧ C.oppLenAt fi (j1 + 2 + s) ≠ 8 := by
        have hNot8_1 : C.oppLenAt fi (j1 + 1 + s) ≠ 8 := by
          have hI : j1 + 1 + s = j1 + s + 1 := by omega
          rw [hI]; exact T.hGap88 fi hL (j1 + s) hj18 hj1Diff 1 (by omega) (by omega)
        have hNot8_2 : C.oppLenAt fi (j1 + 2 + s) ≠ 8 := by
          have hI : j1 + 2 + s = j1 + s + 2 := by omega
          rw [hI]; exact T.hGap88 fi hL (j1 + s) hj18 hj1Diff 2 (by omega) (by omega)
        have hNot6_1 : C.oppLenAt fi (j1 + 1 + s) ≠ 6 := by
          have hI : j1 + 1 + s = j1 + s + 1 := by omega
          rw [hI]; exact T.hGap86 fi hL (j1 + s) hj18 hj1Diff 1 (by omega) (by omega)
        have hNot6_2 : C.oppLenAt fi (j1 + 2 + s) ≠ 6 := by
          have hI : j1 + 2 + s = j1 + s + 2 := by omega
          rw [hI]; exact T.hGap86 fi hL (j1 + s) hj18 hj1Diff 2 (by omega) (by omega)
        have hLt : j1 + 2 < jLast := by
          apply Classical.byContradiction; intro hGe
          by_cases h1 : jLast = j1 + 1
          · rw [← h1] at hNot8_1; exact hNot8_1 hjLast8
          · have h2 : jLast = j1 + 2 := by omega
            rw [← h2] at hNot8_2; exact hNot8_2 hjLast8
        exact ⟨hLt, hNot6_1, hNot8_1, hNot6_2, hNot8_2⟩
      -- Count 10 distinct non-6-non-8 indices `< d`: `0, 1, 2, 3, j1+1, j1+2, jLast+1, jLast+2, jLast+3, jLast+4`!
      let isHO : Nat → Bool := fun k => (C.oppLenAt fi (k + s) == 6) || (C.oppLenAt fi (k + s) == 8)
      let Z : Nat → Nat := fun m => countRange m (fun k => !isHO k)
      have hZO : Z d + C.faceHexSides fi + C.faceOctSides fi = d := by
        rw [hShiftH, hShiftO]; unfold Z countRange
        rw [← sumRange_add, ← sumRange_add]
        have hOne : ∀ k, k < d →
            (if !isHO k then 1 else 0) + (if (C.oppLenAt fi (k + s) == 6) then 1 else 0) +
            (if (C.oppLenAt fi (k + s) == 8) then 1 else 0) = 1 := by
          intro k _; simp only [isHO]
          by_cases h6 : C.oppLenAt fi (k + s) = 6
          · simp [h6]
          · by_cases h8 : C.oppLenAt fi (k + s) = 8
            · simp [h8]
            · simp [beq_false_of_ne h6, beq_false_of_ne h8]
        rw [sumRange_congr _ _ (fun _ => 1) hOne, sumRange_const]; omega
      have hMono : ∀ a b, a ≤ b → Z a ≤ Z b := by
        intro a b hab; induction b with
        | zero =>
          have ha0 : a = 0 := by omega
          rw [ha0]; exact Nat.le_refl _
        | succ k ih =>
          by_cases hak : a = k + 1
          · rw [hak]; exact Nat.le_refl _
          · have h1 := ih (by omega); unfold Z countRange at h1 ⊢; dsimp only at h1 ⊢; simp only [sumRange]; omega
      have hStep : ∀ k, C.oppLenAt fi (k + s) ≠ 6 → C.oppLenAt fi (k + s) ≠ 8 → Z (k + 1) = Z k + 1 := by
        intro k h6 h8; unfold Z countRange; simp only [sumRange, isHO, beq_false_of_ne h6, beq_false_of_ne h8, Bool.or_false, Bool.not_false, ite_true]
      have s0 := hStep 0 (hInit4 0 (by omega)).1 (hInit4 0 (by omega)).2
      have s1 := hStep 1 (hInit4 1 (by omega)).1 (hInit4 1 (by omega)).2
      have s2 := hStep 2 (hInit4 2 (by omega)).1 (hInit4 2 (by omega)).2
      have s3 := hStep 3 (hInit4 3 (by omega)).1 (hInit4 3 (by omega)).2
      have m1 := hMono 4 (j1 + 1) (by omega)
      have s4 := hStep (j1 + 1) hj1Gap.2.1 hj1Gap.2.2.1
      have s5 := hStep (j1 + 2) hj1Gap.2.2.2.1 hj1Gap.2.2.2.2
      have m2 := hMono (j1 + 3) (jLast + 1) (by omega)
      have s6 := hStep (jLast + 1) (hjLastGap4.2 1 (by omega) (by omega)).1 (hjLastGap4.2 1 (by omega) (by omega)).2
      have s7 := hStep (jLast + 2) (hjLastGap4.2 2 (by omega) (by omega)).1 (hjLastGap4.2 2 (by omega) (by omega)).2
      have s8 := hStep (jLast + 3) (hjLastGap4.2 3 (by omega) (by omega)).1 (hjLastGap4.2 3 (by omega) (by omega)).2
      have s9 := hStep (jLast + 4) (hjLastGap4.2 4 (by omega) (by omega)).1 (hjLastGap4.2 4 (by omega) (by omega)).2
      have m3 := hMono (jLast + 5) d (by omega)
      simp only [Nat.add_assoc, Nat.reduceAdd] at s0 s1 s2 s3 s4 s5 s6 s7 s8 s9
      omega
  exact ⟨hPart1, hPart2, hPart3⟩

/-! ### Part 6: Main Theorem — Direct Proof of `T.toCellularCore.Factor5Local` -/

/-- Pure-arithmetic core of `factor5Local`: given the exact side counts, run counts,
    and gap-packing inequalities for any long face `d ≥ 12`, `LongFaceAdmissible5` holds. -/
private theorem factor5_admissible_of_run_bounds
    (d h o t p q2 r6 r8 r10 rSL : Nat)
    (hEven : d % 2 = 0) (hL : d ≥ 12) (hWB : q2 ≤ 2 * d)
    (hPart : h + o + t + p = d)
    (hQUniv : q2 + 2 * (r6 + r8 + r10) + rSL ≤ 2 * (h + o + t) + p)
    (hHexRun : h ≤ min 6 (d - 12) * r6)
    (hOctRun : o ≤ (if d = 12 then 1 else min 8 (d - 10)) * r8)
    (hDecRun : t ≤ min 10 (d - 8) * r10)
    (hHexGap : h + 6 * r6 ≤ d)
    (hOctGap : o + 2 * r8 ≤ d)
    (hOctVal : p + 2 * r10 ≥ 2 * r8)
    (hHexP : p ≥ 2 * r6)
    (hHexRsl : rSL ≥ r6)
    (hR6Le : r6 ≤ h) (hR8Le : r8 ≤ o) (hR10Le : r10 ≤ t)
    (hOctD12 : d = 12 → r8 = o)
    (hRslPos : h + o + t > 0 → p > 0 → rSL ≥ 1)
    (hMix : h > 0 → o > 0 → h + o + 6 * (r6 - 1) + 8 ≤ d ∧ p + 2 * r10 ≥ 8 ∧ (r8 ≥ 2 → h + o + 10 ≤ d)) :
    LongFaceAdmissible5 { d := d, h := h, o := o, q2 := q2, hEven := hEven, hLong := hL, hWeightBound := hWB } := by
  have hQMax : q2 ≤ 2 * d := by omega
  unfold LongFaceAdmissible5
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- Case d = 12
    intro hd12
    have hh0 : h = 0 := by rw [hd12] at hHexRun; have hM : min 6 (12 - 12) = 0 := rfl; rw [hM] at hHexRun; omega
    have hr60 : r6 = 0 := by omega
    have hr8eq : r8 = o := hOctD12 hd12
    have ho4 : o ≤ 4 := by omega
    have ht4 : t ≤ 4 * r10 := by rw [hd12] at hDecRun; have hM : min 10 (12 - 8) = 4 := rfl; rw [hM] at hDecRun; omega
    refine ⟨hh0, ho4, t, p, r10, by omega, ht4, ?_, ?_⟩
    · intro _ _; omega
    · split
      · rename_i hCond
        have h1 := hRslPos (by omega) hCond.2
        omega
      · omega
  · -- Case d = 14
    intro hd14
    have hhRun : h ≤ 2 * r6 := by rw [hd14] at hHexRun; have hM : min 6 (14 - 12) = 2 := rfl; rw [hM] at hHexRun; omega
    have hoRun : o ≤ 4 * r8 := by rw [hd14] at hOctRun; have hM : (if (14 : Nat) = 12 then 1 else min 8 (14 - 10)) = 4 := rfl; rw [hM] at hOctRun; omega
    have htRun : t ≤ 6 * r10 := by rw [hd14] at hDecRun; have hM : min 10 (14 - 8) = 6 := rfl; rw [hM] at hDecRun; omega
    by_cases hh0 : h = 0
    · have hr60 : r6 = 0 := by omega
      by_cases ho0 : o = 0
      · left
        have hr80 : r8 = 0 := by omega
        by_cases ht0 : t = 0
        · exact ⟨hh0, ho0, by omega⟩
        · have hr10ge1 : r10 ≥ 1 := by omega
          by_cases hr10_1 : r10 = 1 <;> exact ⟨hh0, ho0, by omega⟩
      · by_cases ho4 : o ≤ 4
        · right; left
          have hr8ge1 : r8 ≥ 1 := by omega
          by_cases hr8_1 : r8 = 1
          · by_cases hr10_0 : r10 = 0
            · have ht0 : t = 0 := by omega
              exact ⟨hh0, by omega, ho4, by omega⟩
            · exact ⟨hh0, by omega, ho4, by omega⟩
          · exact ⟨hh0, by omega, ho4, by omega⟩
        · right; right; left
          have hr8ge2 : r8 ≥ 2 := by omega
          have ho8 : o ≤ 8 := by by_cases hr8_2 : r8 = 2 <;> omega
          exact ⟨hh0, by omega, ho8, by omega⟩
    · have hr6ge1 : r6 ≥ 1 := by omega
      have hh2 : h ≤ 2 := by by_cases hr6_1 : r6 = 1 <;> omega
      by_cases ho0 : o = 0
      · right; right; right; left
        exact ⟨by omega, hh2, ho0, by omega⟩
      · right; right; right; right
        have hr8ge1 : r8 ≥ 1 := by omega
        have ⟨hMix1, hMix2, hMix3⟩ := hMix (by omega) (by omega)
        have ho4 : o ≤ 4 := by
          by_cases hr8_1 : r8 ≤ 1
          · omega
          · have := hMix3 (by omega); omega
        exact ⟨by omega, hh2, by omega, ho4, by omega⟩
  · -- Case d = 16
    intro hd16
    have hhRun : h ≤ 4 * r6 := by rw [hd16] at hHexRun; have hM : min 6 (16 - 12) = 4 := rfl; rw [hM] at hHexRun; omega
    have hoRun : o ≤ 6 * r8 := by rw [hd16] at hOctRun; have hM : (if (16 : Nat) = 12 then 1 else min 8 (16 - 10)) = 6 := rfl; rw [hM] at hOctRun; omega
    have htRun : t ≤ 8 * r10 := by rw [hd16] at hDecRun; have hM : min 10 (16 - 8) = 8 := rfl; rw [hM] at hDecRun; omega
    by_cases hh0 : h = 0
    · left
      have hr60 : r6 = 0 := by omega
      have ho12 : o ≤ 12 := by by_cases hr8_1 : r8 ≤ 1 <;> omega
      have hq30 : q2 ≤ 30 := by
        by_cases hShort0 : r8 + r10 = 0
        · have ho0 : o = 0 := by omega
          have ht0 : t = 0 := by omega
          omega
        · omega
      exact ⟨hh0, ho12, hq30⟩
    · have hr6ge1 : r6 ≥ 1 := by omega
      have hh4 : h ≤ 4 := by by_cases hr6_1 : r6 = 1 <;> omega
      by_cases ho0 : o = 0
      · right; left
        exact ⟨by omega, hh4, ho0, by omega⟩
      · right; right
        have hr8ge1 : r8 ≥ 1 := by omega
        have ⟨hMix1, hMix2, _⟩ := hMix (by omega) (by omega)
        exact ⟨by omega, hh4, by omega, by omega, by omega⟩
  · -- Case d = 18
    intro hd18
    have hhRun : h ≤ 6 * r6 := by rw [hd18] at hHexRun; have hM : min 6 (18 - 12) = 6 := rfl; rw [hM] at hHexRun; omega
    have hoRun : o ≤ 8 * r8 := by rw [hd18] at hOctRun; have hM : (if (18 : Nat) = 12 then 1 else min 8 (18 - 10)) = 8 := rfl; rw [hM] at hOctRun; omega
    by_cases hh0 : h = 0
    · left
      have ho14 : o ≤ 14 := by by_cases hr8_1 : r8 ≤ 1 <;> omega
      exact ⟨hh0, ho14, by omega⟩
    · have hr6ge1 : r6 ≥ 1 := by omega
      have hh6 : h ≤ 6 := by by_cases hr6_1 : r6 = 1 <;> omega
      by_cases ho0 : o = 0
      · right; left
        exact ⟨by omega, hh6, ho0, by omega⟩
      · right; right
        have hr8ge1 : r8 ≥ 1 := by omega
        have ⟨hMix1, hMix2, _⟩ := hMix (by omega) (by omega)
        exact ⟨by omega, hh6, by omega, by omega, by omega⟩
  · -- Case d ≥ 20
    intro hd20
    have hhRun : h ≤ 6 * r6 := by
      have hMin : min 6 (d - 12) = 6 := by omega
      rw [hMin] at hHexRun; exact hHexRun
    have hoRun : o ≤ 8 * r8 := by
      have hNe12 : d ≠ 12 := by omega
      have hMin : min 8 (d - 10) = 8 := by omega
      simp [hNe12, hMin] at hOctRun; exact hOctRun
    by_cases hh0 : h = 0
    · left
      have h5o : 5 * o ≤ 4 * d := by by_cases hr8_1 : r8 ≤ 1 <;> omega
      exact ⟨hh0, h5o⟩
    · have hr6ge1 : r6 ≥ 1 := by omega
      by_cases ho0 : o = 0
      · right; left
        refine ⟨ho0, ?_⟩
        by_cases hr6_1 : r6 = 1
        · left; omega
        · right; omega
      · have hr8ge1 : r8 ≥ 1 := by omega
        have ⟨hMix1, _, _⟩ := hMix (by omega) (by omega)
        by_cases hr6_1 : r6 = 1
        · right; right; left
          exact ⟨by omega, by omega, by omega, by omega⟩
        · right; right; right
          exact ⟨by omega, by omega, by omega, by omega⟩

theorem factor5Local (T : ThrackleCellularCore) : T.toCellularCore.Factor5Local := by
  intro fi hL
  have hL' : (T.sides fi).length ≥ 12 := hL
  have hR6Le : T.toCellularCore.faceHexRuns fi ≤ T.toCellularCore.faceHexSides fi := by
    rw [T.toCellularCore.faceHexSides_eq_countRange]; unfold CellularCore.faceHexRuns
    apply countRange_le; intro i _ h1; simp only [Bool.and_eq_true] at h1; exact h1.1
  have hR8Le : T.toCellularCore.faceOctRuns fi ≤ T.toCellularCore.faceOctSides fi := by
    rw [T.toCellularCore.faceOctSides_eq_countRange]; unfold CellularCore.faceOctRuns
    apply countRange_le; intro i _ h1; simp only [Bool.and_eq_true] at h1; exact h1.1
  have hR10Le : T.toCellularCore.faceDecRuns fi ≤ T.toCellularCore.faceDecSides fi := by
    unfold CellularCore.faceDecRuns CellularCore.faceDecSides
    apply countRange_le; intro i _ h1; simp only [Bool.and_eq_true] at h1; exact h1.1
  have ⟨hHexP, hHexRsl⟩ := T.hex_flanking_pure_long fi hL'
  exact factor5_admissible_of_run_bounds
    (T.toCellularCore.sides fi).length
    (T.toCellularCore.faceHexSides fi)
    (T.toCellularCore.faceOctSides fi)
    (T.toCellularCore.faceDecSides fi)
    (T.toCellularCore.facePureLongSides fi)
    (T.toCellularCore.faceQ2 fi)
    (T.toCellularCore.faceHexRuns fi)
    (T.toCellularCore.faceOctRuns fi)
    (T.toCellularCore.faceDecRuns fi)
    (T.toCellularCore.faceShortToLong fi)
    (T.toCellularCore.hFaceEvenGe6 fi).2
    hL'
    (by have h1 := T.faceQ2_universal_bound fi hL'; have h2 := T.toCellularCore.face_sides_partition fi; omega)
    (T.toCellularCore.face_sides_partition fi)
    (T.faceQ2_universal_bound fi hL')
    (T.hex_sides_le_mul_runs fi hL')
    (T.oct_sides_le_mul_runs fi hL')
    (T.dec_sides_le_mul_runs fi hL')
    (T.hex_gap_packing fi hL')
    (T.oct_gap_packing fi hL')
    (T.oct_gaps_contribute_p_r10 fi hL')
    hHexP hHexRsl
    hR6Le hR8Le hR10Le
    (fun hd12 => T.oct_runs_eq_sides_d12 fi hd12)
    (fun hS hP => T.faceShortToLong_ge_one fi hL' hS hP)
    (fun hH hO => T.hex_oct_mixed_bounds fi hL' hH hO)

/-! ### Part 7: End-to-End 47/38 Core Bounds (Zero `Factor5Local` Hypothesis!) -/

/-- **End-to-End 47/38 Core Counting Theorem** (no `hF5` hypothesis):
    $$38m + 50\chi + E \le 47n.$$ -/
theorem bound_counting (T : ThrackleCellularCore) :
    38 * (T.numEdges : Int) + 50 * T.chi + (T.excessDeg : Int) ≤ 47 * (T.numVerts : Int) :=
  T.toCellularCore.cellularCore_factor5_counting T.factor5Local

/-- **End-to-End General Core Bound (`χ ≥ 1`)** (no `hF5` hypothesis):
    `38 * m + 50 ≤ 47 * n`. -/
theorem bound_general (T : ThrackleCellularCore) (hChi : T.chi ≥ 1) :
    38 * T.numEdges + 50 ≤ 47 * T.numVerts :=
  T.toCellularCore.cellularCore_factor5_bound_general T.factor5Local hChi

/-- **End-to-End Bipartite Core Bound (`χ ≥ 2`)** (no `hF5` hypothesis):
    `38 * m + 100 ≤ 47 * n`. -/
theorem bound_bipartite (T : ThrackleCellularCore) (hChi : T.chi ≥ 2) :
    38 * T.numEdges + 100 ≤ 47 * T.numVerts :=
  T.toCellularCore.cellularCore_factor5_bound_bipartite T.factor5Local hChi

end ThrackleCellularCore

/-! ### Part 8: Constructive Non-Vacuity Witness (`C_12` Embedded on $S^2$) -/

private theorem cycle12_oppLen_eq_12 (fi : Fin cycle12CellularCore.numFaces) (i : Nat) :
    cycle12CellularCore.oppLenAt fi i = 12 := by
  have h1 : ∀ (f : Fin cycle12CellularCore.numFaces) (k : Fin 12),
      cycle12CellularCore.oppLenAt f k.val = 12 := by decide
  have hD : (cycle12CellularCore.sides fi).length = 12 := by revert fi; decide
  rw [← cycle12CellularCore.oppLenAt_mod fi i, hD]
  exact h1 fi ⟨i % 12, Nat.mod_lt i (by decide)⟩

private theorem cycle12_oppAt_const (fi : Fin cycle12CellularCore.numFaces) (i j : Nat) :
    cycle12CellularCore.oppAt fi i = cycle12CellularCore.oppAt fi j := by
  have h1 : ∀ (f : Fin cycle12CellularCore.numFaces) (k : Fin 12),
      cycle12CellularCore.oppAt f k.val = cycle12CellularCore.oppAt f 0 := by decide
  have hD : (cycle12CellularCore.sides fi).length = 12 := by revert fi; decide
  rw [← cycle12CellularCore.oppAt_mod fi i, ← cycle12CellularCore.oppAt_mod fi j, hD]
  rw [h1 fi ⟨i % 12, Nat.mod_lt i (by decide)⟩, h1 fi ⟨j % 12, Nat.mod_lt j (by decide)⟩]

private theorem cycle12_cornerWeight2_eq_1 (fi : Fin cycle12CellularCore.numFaces) (i : Nat) :
    cycle12CellularCore.cornerWeight2 (cycle12CellularCore.vertAt fi i) = 1 := by
  have h1 : ∀ (f : Fin cycle12CellularCore.numFaces) (k : Fin 12),
      cycle12CellularCore.cornerWeight2 (cycle12CellularCore.vertAt f k.val) = 1 := by decide
  have hD : (cycle12CellularCore.sides fi).length = 12 := by revert fi; decide
  rw [← cycle12CellularCore.vertAt_mod fi i, hD]
  exact h1 fi ⟨i % 12, Nat.mod_lt i (by decide)⟩

/-- Concrete constructive witness showing `ThrackleCellularCore` is non-vacuous:
    the 12-cycle $C_{12}$ embedded on $S^2$ (`12` vertices, `12` edges, `2` faces, `χ = 2`). -/
def cycle12ThrackleCore : ThrackleCellularCore where
  toCellularCore := cycle12CellularCore
  hCornerTransition := fun fi _ i hNe =>
    absurd (cycle12_oppAt_const fi i (i + 1)) hNe
  hCornerPureLong := fun fi _ i _ _ => by
    rw [cycle12_cornerWeight2_eq_1 fi (i + 1)]; exact Nat.le_refl 1
  hMaxHexRun := fun fi _ i h6 => by
    have := cycle12_oppLen_eq_12 fi i; omega
  hMaxOctRun := fun fi _ i h8 => by
    have := cycle12_oppLen_eq_12 fi i; omega
  hMaxDecRun := fun fi _ i h10 => by
    have := cycle12_oppLen_eq_12 fi i; omega
  hGap66 := fun fi _ i h6 => by have := cycle12_oppLen_eq_12 fi i; omega
  hGap68 := fun fi _ i h6 => by have := cycle12_oppLen_eq_12 fi i; omega
  hGap86 := fun fi _ i h8 => by have := cycle12_oppLen_eq_12 fi i; omega
  hGap610 := fun fi _ i h6 => by have := cycle12_oppLen_eq_12 fi i; omega
  hGap106 := fun fi _ i h10 => by have := cycle12_oppLen_eq_12 fi i; omega
  hGap88 := fun fi _ i h8 => by have := cycle12_oppLen_eq_12 fi i; omega

theorem thrackleCellularCore_nonvacuous :
    ∃ T : ThrackleCellularCore, T.chi ≥ 2 :=
  ⟨cycle12ThrackleCore, by decide⟩

theorem cycle12_thrackle_bound_bipartite :
    38 * cycle12ThrackleCore.numEdges + 100 ≤ 47 * cycle12ThrackleCore.numVerts :=
  cycle12ThrackleCore.bound_bipartite (by decide)

end Db666

#print axioms Db666.ThrackleCellularCore.faceQ2_universal_bound
#print axioms Db666.ThrackleCellularCore.factor5Local
#print axioms Db666.ThrackleCellularCore.bound_counting
#print axioms Db666.ThrackleCellularCore.bound_general
#print axioms Db666.ThrackleCellularCore.bound_bipartite
#print axioms Db666.cycle12ThrackleCore
#print axioms Db666.cycle12_thrackle_bound_bipartite

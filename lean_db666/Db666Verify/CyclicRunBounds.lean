import Db666Verify.CellularCoreDischarging

/-!
# CyclicRunBounds: Cyclic-Run Combinatorial Derivations of Local Discharging Bounds

Derives the local face bounds `hD12OctEndpoints`, `hD14Local`, `hD16Local`, and `hDGe18Local`
used in `CellularCoreDischarging.lean` and `Factor6Discharging.lean` directly from:
1. A finite family of pairwise vertex-disjoint short faces (`hex` = 6-gon, `oct` = 8-gon)
   meeting a long `d`-cycle `F` (`d ≥ 12`, even), modeled by `List ShortFaceContact`.
2. Filković's 16-vertex sparsity property `(H)` (every `≤ 16`-vertex subgraph has `m ≤ n`):
   - **Single-face intersection bound (`FilkovicSingleBound`)**:
     - Hex (`6`) + `F` (`d`): `d + 6 - verts ≥ 17`, i.e., `verts + 11 ≤ d`.
     - Oct (`8`) + `F` (`d`): `d + 8 - verts ≥ 17`, i.e., `verts + 9 ≤ d`.
   - **Dumbbell-gap bound (`FilkovicDumbbellGaps`)**, proved directly from a cyclic contact
     sequence `List CyclicContact` with local adjacent gap lower bounds `minDumbbellGap`:
     - `DB(6, 6, l)`: `6 + 6 + (l - 1) ≥ 17 ⟹ l ≥ 6` (`hex–hex` gap `≥ 6`).
     - `DB(6, 8, l)`: `6 + 8 + (l - 1) ≥ 17 ⟹ l ≥ 4` (`hex–oct` / `oct–hex` gap `≥ 4`).
     - `DB(8, 8, l)`: `8 + 8 + (l - 1) ≥ 17 ⟹ l ≥ 2` (`oct–oct` gap `≥ 2`).
3. Our certified $\Theta(2,6,10)$ exclusion (`shared_edges_le_one_of_le_three_verts_no_p2`):
   - Every octagon touching a `12`-gon shares at most `1` edge (`edges ≤ 1`).
4. A direct **list-level cyclic-walk theorem (`d12_cyclic_walk_endpoints`)** on
   `sides : List (Fin n × Fin f)` of length `12` discharging `CellularCore.hD12OctEndpoints`.

Pure Lean 4 core (`0 sorry`, `0 admit`, `0` custom axioms, `0 native_decide`).
-/

namespace Db666

/-! ### Part 1: Finite Cyclic-Index Summation Utilities -/

theorem sumNat_append {α : Type} (xs ys : List α) (g : α → Nat) :
    sumNat (xs ++ ys) g = sumNat xs g + sumNat ys g := by
  induction xs with
  | nil => simp [sumNat]
  | cons x rest ih =>
    simp only [List.cons_append, sumNat, ih]
    omega

theorem sumInt_append {α : Type} (xs ys : List α) (g : α → Int) :
    sumInt (xs ++ ys) g = sumInt xs g + sumInt ys g := by
  induction xs with
  | nil => simp [sumInt]
  | cons x rest ih =>
    simp only [List.cons_append, sumInt, ih]
    omega

theorem sumNat_map {α β : Type} (xs : List α) (f : α → β) (g : β → Nat) :
    sumNat (xs.map f) g = sumNat xs (fun x => g (f x)) := by
  induction xs with
  | nil => rfl
  | cons x rest ih =>
    simp only [List.map_cons, sumNat, ih]

theorem sumInt_map {α β : Type} (xs : List α) (f : α → β) (g : β → Int) :
    sumInt (xs.map f) g = sumInt xs (fun x => g (f x)) := by
  induction xs with
  | nil => rfl
  | cons x rest ih =>
    simp only [List.map_cons, sumInt, ih]

theorem sumInt_le {α : Type} (xs : List α) (g h : α → Int)
    (hLe : ∀ x ∈ xs, g x ≤ h x) :
    sumInt xs g ≤ sumInt xs h := by
  induction xs with
  | nil => simp [sumInt]
  | cons x rest ih =>
    simp only [sumInt]
    have hx := hLe x (List.mem_cons_self ..)
    have hr := ih (fun y hy => hLe y (List.mem_cons_of_mem x hy))
    omega

/-- Cyclic successor on `Fin n` for `n > 0`. -/
def finNext {n : Nat} (hPos : 0 < n) (i : Fin n) : Fin n :=
  ⟨(i.val + 1) % n, Nat.mod_lt _ hPos⟩

theorem sumNat_cyclic_shift {n : Nat} (hPos : 0 < n) (g : Fin n → Nat) :
    sumNat (List.finRange n) (fun i => g (finNext hPos i)) =
    sumNat (List.finRange n) g := by
  cases n with
  | zero => omega
  | succ k =>
    have hL :
        sumNat (List.finRange (k + 1)) (fun i => g (finNext hPos i)) =
        sumNat (List.finRange k) (fun j => g (Fin.succ j)) + g ⟨0, hPos⟩ := by
      rw [List.finRange_succ_last, sumNat_append, sumNat_map]
      simp only [sumNat, Nat.add_zero]
      have hLast : finNext hPos (Fin.last k) = ⟨0, hPos⟩ := by
        apply Fin.ext
        simp [finNext, Fin.last]
      rw [hLast]
      have hCast :
          sumNat (List.finRange k) (fun j => g (finNext hPos (Fin.castSucc j))) =
          sumNat (List.finRange k) (fun j => g (Fin.succ j)) := by
        apply sumNat_congr
        intro j _
        have hEq : finNext hPos (Fin.castSucc j) = Fin.succ j := by
          apply Fin.ext
          have hj := j.isLt
          simp only [finNext, Fin.val_castSucc, Fin.val_succ]
          exact Nat.mod_eq_of_lt (by omega)
        rw [hEq]
      rw [hCast]
    have hR :
        sumNat (List.finRange (k + 1)) g =
        g ⟨0, hPos⟩ + sumNat (List.finRange k) (fun j => g (Fin.succ j)) := by
      rw [List.finRange_succ, sumNat, sumNat_map]; rfl
    omega

theorem sumInt_cyclic_shift {n : Nat} (hPos : 0 < n) (g : Fin n → Int) :
    sumInt (List.finRange n) (fun i => g (finNext hPos i)) =
    sumInt (List.finRange n) g := by
  cases n with
  | zero => omega
  | succ k =>
    have hL :
        sumInt (List.finRange (k + 1)) (fun i => g (finNext hPos i)) =
        sumInt (List.finRange k) (fun j => g (Fin.succ j)) + g ⟨0, hPos⟩ := by
      rw [List.finRange_succ_last, sumInt_append, sumInt_map]
      simp only [sumInt, Int.add_zero]
      have hLast : finNext hPos (Fin.last k) = ⟨0, hPos⟩ := by
        apply Fin.ext
        simp [finNext, Fin.last]
      rw [hLast]
      have hCast :
          sumInt (List.finRange k) (fun j => g (finNext hPos (Fin.castSucc j))) =
          sumInt (List.finRange k) (fun j => g (Fin.succ j)) := by
        apply sumInt_congr
        intro j _
        have hEq : finNext hPos (Fin.castSucc j) = Fin.succ j := by
          apply Fin.ext
          have hj := j.isLt
          simp only [finNext, Fin.val_castSucc, Fin.val_succ]
          exact Nat.mod_eq_of_lt (by omega)
        rw [hEq]
      rw [hCast]
    have hR :
        sumInt (List.finRange (k + 1)) g =
        g ⟨0, hPos⟩ + sumInt (List.finRange k) (fun j => g (Fin.succ j)) := by
      rw [List.finRange_succ, sumInt, sumInt_map]; rfl
    omega

theorem sumInt_cyclic_telescope {n : Nat} (hPos : 0 < n) (phi : Fin n → Int) :
    sumInt (List.finRange n) (fun i => phi (finNext hPos i) - phi i) = 0 := by
  rw [sumInt_sub, sumInt_cyclic_shift hPos phi]
  omega

theorem sumNat_ge_pair {α : Type} (xs : List α) (g : α → Nat)
    (hNodup : xs.Nodup) {a b : α} (ha : a ∈ xs) (hb : b ∈ xs) (hNe : a ≠ b) :
    g a + g b ≤ sumNat xs g := by
  induction xs with
  | nil => cases ha
  | cons x rest ih =>
    rw [List.nodup_cons] at hNodup
    rcases hNodup with ⟨hxNotMem, hRestNodup⟩
    simp only [sumNat]
    have hMemLe : ∀ {y : α}, y ∈ rest → g y ≤ sumNat rest g := by
      intro y hy
      clear hNe ha hb hxNotMem hRestNodup ih
      induction rest with
      | nil => cases hy
      | cons z zs ihz =>
        simp only [sumNat]
        rcases List.mem_cons.mp hy with rfl | hz
        · omega
        · have := ihz hz; omega
    rcases List.mem_cons.mp ha with rfl | ha'
    · rcases List.mem_cons.mp hb with rfl | hb'
      · exact absurd rfl hNe
      · have := hMemLe hb'; omega
    · rcases List.mem_cons.mp hb with rfl | hb'
      · have := hMemLe ha'; omega
      · have := ih hRestNodup ha' hb'; omega

theorem filter_len_eq_sumNat_finRange {α : Type} (xs : List α) (p : α → Bool) :
    (xs.filter p).length =
    sumNat (List.finRange xs.length) (fun i => if p xs[i] then 1 else 0) := by
  induction xs with
  | nil => simp [sumNat]
  | cons x rest ih =>
    simp only [List.length_cons, List.finRange_succ, sumNat, sumNat_map]
    have hRest :
        sumNat (List.finRange rest.length) (fun i => if p (x :: rest)[Fin.succ i] then 1 else 0) =
        sumNat (List.finRange rest.length) (fun i => if p rest[i] then 1 else 0) := by
      apply sumNat_congr
      intro i _
      rfl
    rw [hRest, ← ih]
    cases hpx : p x <;> simp [List.filter, hpx] <;> omega

/-! ### Part 2: Short-Face Contact Model & Basic Accounting Lemmas -/

/-- Short face types that receive charge from long faces (`6`-gons and `8`-gons). -/
inductive ShortFaceKind where
  | hex
  | oct
  deriving DecidableEq, Repr

/-- Combinatorial contact record of a single short face (`hex` or `oct`) meeting a long
    `d`-cycle `F`. Each maximal run of `l` consecutive shared edges uses `l + 1` vertices
    and has `2` degree-`≥ 3` endpoints on `F`, so `runs` vertex-disjoint runs use at least
    `edges + runs` vertices on `F` and contribute `2 * runs` distinct degree-`≥ 3` corners. -/
structure ShortFaceContact where
  kind : ShortFaceKind
  edges : Nat
  runs : Nat
  verts : Nat
  hEdgesPos : edges ≥ 1
  hRunsPos : runs ≥ 1
  hVertsGe : verts ≥ edges + runs

/-- Total edges of `F` shared with hexagons (`h`). -/
def sumHexEdges (cs : List ShortFaceContact) : Nat :=
  sumNat cs (fun c => match c.kind with | .hex => c.edges | .oct => 0)

/-- Total edges of `F` shared with octagons (`o`). -/
def sumOctEdges (cs : List ShortFaceContact) : Nat :=
  sumNat cs (fun c => match c.kind with | .hex => 0 | .oct => c.edges)

/-- Number of distinct hexagons touching `F`. -/
def sumHexCount (cs : List ShortFaceContact) : Nat :=
  sumNat cs (fun c => match c.kind with | .hex => 1 | .oct => 0)

/-- Number of distinct octagons touching `F`. -/
def sumOctCount (cs : List ShortFaceContact) : Nat :=
  sumNat cs (fun c => match c.kind with | .hex => 0 | .oct => 1)

/-- Total number of maximal shared runs across all touching short faces. -/
def sumRuns (cs : List ShortFaceContact) : Nat :=
  sumNat cs (fun c => c.runs)

/-- Distinct degree-`≥ 3` run endpoints forced on `F` (`2` per maximal run). -/
def sumEndpoints (cs : List ShortFaceContact) : Nat :=
  2 * sumRuns cs

/-- Total vertices on `F` occupied by touching short faces. -/
def sumContactVerts (cs : List ShortFaceContact) : Nat :=
  sumNat cs (fun c => c.verts)

theorem sumHexEdges_add_sumOctEdges_add_sumRuns_le_verts (cs : List ShortFaceContact) :
    sumHexEdges cs + sumOctEdges cs + sumRuns cs ≤ sumContactVerts cs := by
  induction cs with
  | nil => simp [sumHexEdges, sumOctEdges, sumRuns, sumContactVerts, sumNat]
  | cons c rest ih =>
    simp only [sumHexEdges, sumOctEdges, sumRuns, sumContactVerts, sumNat] at ih ⊢
    have hv := c.hVertsGe
    cases c.kind <;> dsimp only <;> omega

theorem sumHexCount_le_sumHexEdges (cs : List ShortFaceContact) :
    sumHexCount cs ≤ sumHexEdges cs := by
  induction cs with
  | nil => simp [sumHexCount, sumHexEdges, sumNat]
  | cons c rest ih =>
    simp only [sumHexCount, sumHexEdges, sumNat] at ih ⊢
    have he := c.hEdgesPos
    cases c.kind <;> dsimp only <;> omega

theorem sumOctCount_le_sumOctEdges (cs : List ShortFaceContact) :
    sumOctCount cs ≤ sumOctEdges cs := by
  induction cs with
  | nil => simp [sumOctCount, sumOctEdges, sumNat]
  | cons c rest ih =>
    simp only [sumOctCount, sumOctEdges, sumNat] at ih ⊢
    have he := c.hEdgesPos
    cases c.kind <;> dsimp only <;> omega

theorem sumHexEdges_eq_zero_of_count_zero (cs : List ShortFaceContact)
    (h0 : sumHexCount cs = 0) :
    sumHexEdges cs = 0 := by
  induction cs with
  | nil => rfl
  | cons c rest ih =>
    simp only [sumHexCount, sumHexEdges, sumNat] at h0 ⊢
    cases hk : c.kind
    · simp [hk] at h0
    · simp only [hk] at h0 ⊢
      have hRest : sumHexCount rest = 0 := by unfold sumHexCount; omega
      have hEdges := ih hRest
      unfold sumHexEdges at hEdges
      omega

theorem sumOctEdges_eq_zero_of_count_zero (cs : List ShortFaceContact)
    (h0 : sumOctCount cs = 0) :
    sumOctEdges cs = 0 := by
  induction cs with
  | nil => rfl
  | cons c rest ih =>
    simp only [sumOctCount, sumOctEdges, sumNat] at h0 ⊢
    cases hk : c.kind
    · simp only [hk] at h0 ⊢
      have hRest : sumOctCount rest = 0 := by unfold sumOctCount; omega
      have hEdges := ih hRest
      unfold sumOctEdges at hEdges
      omega
    · simp [hk] at h0

theorem sumCount_le_sumRuns (cs : List ShortFaceContact) :
    sumHexCount cs + sumOctCount cs ≤ sumRuns cs := by
  induction cs with
  | nil => simp [sumHexCount, sumOctCount, sumRuns, sumNat]
  | cons c rest ih =>
    simp only [sumHexCount, sumOctCount, sumRuns, sumNat] at ih ⊢
    have hr := c.hRunsPos
    cases c.kind <;> dsimp only <;> omega

theorem sumHexEdges_le_count_mul (cs : List ShortFaceContact) (M : Nat)
    (hBound : ∀ c ∈ cs, c.kind = .hex → c.edges ≤ M) :
    sumHexEdges cs ≤ sumHexCount cs * M := by
  induction cs with
  | nil => simp [sumHexEdges, sumHexCount, sumNat]
  | cons c rest ih =>
    simp only [sumHexEdges, sumHexCount, sumNat] at ih ⊢
    have hc := hBound c (List.mem_cons_self ..)
    have hr := ih (fun y hy => hBound y (List.mem_cons_of_mem c hy))
    cases hk : c.kind <;> dsimp only
    · have hce : c.edges ≤ M := hc hk
      rw [Nat.add_mul, Nat.one_mul]
      omega
    · simp only [Nat.zero_add]
      omega

theorem sumOctEdges_le_count_mul (cs : List ShortFaceContact) (M : Nat)
    (hBound : ∀ c ∈ cs, c.kind = .oct → c.edges ≤ M) :
    sumOctEdges cs ≤ sumOctCount cs * M := by
  induction cs with
  | nil => simp [sumOctEdges, sumOctCount, sumNat]
  | cons c rest ih =>
    simp only [sumOctEdges, sumOctCount, sumNat] at ih ⊢
    have hc := hBound c (List.mem_cons_self ..)
    have hr := ih (fun y hy => hBound y (List.mem_cons_of_mem c hy))
    cases hk : c.kind <;> dsimp only
    · simp only [Nat.zero_add]
      omega
    · have hce : c.edges ≤ M := hc hk
      rw [Nat.add_mul, Nat.one_mul]
      omega

theorem sumHexEdges_add_twelve_le_of_count_one (cs : List ShortFaceContact) (d : Nat)
    (hOne : sumHexCount cs = 1)
    (hBound : ∀ c ∈ cs, c.kind = .hex → c.edges + 12 ≤ d) :
    sumHexEdges cs + 12 ≤ d := by
  induction cs with
  | nil => simp [sumHexCount, sumNat] at hOne
  | cons c rest ih =>
    simp only [sumHexCount, sumHexEdges, sumNat] at hOne ⊢
    cases hk : c.kind
    · simp only [hk] at hOne ⊢
      have hRestZero : sumHexCount rest = 0 := by unfold sumHexCount; omega
      have hRestEdges : sumHexEdges rest = 0 := sumHexEdges_eq_zero_of_count_zero rest hRestZero
      unfold sumHexEdges at hRestEdges
      have hc := hBound c (List.mem_cons_self ..) hk
      omega
    · simp only [hk] at hOne ⊢
      have hRestOne : sumHexCount rest = 1 := by unfold sumHexCount; omega
      have hRec := ih hRestOne (fun y hy => hBound y (List.mem_cons_of_mem c hy))
      unfold sumHexEdges at hRec
      omega

/-! ### Part 3: Filković `(H)` Single-Face & Cyclic Dumbbell-Gap Bounds -/

/-- Filković's 16-vertex sparsity `(H)` applied to a single short face meeting a `d`-gon `F`:
    - `hex` (`6`-cycle) + `F` (`d`-cycle): `d + 6 - verts ≥ 17 ⟺ verts + 11 ≤ d`.
    - `oct` (`8`-cycle) + `F` (`d`-cycle): `d + 8 - verts ≥ 17 ⟺ verts + 9 ≤ d`. -/
def FilkovicSingleBound (d : Nat) (c : ShortFaceContact) : Prop :=
  match c.kind with
  | .hex => c.verts + 11 ≤ d
  | .oct => c.verts + 9 ≤ d

theorem filkovicSingleBound_hex_edges {d : Nat} {c : ShortFaceContact}
    (hS : FilkovicSingleBound d c) (hKind : c.kind = .hex) :
    c.edges + 12 ≤ d := by
  unfold FilkovicSingleBound at hS
  rw [hKind] at hS
  have hv := c.hVertsGe
  have hr := c.hRunsPos
  omega

theorem filkovicSingleBound_oct_edges {d : Nat} {c : ShortFaceContact}
    (hS : FilkovicSingleBound d c) (hKind : c.kind = .oct) :
    c.edges + 10 ≤ d := by
  unfold FilkovicSingleBound at hS
  rw [hKind] at hS
  have hv := c.hVertsGe
  have hr := c.hRunsPos
  omega

/-- Minimum number of non-short-face edges along `F` separating two consecutive short faces
    under Filković's 16-vertex sparsity `(H)`:
    - `DB(6, 6, l)` has `11 + l` vertices `≥ 17 ⟹ l ≥ 6`.
    - `DB(6, 8, l)` has `13 + l` vertices `≥ 17 ⟹ l ≥ 4`.
    - `DB(8, 8, l)` has `15 + l` vertices `≥ 17 ⟹ l ≥ 2`. -/
def minDumbbellGap : ShortFaceKind → ShortFaceKind → Nat
  | .hex, .hex => 6
  | .hex, .oct => 4
  | .oct, .hex => 4
  | .oct, .oct => 2

/-- Aggregate dumbbell-gap inequalities along a `d`-cycle `F`, derived from Filković's `(H)`
    on `DB(6, 6, l)`, `DB(6, 8, l)`, and `DB(8, 8, l)`. -/
structure FilkovicDumbbellGaps (d : Nat) (cs : List ShortFaceContact) : Prop where
  hHexHexGap : sumHexCount cs ≥ 2 → sumHexEdges cs + 6 * sumHexCount cs ≤ d
  hHexOctGap : sumHexCount cs ≥ 1 → sumOctCount cs ≥ 1 → sumHexEdges cs + sumOctEdges cs + 8 ≤ d
  hOctOctGap : sumOctCount cs ≥ 2 → sumOctEdges cs + 2 * sumOctCount cs ≤ d

/-- A short-face contact in cyclic order around `F`, paired with the number `gapAfter` of
    non-short-face edges immediately following it before the next touching short face. -/
structure CyclicContact extends ShortFaceContact where
  gapAfter : Nat

/-- Total edges accounted for around the cycle (`edges + gapAfter`). -/
def sumCyclicEdges (cs : List CyclicContact) : Nat :=
  sumNat cs (fun c => c.edges + c.gapAfter)

/-- Total non-short-face gap edges around the cycle. -/
def sumCyclicGaps (cs : List CyclicContact) : Nat :=
  sumNat cs (fun c => c.gapAfter)

theorem sumCyclicEdges_eq (cs : List CyclicContact) :
    sumCyclicEdges cs =
    sumHexEdges (cs.map (·.toShortFaceContact)) +
    sumOctEdges (cs.map (·.toShortFaceContact)) +
    sumCyclicGaps cs := by
  induction cs with
  | nil => simp [sumCyclicEdges, sumHexEdges, sumOctEdges, sumCyclicGaps, sumNat]
  | cons c rest ih =>
    simp only [sumCyclicEdges, sumHexEdges, sumOctEdges, sumCyclicGaps, List.map_cons, sumNat] at ih ⊢
    cases c.kind <;> dsimp only <;> omega

theorem sumCyclicGaps_eq_finRange (cs : List CyclicContact) :
    sumCyclicGaps cs = sumNat (List.finRange cs.length) (fun i => cs[i].gapAfter) := by
  induction cs with
  | nil => simp [sumCyclicGaps, sumNat]
  | cons c rest ih =>
    simp only [sumCyclicGaps, sumNat, List.length_cons, List.finRange_succ, sumNat_map] at ih ⊢
    rw [ih]
    rfl

theorem sumHexCount_map_eq_finRange (cs : List CyclicContact) :
    sumHexCount (cs.map (·.toShortFaceContact)) =
    sumNat (List.finRange cs.length) (fun i => match cs[i].kind with | .hex => 1 | .oct => 0) := by
  induction cs with
  | nil => simp [sumHexCount, sumNat]
  | cons c rest ih =>
    simp only [sumHexCount, List.map_cons, sumNat, List.length_cons, List.finRange_succ, sumNat_map] at ih ⊢
    rw [ih]
    rfl

theorem sumOctCount_map_eq_finRange (cs : List CyclicContact) :
    sumOctCount (cs.map (·.toShortFaceContact)) =
    sumNat (List.finRange cs.length) (fun i => match cs[i].kind with | .hex => 0 | .oct => 1) := by
  induction cs with
  | nil => simp [sumOctCount, sumNat]
  | cons c rest ih =>
    simp only [sumOctCount, List.map_cons, sumNat, List.length_cons, List.finRange_succ, sumNat_map] at ih ⊢
    rw [ih]
    rfl

/-- Helper: if a cyclic sequence of length `k > 0` contains at least one `.hex` and at least
    one `.oct`, then there exists an index `i` with `cs[i].kind = .hex` and
    `cs[next i].kind = .oct`. -/
theorem exists_hex_to_oct_transition (cs : List CyclicContact) (hPos : 0 < cs.length)
    (hExHex : ∃ i : Fin cs.length, cs[i].kind = .hex)
    (hExOct : ∃ j : Fin cs.length, cs[j].kind = .oct) :
    ∃ i : Fin cs.length, cs[i].kind = .hex ∧ cs[finNext hPos i].kind = .oct := by
  by_cases hEx : ∃ i : Fin cs.length, cs[i].kind = .hex ∧ cs[finNext hPos i].kind = .oct
  · exact hEx
  · exfalso
    have hStep : ∀ i : Fin cs.length, cs[i].kind = .hex → cs[finNext hPos i].kind = .hex := by
      intro i hi
      cases hNext : cs[finNext hPos i].kind
      · rfl
      · exact absurd ⟨i, hi, hNext⟩ hEx
    obtain ⟨i0, hi0⟩ := hExHex
    have hWalk : ∀ t : Nat,
        cs[(⟨(i0.val + t) % cs.length, Nat.mod_lt _ hPos⟩ : Fin cs.length)].kind = .hex := by
      intro t
      induction t with
      | zero =>
        have hEq : (⟨(i0.val + 0) % cs.length, Nat.mod_lt _ hPos⟩ : Fin cs.length) = i0 := by
          apply Fin.ext
          simp only [Nat.add_zero]
          exact Nat.mod_eq_of_lt i0.isLt
        rw [hEq]
        exact hi0
      | succ t ih =>
        have hNextEq :
            finNext hPos (⟨(i0.val + t) % cs.length, Nat.mod_lt _ hPos⟩ : Fin cs.length) =
            (⟨(i0.val + (t + 1)) % cs.length, Nat.mod_lt _ hPos⟩ : Fin cs.length) := by
          apply Fin.ext
          simp only [finNext]
          rw [Nat.mod_add_mod, Nat.add_assoc]
        rw [← hNextEq]
        exact hStep _ ih
    obtain ⟨j, hj⟩ := hExOct
    let t := j.val + cs.length - i0.val
    have hReach : (i0.val + t) % cs.length = j.val := by
      have hSum : i0.val + t = j.val + cs.length := by omega
      rw [hSum, Nat.add_mod_right]
      exact Nat.mod_eq_of_lt j.isLt
    have hIdx : (⟨(i0.val + t) % cs.length, Nat.mod_lt _ hPos⟩ : Fin cs.length) = j := by
      apply Fin.ext; exact hReach
    have hHexJ : cs[j].kind = .hex := by
      have hW := hWalk t
      simp only [hIdx] at hW
      exact hW
    rw [hHexJ] at hj
    cases hj

/-- Symmetric helper: if a cyclic sequence contains both `.hex` and `.oct`, then there exists
    an index `j` with `cs[j].kind = .oct` and `cs[next j].kind = .hex`. -/
theorem exists_oct_to_hex_transition (cs : List CyclicContact) (hPos : 0 < cs.length)
    (hExHex : ∃ i : Fin cs.length, cs[i].kind = .hex)
    (hExOct : ∃ j : Fin cs.length, cs[j].kind = .oct) :
    ∃ j : Fin cs.length, cs[j].kind = .oct ∧ cs[finNext hPos j].kind = .hex := by
  by_cases hEx : ∃ j : Fin cs.length, cs[j].kind = .oct ∧ cs[finNext hPos j].kind = .hex
  · exact hEx
  · exfalso
    have hStep : ∀ j : Fin cs.length, cs[j].kind = .oct → cs[finNext hPos j].kind = .oct := by
      intro j hj
      cases hNext : cs[finNext hPos j].kind
      · exact absurd ⟨j, hj, hNext⟩ hEx
      · rfl
    obtain ⟨j0, hj0⟩ := hExOct
    have hWalk : ∀ t : Nat,
        cs[(⟨(j0.val + t) % cs.length, Nat.mod_lt _ hPos⟩ : Fin cs.length)].kind = .oct := by
      intro t
      induction t with
      | zero =>
        have hEq : (⟨(j0.val + 0) % cs.length, Nat.mod_lt _ hPos⟩ : Fin cs.length) = j0 := by
          apply Fin.ext
          simp only [Nat.add_zero]
          exact Nat.mod_eq_of_lt j0.isLt
        rw [hEq]
        exact hj0
      | succ t ih =>
        have hNextEq :
            finNext hPos (⟨(j0.val + t) % cs.length, Nat.mod_lt _ hPos⟩ : Fin cs.length) =
            (⟨(j0.val + (t + 1)) % cs.length, Nat.mod_lt _ hPos⟩ : Fin cs.length) := by
          apply Fin.ext
          simp only [finNext]
          rw [Nat.mod_add_mod, Nat.add_assoc]
        rw [← hNextEq]
        exact hStep _ ih
    obtain ⟨i, hi⟩ := hExHex
    let t := i.val + cs.length - j0.val
    have hReach : (j0.val + t) % cs.length = i.val := by
      have hSum : j0.val + t = i.val + cs.length := by omega
      rw [hSum, Nat.add_mod_right]
      exact Nat.mod_eq_of_lt i.isLt
    have hIdx : (⟨(j0.val + t) % cs.length, Nat.mod_lt _ hPos⟩ : Fin cs.length) = i := by
      apply Fin.ext; exact hReach
    have hOctI : cs[i].kind = .oct := by
      have hW := hWalk t
      simp only [hIdx] at hW
      exact hW
    rw [hOctI] at hi
    cases hi

theorem exists_hex_of_sumHexCount_pos (cs : List CyclicContact)
    (hPos : sumHexCount (cs.map (·.toShortFaceContact)) ≥ 1) :
    ∃ i : Fin cs.length, cs[i].kind = .hex := by
  induction cs with
  | nil => simp [sumHexCount, sumNat] at hPos
  | cons c rest ih =>
    simp only [sumHexCount, List.map_cons, sumNat] at hPos
    cases hk : c.kind
    · exact ⟨⟨0, by simp⟩, hk⟩
    · rw [hk] at hPos
      dsimp only at hPos
      have hRestPos : sumHexCount (rest.map (·.toShortFaceContact)) ≥ 1 := by
        unfold sumHexCount; omega
      obtain ⟨i, hi⟩ := ih hRestPos
      exact ⟨Fin.succ i, hi⟩

theorem exists_oct_of_sumOctCount_pos (cs : List CyclicContact)
    (hPos : sumOctCount (cs.map (·.toShortFaceContact)) ≥ 1) :
    ∃ j : Fin cs.length, cs[j].kind = .oct := by
  induction cs with
  | nil => simp [sumOctCount, sumNat] at hPos
  | cons c rest ih =>
    simp only [sumOctCount, List.map_cons, sumNat] at hPos
    cases hk : c.kind
    · rw [hk] at hPos
      dsimp only at hPos
      have hRestPos : sumOctCount (rest.map (·.toShortFaceContact)) ≥ 1 := by
        unfold sumOctCount; omega
      obtain ⟨j, hj⟩ := ih hRestPos
      exact ⟨Fin.succ j, hj⟩
    · exact ⟨⟨0, by simp⟩, hk⟩

/-- **Cyclic Dumbbell-Gap Derivation**:
    Any cyclic sequence `cs : List CyclicContact` whose total edges + gaps fit in `d`
    and whose adjacent pairs (when `cs.length ≥ 2`) satisfy Filković's dumbbell-gap lower
    bound `minDumbbellGap` (`hex–hex ≥ 6`, `hex–oct ≥ 4`, `oct–oct ≥ 2`) automatically
    satisfies `FilkovicDumbbellGaps d (cs.map (·.toShortFaceContact))`!

    Proved cleanly via a telescoping potential `Ψ(.oct) = 2, Ψ(.hex) = 0` for `hHexHexGap`,
    cyclic transition existence for `hHexOctGap`, and uniform `gap ≥ 2` for `hOctOctGap`. -/
theorem cyclicContacts_satisfy_dumbbellGaps (d : Nat) (cs : List CyclicContact)
    (hTotal : sumCyclicEdges cs ≤ d)
    (hAdjGap : ∀ (hLen : cs.length ≥ 2) (i : Fin cs.length),
      cs[i].gapAfter ≥ minDumbbellGap cs[i].kind cs[finNext (by omega) i].kind) :
    FilkovicDumbbellGaps d (cs.map (·.toShortFaceContact)) := by
  have hLenGe : cs.length ≥
      sumHexCount (cs.map (·.toShortFaceContact)) +
      sumOctCount (cs.map (·.toShortFaceContact)) := by
    clear hTotal hAdjGap
    induction cs with
    | nil => simp [sumHexCount, sumOctCount, sumNat]
    | cons c rest ih =>
      simp only [sumHexCount, sumOctCount, List.map_cons, sumNat, List.length_cons] at ih ⊢
      cases c.kind <;> dsimp only <;> omega
  have hSplit := sumCyclicEdges_eq cs
  refine ⟨?_, ?_, ?_⟩
  · -- `hHexHexGap`: telescoping potential `Ψ(.oct) = 2, Ψ(.hex) = 0`.
    intro hHex2
    have hLen2 : cs.length ≥ 2 := by omega
    have hPos : 0 < cs.length := by omega
    let psi : Fin cs.length → Int := fun i =>
      match cs[i].kind with | .hex => 0 | .oct => 2
    have hPt : ∀ i ∈ List.finRange cs.length,
        (match cs[i].kind with | .hex => (6 : Int) | .oct => 0) ≤
        (cs[i].gapAfter : Int) + (psi (finNext hPos i) - psi i) := by
      intro i _
      have hG := hAdjGap hLen2 i
      dsimp only [psi]
      cases h1 : cs[i].kind <;> cases h2 : cs[finNext hPos i].kind
      · rw [h1, h2] at hG; simp only [minDumbbellGap] at hG; dsimp only; omega
      · rw [h1, h2] at hG; simp only [minDumbbellGap] at hG; dsimp only; omega
      · rw [h1, h2] at hG; simp only [minDumbbellGap] at hG; dsimp only; omega
      · rw [h1, h2] at hG; simp only [minDumbbellGap] at hG; dsimp only; omega
    have hSumLe := sumInt_le (List.finRange cs.length) _ _ hPt
    rw [sumInt_add, sumInt_cyclic_telescope hPos psi, Int.add_zero] at hSumLe
    have hLhs :
        sumInt (List.finRange cs.length)
          (fun i => match cs[i].kind with | .hex => (6 : Int) | .oct => 0) =
        6 * (sumHexCount (cs.map (·.toShortFaceContact)) : Int) := by
      rw [sumHexCount_map_eq_finRange, sumNat_cast_int, ← sumInt_mul_left]
      apply sumInt_congr
      intro i _
      cases cs[i].kind <;> simp
    have hRhs :
        sumInt (List.finRange cs.length) (fun i => (cs[i].gapAfter : Int)) =
        (sumCyclicGaps cs : Int) := by
      rw [sumCyclicGaps_eq_finRange, sumNat_cast_int]
    rw [hLhs, hRhs] at hSumLe
    omega
  · -- `hHexOctGap`: at least one `.hex → .oct` and one `.oct → .hex` transition (`4 + 4 = 8`).
    intro hHex1 hOct1
    have hLen2 : cs.length ≥ 2 := by omega
    have hPos : 0 < cs.length := by omega
    have hExHex := exists_hex_of_sumHexCount_pos cs hHex1
    have hExOct := exists_oct_of_sumOctCount_pos cs hOct1
    obtain ⟨i, hiHex, hiNextOct⟩ := exists_hex_to_oct_transition cs hPos hExHex hExOct
    obtain ⟨j, hjOct, hjNextHex⟩ := exists_oct_to_hex_transition cs hPos hExHex hExOct
    have hNe : i ≠ j := by
      intro hEq
      rw [hEq, hjOct] at hiHex
      cases hiHex
    have hGi : cs[i].gapAfter ≥ 4 := by
      have hG := hAdjGap hLen2 i
      rw [hiHex, hiNextOct] at hG
      exact hG
    have hGj : cs[j].gapAfter ≥ 4 := by
      have hG := hAdjGap hLen2 j
      rw [hjOct, hjNextHex] at hG
      exact hG
    have hPair : cs[i].gapAfter + cs[j].gapAfter ≤ sumCyclicGaps cs := by
      rw [sumCyclicGaps_eq_finRange]
      exact sumNat_ge_pair (List.finRange cs.length) (fun k => cs[k].gapAfter)
        (List.nodup_finRange cs.length) (List.mem_finRange i) (List.mem_finRange j) hNe
    omega
  · -- `hOctOctGap`: every gap is `≥ 2`, so `sumCyclicGaps ≥ 2 * cs.length ≥ 2 * sumOctCount`.
    intro hOct2
    have hLen2 : cs.length ≥ 2 := by omega
    have hPos : 0 < cs.length := by omega
    have hGapsGe : 2 * cs.length ≤ sumCyclicGaps cs := by
      rw [sumCyclicGaps_eq_finRange]
      have hLe : sumNat (List.finRange cs.length) (fun _ => 2) ≤
          sumNat (List.finRange cs.length) (fun i => cs[i].gapAfter) := by
        apply sumNat_le
        intro i _
        have hG := hAdjGap hLen2 i
        cases h1 : cs[i].kind <;> cases h2 : cs[finNext hPos i].kind
        · rw [h1, h2] at hG; simp only [minDumbbellGap] at hG; omega
        · rw [h1, h2] at hG; simp only [minDumbbellGap] at hG; omega
        · rw [h1, h2] at hG; simp only [minDumbbellGap] at hG; omega
        · rw [h1, h2] at hG; simp only [minDumbbellGap] at hG; omega
      rw [sumNat_const, List.length_finRange] at hLe
      exact hLe
    omega

/-! ### Part 4: Contact-Level Derivations of `hD12OctEndpoints`, `hD14Local`, `hD16Local`, `hDGe18Local` -/

/-- **Case `d = 12` (`hD12OctEndpoints`)**:
    Under Filković's single-face bound (`verts + 11 ≤ 12` for hex, `verts + 9 ≤ 12` for oct),
    our certified $\Theta(2,6,10)$ exclusion (`edges ≤ 1` for octagons on a `12`-gon),
    vertex-disjointness (`sumContactVerts ≤ 12`), and endpoint accounting (`nonDeg2 ≥ 2 * sumRuns`),
    every `12`-gon satisfies `h = 0`, `o ≤ 6`, and `nonDeg2 ≥ 2 * o`. -/
theorem d12_oct_endpoints_from_contacts
    (cs : List ShortFaceContact) (nonDeg2 : Nat)
    (hSingle : ∀ c ∈ cs, FilkovicSingleBound 12 c)
    (hTheta2610 : ∀ c ∈ cs, c.kind = .oct → c.edges ≤ 1)
    (hVerts : sumContactVerts cs ≤ 12)
    (hNonDeg2 : nonDeg2 ≥ sumEndpoints cs) :
    sumHexEdges cs = 0 ∧
    sumOctEdges cs ≤ 6 ∧
    nonDeg2 ≥ 2 * sumOctEdges cs := by
  have hNoHex : sumHexCount cs = 0 := by
    clear hTheta2610 hVerts hNonDeg2
    induction cs with
    | nil => rfl
    | cons c rest ih =>
      simp only [sumHexCount, sumNat]
      have hc := hSingle c (List.mem_cons_self ..)
      cases hk : c.kind
      · exfalso
        have hEdge := filkovicSingleBound_hex_edges hc hk
        have hPos := c.hEdgesPos
        omega
      · dsimp only
        have hRest := ih (fun y hy => hSingle y (List.mem_cons_of_mem c hy))
        unfold sumHexCount at hRest
        omega
  have hHexZero : sumHexEdges cs = 0 := sumHexEdges_eq_zero_of_count_zero cs hNoHex
  have hOctLeCount : sumOctEdges cs ≤ sumOctCount cs := by
    have := sumOctEdges_le_count_mul cs 1 hTheta2610
    omega
  have hCountLeRuns : sumOctCount cs ≤ sumRuns cs := by
    have := sumCount_le_sumRuns cs
    omega
  have hVertsLower := sumHexEdges_add_sumOctEdges_add_sumRuns_le_verts cs
  unfold sumEndpoints at hNonDeg2
  omega

/-- **Case `d = 14` (`hD14Local`)**:
    Proves the exact disjunction of `CellularCore.hD14Local` directly from
    `FilkovicSingleBound 14`, `FilkovicDumbbellGaps 14`, vertex-disjointness,
    and endpoint accounting (`nonDeg2 ≥ 2 * sumRuns`). -/
theorem d14_local_from_contacts
    (cs : List ShortFaceContact) (nonDeg2 : Nat)
    (hSingle : ∀ c ∈ cs, FilkovicSingleBound 14 c)
    (hGaps : FilkovicDumbbellGaps 14 cs)
    (hVerts : sumContactVerts cs ≤ 14)
    (hNonDeg2 : nonDeg2 ≥ sumEndpoints cs) :
    let h := sumHexEdges cs
    let o := sumOctEdges cs
    (h = 0 ∧ o ≤ 6) ∨
    (h = 0 ∧ o ≤ 8 ∧ nonDeg2 ≥ 4) ∨
    (h ≤ 2 ∧ o = 0) ∨
    (h ≥ 1 ∧ o ≥ 1 ∧ h ≤ 2 ∧ h + o ≤ 6 ∧ nonDeg2 ≥ 4) := by
  dsimp only
  have hHexMax : sumHexEdges cs ≤ 2 * sumHexCount cs := by
    have h1 := sumHexEdges_le_count_mul cs 2 (fun c hc hk => by
      have := filkovicSingleBound_hex_edges (hSingle c hc) hk; omega)
    omega
  have hOctMax : sumOctEdges cs ≤ 4 * sumOctCount cs := by
    have h1 := sumOctEdges_le_count_mul cs 4 (fun c hc hk => by
      have := filkovicSingleBound_oct_edges (hSingle c hc) hk; omega)
    omega
  have hRunsGe := sumCount_le_sumRuns cs
  have _ := hVerts
  unfold sumEndpoints at hNonDeg2
  have hHexLe2 : sumHexEdges cs ≤ 2 := by
    by_cases hC2 : sumHexCount cs ≥ 2
    · have hGap := hGaps.hHexHexGap hC2
      omega
    · omega
  by_cases hh0 : sumHexEdges cs = 0
  · by_cases hoC2 : sumOctCount cs ≥ 2
    · right; left
      by_cases hoC3 : sumOctCount cs ≥ 3
      · have hGap := hGaps.hOctOctGap (by omega)
        exact ⟨hh0, by omega, by omega⟩
      · exact ⟨hh0, by omega, by omega⟩
    · left
      exact ⟨hh0, by omega⟩
  · have hHexC1 : sumHexCount cs ≥ 1 := by
      by_cases h0 : sumHexCount cs = 0
      · exact absurd (sumHexEdges_eq_zero_of_count_zero cs h0) hh0
      · omega
    by_cases ho0 : sumOctEdges cs = 0
    · right; right; left
      exact ⟨hHexLe2, ho0⟩
    · have hOctC1 : sumOctCount cs ≥ 1 := by
        by_cases h0 : sumOctCount cs = 0
        · exact absurd (sumOctEdges_eq_zero_of_count_zero cs h0) ho0
        · omega
      have hHO := hGaps.hHexOctGap hHexC1 hOctC1
      right; right; right
      exact ⟨by omega, by omega, hHexLe2, by omega, by omega⟩

/-- **Case `d = 16` (`hD16Local`)**:
    Proves the exact disjunction of `CellularCore.hD16Local` directly from
    `FilkovicSingleBound 16`, `FilkovicDumbbellGaps 16`, vertex-disjointness,
    and endpoint accounting (`nonDeg2 ≥ 2 * sumRuns`). -/
theorem d16_local_from_contacts
    (cs : List ShortFaceContact) (nonDeg2 : Nat)
    (hSingle : ∀ c ∈ cs, FilkovicSingleBound 16 c)
    (hGaps : FilkovicDumbbellGaps 16 cs)
    (hVerts : sumContactVerts cs ≤ 16)
    (hNonDeg2 : nonDeg2 ≥ sumEndpoints cs) :
    let h := sumHexEdges cs
    let o := sumOctEdges cs
    (h = 0 ∧ o ≤ 12) ∨
    (h ≤ 4 ∧ o = 0) ∨
    (h ≥ 1 ∧ o ≥ 1 ∧ h ≤ 4 ∧ h + o ≤ 8 ∧ nonDeg2 ≥ 4) := by
  dsimp only
  have hHexMax : sumHexEdges cs ≤ 4 * sumHexCount cs := by
    have h1 := sumHexEdges_le_count_mul cs 4 (fun c hc hk => by
      have := filkovicSingleBound_hex_edges (hSingle c hc) hk; omega)
    omega
  have hOctMax : sumOctEdges cs ≤ 6 * sumOctCount cs := by
    have h1 := sumOctEdges_le_count_mul cs 6 (fun c hc hk => by
      have := filkovicSingleBound_oct_edges (hSingle c hc) hk; omega)
    omega
  have hRunsGe := sumCount_le_sumRuns cs
  have _ := hVerts
  unfold sumEndpoints at hNonDeg2
  have hHexLe4 : sumHexEdges cs ≤ 4 := by
    by_cases hC2 : sumHexCount cs ≥ 2
    · have hGap := hGaps.hHexHexGap hC2
      omega
    · omega
  by_cases hh0 : sumHexEdges cs = 0
  · left
    by_cases hoC3 : sumOctCount cs ≥ 3
    · have hGap := hGaps.hOctOctGap (by omega)
      exact ⟨hh0, by omega⟩
    · exact ⟨hh0, by omega⟩
  · have hHexC1 : sumHexCount cs ≥ 1 := by
      by_cases h0 : sumHexCount cs = 0
      · exact absurd (sumHexEdges_eq_zero_of_count_zero cs h0) hh0
      · omega
    by_cases ho0 : sumOctEdges cs = 0
    · right; left
      exact ⟨hHexLe4, ho0⟩
    · have hOctC1 : sumOctCount cs ≥ 1 := by
        by_cases h0 : sumOctCount cs = 0
        · exact absurd (sumOctEdges_eq_zero_of_count_zero cs h0) ho0
        · omega
      have hHO := hGaps.hHexOctGap hHexC1 hOctC1
      right; right
      exact ⟨by omega, by omega, hHexLe4, by omega, by omega⟩

/-- **Case `d ≥ 18` (`hDGe18Local`)**:
    Proves the exact disjunction of `CellularCore.hDGe18Local` directly from
    `FilkovicSingleBound d`, `FilkovicDumbbellGaps d`, and vertex-disjointness. -/
theorem dge18_local_from_contacts
    (d : Nat) (hd : d ≥ 18) (cs : List ShortFaceContact)
    (hSingle : ∀ c ∈ cs, FilkovicSingleBound d c)
    (hGaps : FilkovicDumbbellGaps d cs)
    (hVerts : sumContactVerts cs ≤ d) :
    let h := sumHexEdges cs
    let o := sumOctEdges cs
    (h = 0 ∧ o ≤ d) ∨
    (o = 0 ∧ h + 12 ≤ d) ∨
    (h ≥ 1 ∧ o ≥ 1 ∧ h + 12 ≤ d ∧ h + o + 8 ≤ d) := by
  dsimp only
  have hVertsLower := sumHexEdges_add_sumOctEdges_add_sumRuns_le_verts cs
  have _ := hd
  by_cases hh0 : sumHexEdges cs = 0
  · left
    exact ⟨hh0, by omega⟩
  · have hHexC1 : sumHexCount cs ≥ 1 := by
      by_cases h0 : sumHexCount cs = 0
      · exact absurd (sumHexEdges_eq_zero_of_count_zero cs h0) hh0
      · omega
    have hHexPlus12 : sumHexEdges cs + 12 ≤ d := by
      by_cases hC2 : sumHexCount cs ≥ 2
      · have hGap := hGaps.hHexHexGap hC2
        omega
      · have hC1Eq : sumHexCount cs = 1 := by omega
        exact sumHexEdges_add_twelve_le_of_count_one cs d hC1Eq
          (fun c hc hk => filkovicSingleBound_hex_edges (hSingle c hc) hk)
    by_cases ho0 : sumOctEdges cs = 0
    · right; left
      exact ⟨ho0, hHexPlus12⟩
    · have hOctC1 : sumOctCount cs ≥ 1 := by
        by_cases h0 : sumOctCount cs = 0
        · exact absurd (sumOctEdges_eq_zero_of_count_zero cs h0) ho0
        · omega
      have hHO := hGaps.hHexOctGap hHexC1 hOctC1
      right; right
      exact ⟨by omega, by omega, hHexPlus12, hHO⟩

/-- **Unified Bridge to `LongFaceAdmissible`**:
    Combines `d12_oct_endpoints_from_contacts`, `d14_local_from_contacts`,
    `d16_local_from_contacts`, and `dge18_local_from_contacts` to discharge
    `LongFaceAdmissible F` directly from contact data when `q2 ≤ 2 * (d - nonDeg2)`. -/
theorem longFaceAdmissible_from_contacts
    (F : LongFaceData) (cs : List ShortFaceContact) (nonDeg2 : Nat)
    (hH : F.h = sumHexEdges cs)
    (hO : F.o = sumOctEdges cs)
    (hSingle : ∀ c ∈ cs, FilkovicSingleBound F.d c)
    (hGaps : FilkovicDumbbellGaps F.d cs)
    (hTheta2610 : F.d = 12 → ∀ c ∈ cs, c.kind = .oct → c.edges ≤ 1)
    (hVerts : sumContactVerts cs ≤ F.d)
    (hNonDeg2 : nonDeg2 ≥ sumEndpoints cs)
    (hQ2 : F.q2 ≤ 2 * (F.d - nonDeg2)) :
    LongFaceAdmissible F := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro hd12
    have h12 := d12_oct_endpoints_from_contacts cs nonDeg2
      (by simpa [hd12] using hSingle)
      (hTheta2610 hd12)
      (by simpa [hd12] using hVerts)
      hNonDeg2
    rcases h12 with ⟨hh0, ho6, hND⟩
    rw [hH, hO]
    refine ⟨hh0, ho6, sumOctEdges cs, by omega, ?_⟩
    rw [hd12] at hQ2
    omega
  · intro hd14
    have h14 := d14_local_from_contacts cs nonDeg2
      (by simpa [hd14] using hSingle)
      (by simpa [hd14] using hGaps)
      (by simpa [hd14] using hVerts)
      hNonDeg2
    rw [hd14] at hQ2
    rw [hH, hO]
    rcases h14 with hA | ⟨hh0, ho8, hND⟩ | hC | ⟨hh1, ho1, hh2, hSum, hND⟩
    · exact Or.inl hA
    · right; left; exact ⟨hh0, ho8, by omega⟩
    · right; right; left; exact hC
    · right; right; right; exact ⟨hh1, ho1, hh2, hSum, by omega⟩
  · intro hd16
    have h16 := d16_local_from_contacts cs nonDeg2
      (by simpa [hd16] using hSingle)
      (by simpa [hd16] using hGaps)
      (by simpa [hd16] using hVerts)
      hNonDeg2
    rw [hd16] at hQ2
    rw [hH, hO]
    rcases h16 with hA | hB | ⟨hh1, ho1, hh4, hSum, hND⟩
    · exact Or.inl hA
    · right; left; exact hB
    · right; right; exact ⟨hh1, ho1, hh4, hSum, by omega⟩
  · intro hd18
    have h18 := dge18_local_from_contacts F.d hd18 cs hSingle hGaps hVerts
    rw [hH, hO]
    exact h18

/-! ### Part 5: Direct List-Level Cyclic-Walk Theorem (`d12_cyclic_walk_endpoints`) -/

/-- **General Cyclic-Walk Non-Adjacent Endpoints Theorem**:
    On any cyclic facial walk `sides : List (Fin n × Fin f)` of positive length `L`,
    if no two `isOct`-marked sides are cyclically adjacent and every `isOct`-marked side
    has both of its endpoints (`sides[i].1` and `sides[(i + 1) % L].1`) satisfying `isNonDeg2`,
    then `2 * o ≤ L` and `nonDeg2 ≥ 2 * o`. -/
theorem cyclic_walk_nonadj_endpoints {n f : Nat}
    (sides : List (Fin n × Fin f))
    (isOct : Fin f → Bool)
    (isNonDeg2 : Fin n → Bool)
    (hPos : 0 < sides.length)
    (hNoAdjOct : ∀ i : Fin sides.length,
      isOct (sides[i]).2 = true →
      isOct (sides[finNext hPos i]).2 = false)
    (hOctEndpoints : ∀ i : Fin sides.length,
      isOct (sides[i]).2 = true →
      isNonDeg2 (sides[i]).1 = true ∧
      isNonDeg2 (sides[finNext hPos i]).1 = true) :
    let o := (sides.filter (fun p => isOct p.2)).length
    let nonDeg2 := (sides.filter (fun p => isNonDeg2 p.1)).length
    2 * o ≤ sides.length ∧ nonDeg2 ≥ 2 * o := by
  dsimp only
  let a : Fin sides.length → Nat := fun i => if isOct (sides[i]).2 then 1 else 0
  let b : Fin sides.length → Nat := fun i => if isNonDeg2 (sides[i]).1 then 1 else 0
  have hoEq : (sides.filter (fun p => isOct p.2)).length =
      sumNat (List.finRange sides.length) a :=
    filter_len_eq_sumNat_finRange sides (fun p => isOct p.2)
  have hbEq : (sides.filter (fun p => isNonDeg2 p.1)).length =
      sumNat (List.finRange sides.length) b :=
    filter_len_eq_sumNat_finRange sides (fun p => isNonDeg2 p.1)
  have hShiftA : sumNat (List.finRange sides.length) (fun i => a (finNext hPos i)) =
      sumNat (List.finRange sides.length) a :=
    sumNat_cyclic_shift hPos a
  have hShiftB : sumNat (List.finRange sides.length) (fun i => b (finNext hPos i)) =
      sumNat (List.finRange sides.length) b :=
    sumNat_cyclic_shift hPos b
  have hPtOne : ∀ i ∈ List.finRange sides.length, a i + a (finNext hPos i) ≤ 1 := by
    intro i _
    dsimp only [a]
    cases hi : isOct (sides[i]).2
    · cases hni : isOct (sides[finNext hPos i]).2 <;> simp
    · have hNextFalse := hNoAdjOct i hi
      rw [hNextFalse]
      decide
  have hPtB : ∀ i ∈ List.finRange sides.length,
      a i + a (finNext hPos i) ≤ b (finNext hPos i) := by
    intro i _
    dsimp only [a, b]
    cases hi : isOct (sides[i]).2
    · cases hni : isOct (sides[finNext hPos i]).2
      · simp
      · have hEnd := (hOctEndpoints (finNext hPos i) hni).1
        rw [hEnd]
        decide
    · have hNextFalse := hNoAdjOct i hi
      have hEnd := (hOctEndpoints i hi).2
      rw [hNextFalse, hEnd]
      decide
  have hSumOne :
      sumNat (List.finRange sides.length) (fun i => a i + a (finNext hPos i)) ≤
      sumNat (List.finRange sides.length) (fun _ => 1) :=
    sumNat_le _ _ _ hPtOne
  have hSumB :
      sumNat (List.finRange sides.length) (fun i => a i + a (finNext hPos i)) ≤
      sumNat (List.finRange sides.length) (fun i => b (finNext hPos i)) :=
    sumNat_le _ _ _ hPtB
  rw [sumNat_add, hShiftA, sumNat_const, List.length_finRange] at hSumOne
  rw [sumNat_add, hShiftA, hShiftB] at hSumB
  rw [hoEq, hbEq]
  omega

/-- **Direct List-Level `d = 12` Cyclic-Walk Theorem (`d12_cyclic_walk_endpoints`)**:
    On any `12`-gon boundary walk `sides : List (Fin n × Fin f)` of length `12`, if no two
    octagon-facing sides are adjacent in the cyclic list and every octagon-facing side has
    both of its endpoints of degree `≥ 3` (`isNonDeg2`), then `o ≤ 6` and `nonDeg2 ≥ 2 * o`.
    Directly discharges `CellularCore.hD12OctEndpoints`! -/
theorem d12_cyclic_walk_endpoints {n f : Nat}
    (sides : List (Fin n × Fin f))
    (isOct : Fin f → Bool)
    (isNonDeg2 : Fin n → Bool)
    (hLen : sides.length = 12)
    (hNoAdjOct : ∀ i : Fin sides.length,
      isOct (sides[i]).2 = true →
      isOct (sides[finNext (by omega) i]).2 = false)
    (hOctEndpoints : ∀ i : Fin sides.length,
      isOct (sides[i]).2 = true →
      isNonDeg2 (sides[i]).1 = true ∧
      isNonDeg2 (sides[finNext (by omega) i]).1 = true) :
    let o := (sides.filter (fun p => isOct p.2)).length
    let nonDeg2 := (sides.filter (fun p => isNonDeg2 p.1)).length
    o ≤ 6 ∧ nonDeg2 ≥ 2 * o := by
  have h := cyclic_walk_nonadj_endpoints sides isOct isNonDeg2 (by omega) hNoAdjOct hOctEndpoints
  dsimp only at h ⊢
  omega

end Db666

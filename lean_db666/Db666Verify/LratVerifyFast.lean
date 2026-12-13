import Db666Verify.LratVerify

/-!
# LratVerifyFast: Formally Verified $O(1)$ `Array`-Backed LRAT Proof Checker

Provides a high-performance, 100% kernel-verified LRAT checker (`0 sorry`, `0` custom axioms,
`0 native_decide`, `0` warnings) designed to verify 100+ MiB CaDiCaL/Kissat LRAT proofs
in seconds via RC=1 in-place `Array` updates:

1. **$O(1)$ Clause Database (`FastClauseDB := Array (Option Clause)`)**:
   - `fastDbLookup`: $O(1)$ array lookup.
   - `fastDbDeleteOne` / `fastDbDelete`: $O(1)$ per deleted ID in-place slot clearing.
   - `fastDbSet`: $O(1)$ amortized in-place append/update.
2. **$O(1)$ Reusable Mark Array (`marks : Array UInt8`) + Trail (`trail : Array Nat`)**:
   - `0` = unassigned, `1` = false, `2` = true.
   - Single-pass zero-allocation `scanClauseAux` for unit/conflict detection.
   - `unwind` resets only touched variables (`O(|trail|)`) for both RUP cleanup and RAT
     sub-check backtracking, preserving `MarksSub` and `FastState.Clean`.
3. **Full RUP + RAT + Deletion State Machine (`FastState`, `stepFast`, `checkLratFast`)**:
   - `stepFast_sound`: proves every accepted step preserves `FastState.Clean` and
     equisatisfiability (`∃ a, fastDbEval a st.db → st'.unsat = false ∧ ∃ a', fastDbEval a' st'.db`).
   - `checkLratFast_sound`: proves any accepted proof derives unsatisfiability
     (`∀ a : Assign, ¬ fastDbEval a db`).
4. **Kernel Witnesses**:
   - `cadical_php32_lrat_fast_verified` and `lrat_rat_delete_fast_verified` verified directly
     inside the Lean 4 kernel via `decide`.
-/

namespace Db666

/-! ## 1. $O(1)$ `Array (Option Clause)` Database & Semantics -/

/-- $O(1)$ random-access LRAT clause database indexed by 1-based clause ID. -/
abbrev FastClauseDB := Array (Option Clause)

/-- Semantic satisfaction of a `FastClauseDB` under assignment `a`. -/
def fastDbEval (a : Assign) (db : FastClauseDB) : Prop :=
  ∀ (id : Nat) (c : Clause), db[id]? = some (some c) → Clause.eval a c = true

/-- $O(1)$ lookup of a clause by ID. -/
@[inline] def fastDbLookup (db : FastClauseDB) (id : Nat) : Option Clause :=
  if h : id < db.size then db[id] else none

theorem fastDbLookup_eq_some_iff (db : FastClauseDB) (id : Nat) (c : Clause) :
    fastDbLookup db id = some c ↔ db[id]? = some (some c) := by
  unfold fastDbLookup
  by_cases h : id < db.size
  · simp [h]
  · simp [h]

theorem fastDbEval_of_lookup {a : Assign} {db : FastClauseDB} {id : Nat} {c : Clause}
    (hdb : fastDbEval a db) (hl : fastDbLookup db id = some c) :
    Clause.eval a c = true :=
  hdb id c ((fastDbLookup_eq_some_iff db id c).mp hl)

/-- $O(1)$ in-place deletion of a single clause ID. -/
@[inline] def fastDbDeleteOne (db : FastClauseDB) (id : Nat) : FastClauseDB :=
  if h : id < db.size then db.set id none else db

/-- Delete a list of clause IDs in-place. -/
def fastDbDelete (db : FastClauseDB) (ids : List Nat) : FastClauseDB :=
  ids.foldl fastDbDeleteOne db

theorem fastDbEval_deleteOne {a : Assign} {db : FastClauseDB} (id : Nat)
    (hdb : fastDbEval a db) : fastDbEval a (fastDbDeleteOne db id) := by
  intro i c hi
  unfold fastDbDeleteOne at hi
  split at hi
  · rename_i hlt
    by_cases heq : id = i
    · subst heq
      rw [Array.getElem?_set_self hlt] at hi
      cases hi
    · rw [Array.getElem?_set_ne hlt heq] at hi
      exact hdb i c hi
  · exact hdb i c hi

theorem fastDbEval_delete {a : Assign} {db : FastClauseDB} {ids : List Nat}
    (hdb : fastDbEval a db) : fastDbEval a (fastDbDelete db ids) := by
  unfold fastDbDelete
  induction ids generalizing db with
  | nil => exact hdb
  | cons id rest ih => exact ih (fastDbEval_deleteOne id hdb)

/-- Append `k` `none` slots to `db`. -/
def pushNones : Nat → FastClauseDB → FastClauseDB
  | 0, db => db
  | k + 1, db => pushNones k (db.push none)

theorem pushNones_size (k : Nat) (db : FastClauseDB) :
    (pushNones k db).size = db.size + k := by
  induction k generalizing db with
  | zero => simp [pushNones]
  | succ k ih =>
    simp only [pushNones, ih, Array.size_push]
    omega

theorem pushNones_getElem?_some {k : Nat} {db : FastClauseDB} {i : Nat} {c : Clause}
    (h : (pushNones k db)[i]? = some (some c)) : db[i]? = some (some c) := by
  induction k generalizing db with
  | zero => exact h
  | succ k ih =>
    have h1 := ih h
    rw [Array.getElem?_push] at h1
    split at h1
    · cases h1
    · exact h1

/-- $O(1)$ amortized in-place insertion/update of clause `c` at `id`. -/
@[inline] def fastDbSet (db : FastClauseDB) (id : Nat) (c : Clause) : FastClauseDB :=
  if h : id < db.size then
    db.set id (some c)
  else if id == db.size then
    db.push (some c)
  else
    (pushNones (id - db.size) db).push (some c)

theorem fastDbEval_set {a : Assign} {db : FastClauseDB} {id : Nat} {c : Clause}
    (hdb : fastDbEval a db) (hc : Clause.eval a c = true) :
    fastDbEval a (fastDbSet db id c) := by
  intro i cl hi
  unfold fastDbSet at hi
  split at hi
  · rename_i hlt
    by_cases heq : id = i
    · subst heq
      rw [Array.getElem?_set_self hlt] at hi
      injection hi with h1
      injection h1 with h2
      subst h2
      exact hc
    · rw [Array.getElem?_set_ne hlt heq] at hi
      exact hdb i cl hi
  · split at hi
    · rw [Array.getElem?_push] at hi
      split at hi
      · injection hi with h1
        injection h1 with h2
        subst h2
        exact hc
      · exact hdb i cl hi
    · rw [Array.getElem?_push] at hi
      split at hi
      · injection hi with h1
        injection h1 with h2
        subst h2
        exact hc
      · exact hdb i cl (pushNones_getElem?_some hi)

theorem fastDbSet_getElem?_self (db : FastClauseDB) (id : Nat) (c : Clause) :
    (fastDbSet db id c)[id]? = some (some c) := by
  unfold fastDbSet
  split
  · rename_i hlt
    exact Array.getElem?_set_self hlt
  · rename_i hge
    split
    · rename_i heq
      have hid : id = db.size := eq_of_beq heq
      rw [Array.getElem?_push]
      simp [hid]
    · have hsz : (pushNones (id - db.size) db).size = id := by
        rw [pushNones_size]; omega
      rw [Array.getElem?_push]
      simp [hsz]

/-- Convert a sparse `ClauseDB` (`List (Nat × Clause)`) into a `FastClauseDB`. -/
def clauseDBToFast (db : ClauseDB) : FastClauseDB :=
  db.foldl (fun acc (id, c) => fastDbSet acc id c) #[]

/-! ## 2. $O(1)$ Reusable Mark Array (`marks : Array UInt8`) & Trail Unwinding -/

/-- Read the mark of variable `v` (`0` = unassigned, `1` = false, `2` = true). -/
@[inline] def getMark (marks : Array UInt8) (v : Nat) : UInt8 :=
  if h : v < marks.size then marks[v] else 0

theorem getMark_eq_of_getElem? {marks : Array UInt8} {v : Nat} :
    getMark marks v = (marks[v]?).getD 0 := by
  unfold getMark
  by_cases h : v < marks.size
  · simp [h]
  · simp [h]

/-- Append `k` zero bytes to `marks`. -/
def pushZeros : Nat → Array UInt8 → Array UInt8
  | 0, arr => arr
  | k + 1, arr => pushZeros k (arr.push 0)

theorem pushZeros_size (k : Nat) (arr : Array UInt8) :
    (pushZeros k arr).size = arr.size + k := by
  induction k generalizing arr with
  | zero => simp [pushZeros]
  | succ k ih =>
    simp only [pushZeros, ih, Array.size_push]
    omega

theorem getMark_pushZeros (k : Nat) (arr : Array UInt8) (v : Nat) :
    getMark (pushZeros k arr) v = getMark arr v := by
  induction k generalizing arr with
  | zero => rfl
  | succ k ih =>
    rw [pushZeros, ih]
    simp only [getMark_eq_of_getElem?, Array.getElem?_push]
    split
    · rename_i hv
      subst hv
      rw [Array.getElem?_eq_none (Nat.le_refl _)]
      rfl
    · rfl

/-- Set `marks[v] := val`, growing `marks` with zeros if `v ≥ marks.size`. -/
@[inline] def setMark (marks : Array UInt8) (v : Nat) (val : UInt8) : Array UInt8 :=
  if h : v < marks.size then
    marks.set v val
  else if v == marks.size then
    marks.push val
  else
    (pushZeros (v - marks.size) marks).push val

theorem getMark_setMark_self (marks : Array UInt8) (v : Nat) (val : UInt8) :
    getMark (setMark marks v val) v = val := by
  unfold setMark
  split
  · rename_i hlt
    simp [getMark_eq_of_getElem?, Array.getElem?_set_self hlt]
  · rename_i hge
    split
    · rename_i heq
      have hv : v = marks.size := eq_of_beq heq
      rw [getMark_eq_of_getElem?, Array.getElem?_push]
      simp [hv]
    · have hsz : (pushZeros (v - marks.size) marks).size = v := by
        rw [pushZeros_size]; omega
      rw [getMark_eq_of_getElem?, Array.getElem?_push]
      simp [hsz]

theorem getMark_setMark_ne (marks : Array UInt8) (v w : Nat) (val : UInt8) (hne : v ≠ w) :
    getMark (setMark marks v val) w = getMark marks w := by
  unfold setMark
  split
  · rename_i hlt
    simp [getMark_eq_of_getElem?, Array.getElem?_set_ne hlt hne]
  · rename_i hge
    split
    · rename_i heq
      have hv : v = marks.size := eq_of_beq heq
      have hne' : w ≠ marks.size := fun h => hne (hv.trans h.symm)
      rw [getMark_eq_of_getElem?, Array.getElem?_push]
      simp [hne', getMark_eq_of_getElem?]
    · have hsz : (pushZeros (v - marks.size) marks).size = v := by
        rw [pushZeros_size]; omega
      have hne' : w ≠ (pushZeros (v - marks.size) marks).size := fun h => hne (hsz.symm.trans h.symm)
      rw [getMark_eq_of_getElem?, Array.getElem?_push]
      simp only [hne', ↓reduceIte]
      rw [← getMark_eq_of_getElem?, getMark_pushZeros]

/-- Mark value indicating `l` is false under the partial assignment. -/
@[inline] def litFalseMark (l : Lit) : UInt8 := if l.pol then 1 else 2

/-- Mark value indicating `l` is true under the partial assignment. -/
@[inline] def litTrueMark (l : Lit) : UInt8 := if l.pol then 2 else 1

/-- Test in $O(1)$ whether literal `l` is falsified by `marks`. -/
@[inline] def isFalsified (marks : Array UInt8) (l : Lit) : Bool :=
  getMark marks l.var == litFalseMark l

/-- Soundness invariant: every non-zero mark in `marks` agrees with `a`. -/
def MarksSound (a : Assign) (marks : Array UInt8) : Prop :=
  ∀ v, (getMark marks v = 1 → a v = false) ∧ (getMark marks v = 2 → a v = true)

/-- Pointwise dominance: `m_new` is either `0` or equal to `m_old` at every variable. -/
def MarksSub (m_new m_old : Array UInt8) : Prop :=
  ∀ v, getMark m_new v = 0 ∨ getMark m_new v = getMark m_old v

theorem marksSub_refl (m : Array UInt8) : MarksSub m m :=
  fun _ => Or.inr rfl

theorem marksSub_trans {m1 m2 m3 : Array UInt8}
    (h12 : MarksSub m1 m2) (h23 : MarksSub m2 m3) : MarksSub m1 m3 := by
  intro v
  rcases h12 v with h0 | h1
  · exact Or.inl h0
  · rw [h1]; exact h23 v

theorem marksSound_of_marksSub {a : Assign} {m_new m_old : Array UInt8}
    (hsub : MarksSub m_new m_old) (hs : MarksSound a m_old) : MarksSound a m_new := by
  intro v
  rcases hsub v with h0 | heq
  · constructor <;> (intro h; rw [h0] at h; cases h)
  · rw [heq]; exact hs v

theorem marksSound_of_all_zero (a : Assign) (marks : Array UInt8)
    (h0 : ∀ v, getMark marks v = 0) : MarksSound a marks := by
  intro v
  constructor <;> (intro h; rw [h0 v] at h; cases h)

theorem marksSound_isFalsified {a : Assign} {marks : Array UInt8} {l : Lit}
    (hs : MarksSound a marks) (hf : isFalsified marks l = true) :
    l.eval a = false := by
  unfold isFalsified litFalseMark at hf
  have hbeq : getMark marks l.var = (if l.pol then 1 else 2) := eq_of_beq hf
  unfold Lit.eval
  cases hp : l.pol with
  | true =>
    rw [hp] at hbeq; simp only [↓reduceIte] at hbeq
    rw [(hs l.var).1 hbeq]; rfl
  | false =>
    rw [hp] at hbeq; simp only [Bool.false_eq_true, ↓reduceIte] at hbeq
    rw [(hs l.var).2 hbeq]; rfl

theorem marksSound_setMark_litTrue {a : Assign} {marks : Array UInt8} {l : Lit}
    (hs : MarksSound a marks) (hl : l.eval a = true) :
    MarksSound a (setMark marks l.var (litTrueMark l)) := by
  intro v
  by_cases hv : l.var = v
  · subst hv
    rw [getMark_setMark_self]
    unfold litTrueMark
    unfold Lit.eval at hl
    cases hp : l.pol with
    | true =>
      rw [hp] at hl
      have ha : a l.var = true := eq_of_beq hl
      simp only [↓reduceIte]
      exact ⟨(fun h => by cases h), (fun _ => ha)⟩
    | false =>
      rw [hp] at hl
      have ha : a l.var = false := eq_of_beq hl
      simp only [Bool.false_eq_true, ↓reduceIte]
      exact ⟨(fun _ => ha), (fun h => by cases h)⟩
  · rw [getMark_setMark_ne marks l.var v (litTrueMark l) hv]
    exact hs v

/-- Every variable whose mark changed from `m_old` to `m_new` is recorded in `t_new[t_old.size..]`. -/
def TrailExtends (m_old : Array UInt8) (t_old : Array Nat)
    (m_new : Array UInt8) (t_new : Array Nat) : Prop :=
  t_old.size ≤ t_new.size ∧
  ∀ v, getMark m_new v = getMark m_old v ∨
       ∃ j, t_old.size ≤ j ∧ j < t_new.size ∧ t_new[j]? = some v

theorem trailExtends_refl (m : Array UInt8) (t : Array Nat) :
    TrailExtends m t m t :=
  ⟨Nat.le_refl _, fun _ => Or.inl rfl⟩

theorem trailExtends_trans {m1 m2 m3 : Array UInt8} {t1 t2 t3 : Array Nat}
    (h12 : TrailExtends m1 t1 m2 t2) (h23 : TrailExtends m2 t2 m3 t3)
    (hpref : ∀ j, j < t2.size → t3[j]? = t2[j]?) :
    TrailExtends m1 t1 m3 t3 := by
  refine ⟨Nat.le_trans h12.1 h23.1, fun v => ?_⟩
  rcases h23.2 v with h23_eq | ⟨j, hj1, hj2, hjv⟩
  · rw [h23_eq]
    rcases h12.2 v with h12_eq | ⟨j, hj1, hj2, hjv⟩
    · exact Or.inl h12_eq
    · refine Or.inr ⟨j, hj1, Nat.lt_of_lt_of_le hj2 h23.1, ?_⟩
      rw [hpref j hj2, hjv]
  · exact Or.inr ⟨j, Nat.le_trans h12.1 hj1, hj2, hjv⟩

/-- Prefix preservation helper: `t_new` extends `t_old` only by pushing at the end. -/
def TrailPrefix (t_old t_new : Array Nat) : Prop :=
  t_old.size ≤ t_new.size ∧ ∀ j, j < t_old.size → t_new[j]? = t_old[j]?

theorem trailPrefix_refl (t : Array Nat) : TrailPrefix t t :=
  ⟨Nat.le_refl _, fun _ _ => rfl⟩

theorem trailPrefix_trans {t1 t2 t3 : Array Nat}
    (h12 : TrailPrefix t1 t2) (h23 : TrailPrefix t2 t3) : TrailPrefix t1 t3 :=
  ⟨Nat.le_trans h12.1 h23.1, fun j hj => by
    rw [h23.2 j (Nat.lt_of_lt_of_le hj h12.1), h12.2 j hj]⟩

theorem trailPrefix_push (t : Array Nat) (v : Nat) : TrailPrefix t (t.push v) := by
  refine ⟨by simp, fun j hj => ?_⟩
  rw [Array.getElem?_push]
  have hne : j ≠ t.size := Nat.ne_of_lt hj
  simp [hne]

/-- Clear a single trail slot `k` in `marks`. -/
@[inline] def clearSlot (marks : Array UInt8) (trail : Array Nat) (k : Nat) : Array UInt8 :=
  if hk : k < trail.size then
    let v := trail[k]
    if hv : v < marks.size then marks.set v 0 else marks
  else marks

theorem clearSlot_sub (marks : Array UInt8) (trail : Array Nat) (k v : Nat) :
    getMark (clearSlot marks trail k) v = 0 ∨
    getMark (clearSlot marks trail k) v = getMark marks v := by
  unfold clearSlot
  split
  · rename_i hk
    dsimp only
    split
    · rename_i hv
      by_cases heq : trail[k] = v
      · subst heq
        left
        simp [getMark_eq_of_getElem?, Array.getElem?_set_self hv]
      · right
        simp [getMark_eq_of_getElem?, Array.getElem?_set_ne hv heq]
    · exact Or.inr rfl
  · exact Or.inr rfl

theorem clearSlot_hit (marks : Array UInt8) (trail : Array Nat) (k v : Nat)
    (htk : trail[k]? = some v) :
    getMark (clearSlot marks trail k) v = 0 := by
  unfold clearSlot
  have hk : k < trail.size := Nat.lt_of_not_le (fun hge => by rw [Array.getElem?_eq_none hge] at htk; cases htk)
  simp only [hk, ↓reduceDIte]
  have htv : trail[k] = v := by
    rw [Array.getElem?_eq_getElem hk] at htk
    exact Option.some.inj htk
  rw [htv]
  split
  · rename_i hv
    simp [getMark_eq_of_getElem?, Array.getElem?_set_self hv]
  · rename_i hv
    simp [getMark, hv]

/-- Reset all marks at variables `trail[baseLen .. n-1]` to `0`. -/
def unwindAux (marks : Array UInt8) (trail : Array Nat) (baseLen : Nat) : Nat → Array UInt8
  | 0 => marks
  | k + 1 =>
    if baseLen ≤ k then
      unwindAux (clearSlot marks trail k) trail baseLen k
    else
      marks

/-- Reset all marks pushed onto `trail` at indices `≥ baseLen` back to `0`. -/
@[inline] def unwind (marks : Array UInt8) (trail : Array Nat) (baseLen : Nat) : Array UInt8 :=
  unwindAux marks trail baseLen trail.size

theorem unwindAux_getMark (marks : Array UInt8) (trail : Array Nat) (baseLen k : Nat) (v : Nat) :
    (getMark (unwindAux marks trail baseLen k) v = 0 ∨
     getMark (unwindAux marks trail baseLen k) v = getMark marks v) ∧
    ((∃ j, baseLen ≤ j ∧ j < k ∧ trail[j]? = some v) →
      getMark (unwindAux marks trail baseLen k) v = 0) := by
  induction k generalizing marks with
  | zero =>
    refine ⟨Or.inr rfl, ?_⟩
    rintro ⟨j, _, hj, _⟩
    omega
  | succ k ih =>
    unfold unwindAux
    split
    · rename_i hbk
      have hih := ih (clearSlot marks trail k)
      constructor
      · rcases hih.1 with h0 | heq
        · exact Or.inl h0
        · rw [heq]; exact clearSlot_sub marks trail k v
      · rintro ⟨j, hj1, hj2, hjv⟩
        by_cases hjk : j = k
        · subst hjk
          rcases hih.1 with h0 | heq
          · exact h0
          · rw [heq]; exact clearSlot_hit marks trail j v hjv
        · exact hih.2 ⟨j, hj1, by omega, hjv⟩
    · rename_i hnbk
      refine ⟨Or.inr rfl, ?_⟩
      rintro ⟨j, hj1, hj2, _⟩
      omega

theorem unwind_marksSub {m_old m_new : Array UInt8} {t_old t_new : Array Nat}
    (hext : TrailExtends m_old t_old m_new t_new) :
    MarksSub (unwind m_new t_new t_old.size) m_old := by
  intro v
  unfold unwind
  have hw := unwindAux_getMark m_new t_new t_old.size t_new.size v
  rcases hext.2 v with heq | hex
  · rcases hw.1 with h0 | hkeep
    · exact Or.inl h0
    · rw [hkeep, heq]; exact Or.inr rfl
  · exact Or.inl (hw.2 hex)

theorem clearTrail_all_zero {m_old m_new : Array UInt8} {t_new : Array Nat}
    (h0 : ∀ v, getMark m_old v = 0)
    (hext : TrailExtends m_old #[] m_new t_new) :
    ∀ v, getMark (unwind m_new t_new 0) v = 0 := by
  intro v
  have hsub := unwind_marksSub hext v
  change getMark (unwind m_new t_new 0) v = 0 ∨
         getMark (unwind m_new t_new 0) v = getMark m_old v at hsub
  rcases hsub with h | h
  · exact h
  · rw [h, h0 v]

/-! ## 3. Single-Pass Zero-Allocation Clause Scanner & Unit Propagation -/

/--
Scan `cl` under `marks`, accumulating at most one non-falsified literal `found`:
- `some none` → conflict (every literal in `cl` is falsified),
- `some (some u)` → unit `u` (every literal in `cl` is either falsified or equal to `u`),
- `none` → unresolved (at least two distinct non-falsified literals).
-/
def scanClauseAux (marks : Array UInt8) : Clause → Option Lit → Option (Option Lit)
  | [], found => some found
  | l :: rest, found =>
    if isFalsified marks l then
      scanClauseAux marks rest found
    else
      match found with
      | none => scanClauseAux marks rest (some l)
      | some u =>
        if l == u then scanClauseAux marks rest (some u)
        else none

theorem scanClauseAux_some_ne_some_none (marks : Array UInt8) (cl : Clause) (w : Lit) :
    scanClauseAux marks cl (some w) ≠ some none := by
  induction cl with
  | nil => simp [scanClauseAux]
  | cons x xs ih =>
    unfold scanClauseAux
    split
    · exact ih
    · dsimp only
      split
      · exact ih
      · simp

theorem scanClauseAux_sound {a : Assign} {marks : Array UInt8}
    (hs : MarksSound a marks) (cl : Clause) (found : Option Lit) :
    (scanClauseAux marks cl found = some none → Clause.eval a cl = false) ∧
    (∀ u, scanClauseAux marks cl found = some (some u) →
      (∀ l ∈ cl, l.eval a = true → l = u) ∧
      (∀ w, found = some w → w = u)) := by
  induction cl generalizing found with
  | nil =>
    refine ⟨fun _ => rfl, fun u hu => ?_⟩
    simp only [scanClauseAux] at hu
    have hfu : found = some u := Option.some.inj hu
    refine ⟨(fun _ hm => nomatch hm), (fun w hw => ?_)⟩
    rw [hw] at hfu
    exact Option.some.inj hfu
  | cons l rest ih =>
    unfold scanClauseAux
    split
    · rename_i hf
      have hlf : l.eval a = false := marksSound_isFalsified hs hf
      have hih := ih found
      refine ⟨fun h => ?_, fun u hu => ?_⟩
      · simp only [Clause.eval, List.any_cons, hlf, Bool.false_or]
        exact hih.1 h
      · refine ⟨fun x hx hxt => ?_, (hih.2 u hu).2⟩
        cases hx with
        | head => rw [hlf] at hxt; cases hxt
        | tail _ hxm => exact (hih.2 u hu).1 x hxm hxt
    · rename_i hnf
      cases found with
      | none =>
        dsimp only
        have hih := ih (some l)
        refine ⟨fun h => absurd h (scanClauseAux_some_ne_some_none marks rest l), fun u hu => ?_⟩
        have hlu : l = u := (hih.2 u hu).2 l rfl
        refine ⟨fun x hx hxt => ?_, fun _ hw => nomatch hw⟩
        cases hx with
        | head => exact hlu
        | tail _ hxm => exact (hih.2 u hu).1 x hxm hxt
      | some w =>
        dsimp only
        split
        · rename_i hlw
          have hlw' : l = w := eq_of_beq hlw
          have hih := ih (some w)
          refine ⟨fun h => absurd h (scanClauseAux_some_ne_some_none marks rest w), fun u hu => ?_⟩
          have hwu : w = u := (hih.2 u hu).2 w rfl
          refine ⟨fun x hx hxt => ?_, fun w' hw' => ?_⟩
          · cases hx with
            | head => exact hlw'.trans hwu
            | tail _ hxm => exact (hih.2 u hu).1 x hxm hxt
          · exact (Option.some.inj hw').symm.trans hwu
        · refine ⟨(fun h => nomatch h), (fun _ h => nomatch h)⟩

/-- Assign literal `l` as true in `(marks, trail)`, returning `none` on contradiction. -/
@[inline] def assignLit (marks : Array UInt8) (trail : Array Nat) (l : Lit) :
    Option (Array UInt8 × Array Nat) :=
  if getMark marks l.var == litTrueMark l then
    some (marks, trail)
  else if getMark marks l.var == litFalseMark l then
    none
  else
    some (setMark marks l.var (litTrueMark l), trail.push l.var)

theorem assignLit_trail (marks : Array UInt8) (trail : Array Nat) (l : Lit)
    {m' : Array UInt8} {t' : Array Nat}
    (h : assignLit marks trail l = some (m', t')) :
    TrailExtends marks trail m' t' ∧ TrailPrefix trail t' := by
  unfold assignLit at h
  split at h
  · injection h with hpair
    cases hpair
    exact ⟨trailExtends_refl _ _, trailPrefix_refl _⟩
  · split at h
    · cases h
    · injection h with hpair
      cases hpair
      refine ⟨⟨by simp, fun v => ?_⟩, trailPrefix_push trail l.var⟩
      by_cases hv : l.var = v
      · subst hv
        refine Or.inr ⟨trail.size, Nat.le_refl _, by simp, ?_⟩
        simp
      · exact Or.inl (getMark_setMark_ne marks l.var v (litTrueMark l) hv)

theorem assignLit_sound {a : Assign} {marks : Array UInt8} {trail : Array Nat} {l : Lit}
    (hs : MarksSound a marks) (hl : l.eval a = true) :
    (assignLit marks trail l ≠ none) ∧
    (∀ m' t', assignLit marks trail l = some (m', t') → MarksSound a m') := by
  unfold assignLit
  split
  · refine ⟨by simp, fun m' t' h => ?_⟩
    injection h with hpair; cases hpair; exact hs
  · split
    · rename_i hfalse
      exfalso
      have hf : l.eval a = false := marksSound_isFalsified hs hfalse
      rw [hf] at hl; cases hl
    · refine ⟨by simp, fun m' t' h => ?_⟩
      injection h with hpair; cases hpair
      exact marksSound_setMark_litTrue hs hl

/-- Result of linear-threaded unit propagation, always returning `(marks, trail)` for RC=1 reuse. -/
inductive HintResult where
  | failed (marks : Array UInt8) (trail : Array Nat)
  | conflict (marks : Array UInt8) (trail : Array Nat)
  | propagated (marks : Array UInt8) (trail : Array Nat)

/-- Extract `(marks, trail)` from a `HintResult`. -/
def HintResult.state : HintResult → Array UInt8 × Array Nat
  | .failed m t => (m, t)
  | .conflict m t => (m, t)
  | .propagated m t => (m, t)

/-- Assume the negation of every literal in `c`. Returns `.conflict` if `c` is a tautology. -/
def assumeNegClause (marks : Array UInt8) (trail : Array Nat) : Clause → HintResult
  | [] => .propagated marks trail
  | l :: rest =>
    match assignLit marks trail l.neg with
    | none => .conflict marks trail
    | some (m', t') => assumeNegClause m' t' rest

theorem assumeNegClause_trail (marks : Array UInt8) (trail : Array Nat) (c : Clause) :
    let res := assumeNegClause marks trail c
    TrailExtends marks trail res.state.1 res.state.2 ∧ TrailPrefix trail res.state.2 := by
  induction c generalizing marks trail with
  | nil => exact ⟨trailExtends_refl _ _, trailPrefix_refl _⟩
  | cons l rest ih =>
    unfold assumeNegClause
    cases ha : assignLit marks trail l.neg with
    | none => exact ⟨trailExtends_refl _ _, trailPrefix_refl _⟩
    | some p =>
      rcases p with ⟨m', t'⟩
      have ⟨he1, hp1⟩ := assignLit_trail marks trail l.neg ha
      have ⟨he2, hp2⟩ := ih m' t'
      exact ⟨trailExtends_trans he1 he2 hp2.2, trailPrefix_trans hp1 hp2⟩

theorem assumeNegClause_sound {a : Assign} {marks : Array UInt8} {trail : Array Nat} {c : Clause}
    (hs : MarksSound a marks) (hc : Clause.eval a c = false) :
    (∀ m' t', assumeNegClause marks trail c ≠ .conflict m' t') ∧
    (∀ m' t', assumeNegClause marks trail c = .propagated m' t' → MarksSound a m') := by
  induction c generalizing marks trail with
  | nil =>
    refine ⟨(fun _ _ h => nomatch h), (fun m' t' h => ?_)⟩
    simp only [assumeNegClause] at h
    injection h with hm _; subst hm; exact hs
  | cons l rest ih =>
    simp only [Clause.eval, List.any_cons, Bool.or_eq_false_iff] at hc
    have hlneg : l.neg.eval a = true := by rw [lit_eval_neg, hc.1]; rfl
    have ⟨hne, hms⟩ := assignLit_sound (trail := trail) hs hlneg
    unfold assumeNegClause
    cases ha : assignLit marks trail l.neg with
    | none => exact absurd ha hne
    | some p =>
      rcases p with ⟨m', t'⟩
      exact ih (hms m' t' ha) hc.2

/-- Run $O(1)$-per-literal hinted unit propagation over `db`. -/
def runLratHintsFast (db : FastClauseDB) (marks : Array UInt8) (trail : Array Nat) :
    List Nat → HintResult
  | [] => .propagated marks trail
  | id :: rest =>
    match fastDbLookup db id with
    | none => .failed marks trail
    | some cl =>
      match scanClauseAux marks cl none with
      | none => .failed marks trail
      | some none => .conflict marks trail
      | some (some u) =>
        match assignLit marks trail u with
        | none => .conflict marks trail
        | some (m', t') => runLratHintsFast db m' t' rest

theorem runLratHintsFast_trail (db : FastClauseDB) (marks : Array UInt8) (trail : Array Nat)
    (hints : List Nat) :
    let res := runLratHintsFast db marks trail hints
    TrailExtends marks trail res.state.1 res.state.2 ∧ TrailPrefix trail res.state.2 := by
  induction hints generalizing marks trail with
  | nil => exact ⟨trailExtends_refl _ _, trailPrefix_refl _⟩
  | cons id rest ih =>
    unfold runLratHintsFast
    cases fastDbLookup db id with
    | none => exact ⟨trailExtends_refl _ _, trailPrefix_refl _⟩
    | some cl =>
      dsimp only
      cases scanClauseAux marks cl none with
      | none => exact ⟨trailExtends_refl _ _, trailPrefix_refl _⟩
      | some o =>
        cases o with
        | none => exact ⟨trailExtends_refl _ _, trailPrefix_refl _⟩
        | some u =>
          dsimp only
          cases ha : assignLit marks trail u with
          | none => exact ⟨trailExtends_refl _ _, trailPrefix_refl _⟩
          | some p =>
            rcases p with ⟨m', t'⟩
            dsimp only
            have ⟨he1, hp1⟩ := assignLit_trail marks trail u ha
            have ⟨he2, hp2⟩ := ih m' t'
            exact ⟨trailExtends_trans he1 he2 hp2.2, trailPrefix_trans hp1 hp2⟩

theorem runLratHintsFast_sound {a : Assign} {db : FastClauseDB} {marks : Array UInt8}
    {trail : Array Nat} (hints : List Nat)
    (hdb : fastDbEval a db) (hs : MarksSound a marks) :
    (∀ m' t', runLratHintsFast db marks trail hints ≠ .conflict m' t') ∧
    (∀ m' t', runLratHintsFast db marks trail hints = .propagated m' t' → MarksSound a m') := by
  induction hints generalizing marks trail with
  | nil =>
    refine ⟨(fun _ _ h => nomatch h), (fun m' t' h => ?_)⟩
    simp only [runLratHintsFast] at h
    injection h with hm _; subst hm; exact hs
  | cons id rest ih =>
    unfold runLratHintsFast
    cases hl : fastDbLookup db id with
    | none =>
      dsimp only
      exact ⟨(fun _ _ h => nomatch h), (fun _ _ h => nomatch h)⟩
    | some cl =>
      dsimp only
      have hcl : Clause.eval a cl = true := fastDbEval_of_lookup hdb hl
      have hscan := scanClauseAux_sound hs cl none
      cases hsc : scanClauseAux marks cl none with
      | none =>
        dsimp only
        exact ⟨(fun _ _ h => nomatch h), (fun _ _ h => nomatch h)⟩
      | some o =>
        cases o with
        | none =>
          exfalso
          have hcf := hscan.1 hsc
          rw [hcf] at hcl; cases hcl
        | some u =>
          dsimp only
          have hu : u.eval a = true := by
            simp only [Clause.eval, List.any_eq_true] at hcl
            obtain ⟨l, hlm, hlt⟩ := hcl
            have hlu := (hscan.2 u hsc).1 l hlm hlt
            rw [← hlu]; exact hlt
          have ⟨hne, hms⟩ := assignLit_sound (trail := trail) hs hu
          cases ha : assignLit marks trail u with
          | none => exact absurd ha hne
          | some p =>
            rcases p with ⟨m', t'⟩
            dsimp only
            exact ih (hms m' t' ha)

/-! ## 4. Verified $O(1)$ RUP & RAT Step Checkers -/

/-- Check a RUP addition step on `db`, always cleaning and returning `marks` for reuse. -/
def checkLratRupFast (db : FastClauseDB) (marks : Array UInt8) (c : Clause) (hints : List Nat) :
    Bool × Array UInt8 :=
  match assumeNegClause marks #[] c with
  | .conflict m t => (true, unwind m t 0)
  | .failed m t => (false, unwind m t 0)
  | .propagated m t =>
    match runLratHintsFast db m t hints with
    | .conflict m' t' => (true, unwind m' t' 0)
    | .propagated m' t' => (false, unwind m' t' 0)
    | .failed m' t' => (false, unwind m' t' 0)

theorem checkLratRupFast_clean (db : FastClauseDB) (marks : Array UInt8)
    (c : Clause) (hints : List Nat)
    (h0 : ∀ v, getMark marks v = 0) :
    ∀ v, getMark (checkLratRupFast db marks c hints).2 v = 0 := by
  unfold checkLratRupFast
  have ha := assumeNegClause_trail marks #[] c
  cases h1 : assumeNegClause marks #[] c with
  | conflict m t =>
    rw [h1] at ha
    exact clearTrail_all_zero h0 ha.1
  | failed m t =>
    rw [h1] at ha
    exact clearTrail_all_zero h0 ha.1
  | propagated m t =>
    rw [h1] at ha
    dsimp only
    have hr := runLratHintsFast_trail db m t hints
    cases h2 : runLratHintsFast db m t hints with
    | conflict m' t' =>
      rw [h2] at hr
      exact clearTrail_all_zero h0 (trailExtends_trans ha.1 hr.1 hr.2.2)
    | propagated m' t' =>
      rw [h2] at hr
      exact clearTrail_all_zero h0 (trailExtends_trans ha.1 hr.1 hr.2.2)
    | failed m' t' =>
      rw [h2] at hr
      exact clearTrail_all_zero h0 (trailExtends_trans ha.1 hr.1 hr.2.2)

theorem checkLratRupFast_sound (db : FastClauseDB) (marks : Array UInt8)
    (c : Clause) (hints : List Nat)
    (h0 : ∀ v, getMark marks v = 0)
    (hok : (checkLratRupFast db marks c hints).1 = true) :
    ∀ a : Assign, fastDbEval a db → Clause.eval a c = true := by
  intro a hdb
  cases hc : Clause.eval a c with
  | true => rfl
  | false =>
    exfalso
    have hs0 := marksSound_of_all_zero a marks h0
    have ha := assumeNegClause_sound (trail := #[]) hs0 hc
    unfold checkLratRupFast at hok
    cases h1 : assumeNegClause marks #[] c with
    | conflict m t => exact ha.1 m t h1
    | failed m t => rw [h1] at hok; cases hok
    | propagated m t =>
      rw [h1] at hok
      dsimp only at hok
      have hs1 := ha.2 m t h1
      have hr := runLratHintsFast_sound (trail := t) hints hdb hs1
      cases h2 : runLratHintsFast db m t hints with
      | conflict m' t' => exact hr.1 m' t' h2
      | propagated m' t' => rw [h2] at hok; cases hok
      | failed m' t' => rw [h2] at hok; cases hok

/-- Check a single RAT resolvent clause `cl` (at `cid`) with hints `uhints` on top of `(m, t)`.
    Always unwinds any added marks back to `t.size` so `m` is restored for subsequent clauses. -/
def checkOneRatClause (db : FastClauseDB) (m : Array UInt8) (t : Array Nat)
    (pivot : Lit) (cl : Clause) (uhints : List Nat) : Bool × Array UInt8 :=
  let extra : Clause := cl.filter (fun l => l != pivot.neg)
  match assumeNegClause m t extra with
  | .conflict m1 t1 => (true, unwind m1 t1 t.size)
  | .failed m1 t1 => (false, unwind m1 t1 t.size)
  | .propagated m1 t1 =>
    match runLratHintsFast db m1 t1 uhints with
    | .conflict m2 t2 => (true, unwind m2 t2 t.size)
    | .propagated m2 t2 => (false, unwind m2 t2 t.size)
    | .failed m2 t2 => (false, unwind m2 t2 t.size)

theorem checkOneRatClause_marksSub (db : FastClauseDB) (m : Array UInt8) (t : Array Nat)
    (pivot : Lit) (cl : Clause) (uhints : List Nat) :
    MarksSub (checkOneRatClause db m t pivot cl uhints).2 m := by
  unfold checkOneRatClause
  dsimp only
  have ha := assumeNegClause_trail m t (cl.filter (fun l => l != pivot.neg))
  cases h1 : assumeNegClause m t (cl.filter (fun l => l != pivot.neg)) with
  | conflict m1 t1 =>
    rw [h1] at ha
    exact unwind_marksSub ha.1
  | failed m1 t1 =>
    rw [h1] at ha
    exact unwind_marksSub ha.1
  | propagated m1 t1 =>
    rw [h1] at ha
    dsimp only
    have hr := runLratHintsFast_trail db m1 t1 uhints
    cases h2 : runLratHintsFast db m1 t1 uhints with
    | conflict m2 t2 =>
      rw [h2] at hr
      exact unwind_marksSub (trailExtends_trans ha.1 hr.1 hr.2.2)
    | propagated m2 t2 =>
      rw [h2] at hr
      exact unwind_marksSub (trailExtends_trans ha.1 hr.1 hr.2.2)
    | failed m2 t2 =>
      rw [h2] at hr
      exact unwind_marksSub (trailExtends_trans ha.1 hr.1 hr.2.2)

theorem checkOneRatClause_sound {a : Assign} {db : FastClauseDB} {m : Array UInt8}
    {t : Array Nat} {pivot : Lit} {cl : Clause} {uhints : List Nat}
    (hdb : fastDbEval a db) (hs : MarksSound a m)
    (hok : (checkOneRatClause db m t pivot cl uhints).1 = true) :
    Clause.eval a (cl.filter (fun l => l != pivot.neg)) = true := by
  cases hex : Clause.eval a (cl.filter (fun l => l != pivot.neg)) with
  | true => rfl
  | false =>
    exfalso
    have ha := assumeNegClause_sound (trail := t) hs hex
    unfold checkOneRatClause at hok
    dsimp only at hok
    cases h1 : assumeNegClause m t (cl.filter (fun l => l != pivot.neg)) with
    | conflict m1 t1 => exact ha.1 m1 t1 h1
    | failed m1 t1 => rw [h1] at hok; cases hok
    | propagated m1 t1 =>
      rw [h1] at hok
      dsimp only at hok
      have hs1 := ha.2 m1 t1 h1
      have hr := runLratHintsFast_sound (trail := t1) uhints hdb hs1
      cases h2 : runLratHintsFast db m1 t1 uhints with
      | conflict m2 t2 => exact hr.1 m2 t2 h2
      | propagated m2 t2 => rw [h2] at hok; cases hok
      | failed m2 t2 => rw [h2] at hok; cases hok

/-- Check all active clauses in `db[0 .. k-1]` containing `pivot.neg` for RAT soundness. -/
def checkAllRatClauses (db : FastClauseDB) (m : Array UInt8) (t : Array Nat)
    (pivot : Lit) (ratHints : List (Nat × List Nat)) : Nat → Bool × Array UInt8
  | 0 => (true, m)
  | k + 1 =>
    match fastDbLookup db k with
    | none => checkAllRatClauses db m t pivot ratHints k
    | some cl =>
      if !cl.contains pivot.neg then
        checkAllRatClauses db m t pivot ratHints k
      else
        match ratHints.find? (fun p => p.1 == k) with
        | none => (false, m)
        | some (_, uhints) =>
          let (ok, m') := checkOneRatClause db m t pivot cl uhints
          if ok then checkAllRatClauses db m' t pivot ratHints k
          else (false, m')

theorem checkAllRatClauses_sound (db : FastClauseDB) (m : Array UInt8) (t : Array Nat)
    (pivot : Lit) (ratHints : List (Nat × List Nat)) (k : Nat) :
    MarksSub (checkAllRatClauses db m t pivot ratHints k).2 m ∧
    (∀ a : Assign, fastDbEval a db → MarksSound a m →
      (checkAllRatClauses db m t pivot ratHints k).1 = true →
      ∀ cid cl, cid < k → db[cid]? = some (some cl) → cl.contains pivot.neg = true →
        Clause.eval a (cl.filter (fun l => l != pivot.neg)) = true) := by
  induction k generalizing m with
  | zero =>
    exact ⟨marksSub_refl m, fun _ _ _ _ cid _ hlt => nomatch Nat.not_lt_zero cid hlt⟩
  | succ k ih =>
    unfold checkAllRatClauses
    cases hlk : fastDbLookup db k with
    | none =>
      dsimp only
      have ⟨hsub, hrec⟩ := ih m
      refine ⟨hsub, fun a hdb hs hok cid cl hlt hget hcont => ?_⟩
      by_cases hck : cid = k
      · subst hck
        have hnone : db[cid]? ≠ some (some cl) := by
          intro hsome
          have := (fastDbLookup_eq_some_iff db cid cl).mpr hsome
          rw [hlk] at this; cases this
        exact absurd hget hnone
      · exact hrec a hdb hs hok cid cl (by omega) hget hcont
    | some cl0 =>
      dsimp only
      cases hcont0 : cl0.contains pivot.neg with
      | false =>
        simp only [Bool.not_false, ↓reduceIte]
        have ⟨hsub, hrec⟩ := ih m
        refine ⟨hsub, fun a hdb hs hok cid cl hlt hget hcont => ?_⟩
        by_cases hck : cid = k
        · subst hck
          have hcl0 : cl0 = cl := by
            have := (fastDbLookup_eq_some_iff db cid cl).mpr hget
            rw [hlk] at this; exact Option.some.inj this
          subst hcl0
          rw [hcont0] at hcont; cases hcont
        · exact hrec a hdb hs hok cid cl (by omega) hget hcont
      | true =>
        simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        cases hfind : ratHints.find? (fun p => p.1 == k) with
        | none =>
          dsimp only
          exact ⟨marksSub_refl m, fun _ _ _ hok => by cases hok⟩
        | some pair =>
          rcases pair with ⟨_, uhints⟩
          dsimp only
          have hsub1 := checkOneRatClause_marksSub db m t pivot cl0 uhints
          cases hchk : checkOneRatClause db m t pivot cl0 uhints with
          | mk ok m' =>
            rw [hchk] at hsub1
            dsimp only at hsub1 ⊢
            cases ok with
            | false =>
              simp only [Bool.false_eq_true, ↓reduceIte]
              exact ⟨hsub1, fun _ _ _ hok => by cases hok⟩
            | true =>
              simp only [↓reduceIte]
              have ⟨hsub2, hrec⟩ := ih m'
              refine ⟨marksSub_trans hsub2 hsub1, fun a hdb hs hok cid cl hlt hget hcont => ?_⟩
              have hs' := marksSound_of_marksSub hsub1 hs
              by_cases hck : cid = k
              · subst hck
                have hcl0 : cl0 = cl := by
                  have := (fastDbLookup_eq_some_iff db cid cl).mpr hget
                  rw [hlk] at this; exact Option.some.inj this
                subst hcl0
                have hok1 : (checkOneRatClause db m t pivot cl0 uhints).1 = true := by
                  rw [hchk]
                exact checkOneRatClause_sound hdb hs hok1
              · exact hrec a hdb hs' hok cid cl (by omega) hget hcont

/-- Check a RAT addition step `(pivot, c)` on `db`, always cleaning and returning `marks`. -/
def checkLratRatFast (db : FastClauseDB) (marks : Array UInt8) (pivot : Lit) (c : Clause)
    (rupHints : List Nat) (ratHints : List (Nat × List Nat)) : Bool × Array UInt8 :=
  if !c.contains pivot then
    (false, marks)
  else
    match assumeNegClause marks #[] c with
    | .conflict m t => (true, unwind m t 0)
    | .failed m t => (false, unwind m t 0)
    | .propagated m t =>
      match runLratHintsFast db m t rupHints with
      | .conflict m' t' => (true, unwind m' t' 0)
      | .failed m' t' => (false, unwind m' t' 0)
      | .propagated m' t' =>
        let (ok, m'') := checkAllRatClauses db m' t' pivot ratHints db.size
        (ok, unwind m'' t' 0)

theorem checkLratRatFast_clean (db : FastClauseDB) (marks : Array UInt8)
    (pivot : Lit) (c : Clause) (rupHints : List Nat) (ratHints : List (Nat × List Nat))
    (h0 : ∀ v, getMark marks v = 0) :
    ∀ v, getMark (checkLratRatFast db marks pivot c rupHints ratHints).2 v = 0 := by
  unfold checkLratRatFast
  split
  · exact h0
  · have ha := assumeNegClause_trail marks #[] c
    cases h1 : assumeNegClause marks #[] c with
    | conflict m t =>
      rw [h1] at ha
      exact clearTrail_all_zero h0 ha.1
    | failed m t =>
      rw [h1] at ha
      exact clearTrail_all_zero h0 ha.1
    | propagated m t =>
      rw [h1] at ha
      dsimp only
      have hr := runLratHintsFast_trail db m t rupHints
      cases h2 : runLratHintsFast db m t rupHints with
      | conflict m' t' =>
        rw [h2] at hr
        exact clearTrail_all_zero h0 (trailExtends_trans ha.1 hr.1 hr.2.2)
      | failed m' t' =>
        rw [h2] at hr
        exact clearTrail_all_zero h0 (trailExtends_trans ha.1 hr.1 hr.2.2)
      | propagated m' t' =>
        rw [h2] at hr
        dsimp only
        have hext : TrailExtends marks #[] m' t' := trailExtends_trans ha.1 hr.1 hr.2.2
        have hall := (checkAllRatClauses_sound db m' t' pivot ratHints db.size).1
        cases h3 : checkAllRatClauses db m' t' pivot ratHints db.size with
        | mk ok m'' =>
          rw [h3] at hall
          dsimp only at hall ⊢
          intro v
          have hext'' : TrailExtends marks #[] m'' t' := by
            refine ⟨hext.1, fun w => ?_⟩
            rcases hall w with hw0 | hweq
            · exact Or.inl (hw0.trans (h0 w).symm)
            · rw [hweq]; exact hext.2 w
          exact clearTrail_all_zero h0 hext'' v

theorem checkLratRatFast_equisat (db : FastClauseDB) (marks : Array UInt8)
    (id : Nat) (pivot : Lit) (c : Clause)
    (rupHints : List Nat) (ratHints : List (Nat × List Nat))
    (h0 : ∀ v, getMark marks v = 0)
    (hok : (checkLratRatFast db marks pivot c rupHints ratHints).1 = true) :
    (∃ a : Assign, fastDbEval a db) → (∃ a' : Assign, fastDbEval a' (fastDbSet db id c)) := by
  rintro ⟨a, hdb⟩
  cases hc : Clause.eval a c with
  | true => exact ⟨a, fastDbEval_set hdb hc⟩
  | false =>
    unfold checkLratRatFast at hok
    cases hpiv : c.contains pivot with
    | false =>
      rw [hpiv] at hok
      simp only [Bool.not_false, ↓reduceIte] at hok
      cases hok
    | true =>
      rw [hpiv] at hok
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hok
      have hpiv_mem : pivot ∈ c := List.contains_iff_mem.mp hpiv
      have hs0 := marksSound_of_all_zero a marks h0
      have ha := assumeNegClause_sound (trail := #[]) hs0 hc
      cases h1 : assumeNegClause marks #[] c with
      | conflict m t => exact absurd h1 (ha.1 m t)
      | failed m t => rw [h1] at hok; cases hok
      | propagated m t =>
        rw [h1] at hok
        dsimp only at hok
        have hs1 := ha.2 m t h1
        have hr := runLratHintsFast_sound (trail := t) rupHints hdb hs1
        cases h2 : runLratHintsFast db m t rupHints with
        | conflict m' t' => exact absurd h2 (hr.1 m' t')
        | failed m' t' => rw [h2] at hok; cases hok
        | propagated m' t' =>
          rw [h2] at hok
          dsimp only at hok
          have hs2 := hr.2 m' t' h2
          have hall := (checkAllRatClauses_sound db m' t' pivot ratHints db.size).2
          have hok_all : (checkAllRatClauses db m' t' pivot ratHints db.size).1 = true := by
            cases h3 : checkAllRatClauses db m' t' pivot ratHints db.size with
            | mk ok m'' =>
              rw [h3] at hok; exact hok
          have hrat := hall a hdb hs2 hok_all
          -- Flip `pivot.var` to `pivot.pol`
          let a' := flipAssign a pivot.var pivot.pol
          have hpiv_false : pivot.eval a = false := by
            cases hp : pivot.eval a with
            | false => rfl
            | true =>
              have hct : Clause.eval a c = true := by
                simp only [Clause.eval, List.any_eq_true]
                exact ⟨pivot, hpiv_mem, hp⟩
              rw [hct] at hc; cases hc
          have hc_a' : Clause.eval a' c = true := by
            simp only [Clause.eval, List.any_eq_true]
            exact ⟨pivot, hpiv_mem, eval_flip_same a pivot⟩
          refine ⟨a', fastDbEval_set ?_ hc_a'⟩
          intro cid cl hget
          have hlt : cid < db.size := Nat.lt_of_not_le (fun hge => by rw [Array.getElem?_eq_none hge] at hget; cases hget)
          cases hcn : cl.contains pivot.neg with
          | false =>
            have hcl_a : Clause.eval a cl = true := hdb cid cl hget
            simp only [Clause.eval, List.any_eq_true] at hcl_a ⊢
            obtain ⟨l, hl_mem, hl_true⟩ := hcl_a
            refine ⟨l, hl_mem, ?_⟩
            by_cases hvar : l.var = pivot.var
            · have hpol : l.pol = !pivot.pol := by
                cases lp : l.pol <;> cases pp : pivot.pol
                · have : l = pivot := by cases l; cases pivot; simp_all
                  subst this; rw [hl_true] at hpiv_false; cases hpiv_false
                · rfl
                · rfl
                · have : l = pivot := by cases l; cases pivot; simp_all
                  subst this; rw [hl_true] at hpiv_false; cases hpiv_false
              have hl_eq_neg : l = pivot.neg := by cases l; cases pivot; simp_all [Lit.neg]
              subst hl_eq_neg
              have hmem_c : cl.contains pivot.neg = true := List.contains_iff_mem.mpr hl_mem
              rw [hmem_c] at hcn; cases hcn
            · rw [eval_flip_other a pivot.var pivot.pol l hvar]
              exact hl_true
          | true =>
            have hfilt := hrat cid cl hlt hget hcn
            simp only [Clause.eval, List.any_eq_true] at hfilt ⊢
            obtain ⟨l, hl_fmem, hl_true⟩ := hfilt
            have ⟨hl_mem, hl_ne_b⟩ := List.mem_filter.mp hl_fmem
            have hl_ne : l ≠ pivot.neg := by
              intro heq; subst heq; simp at hl_ne_b
            refine ⟨l, hl_mem, ?_⟩
            by_cases hvar : l.var = pivot.var
            · cases lp : l.pol <;> cases pp : pivot.pol
              · have : l = pivot := by cases l; cases pivot; simp_all
                subst this; rw [hl_true] at hpiv_false; cases hpiv_false
              · have : l = pivot.neg := by cases l; cases pivot; simp_all [Lit.neg]
                exact absurd this hl_ne
              · have : l = pivot.neg := by cases l; cases pivot; simp_all [Lit.neg]
                exact absurd this hl_ne
              · have : l = pivot := by cases l; cases pivot; simp_all
                subst this; rw [hl_true] at hpiv_false; cases hpiv_false
            · rw [eval_flip_other a pivot.var pivot.pol l hvar]
              exact hl_true

/-! ## 5. Streaming Pure `FastState` Transition Machine & Full Soundness -/

/-- Pure streaming checker state with linearly threaded `db` and `marks`. -/
structure FastState where
  db    : FastClauseDB
  marks : Array UInt8
  unsat : Bool

/-- Cleanliness invariant: all marks are `0` between steps. -/
def FastState.Clean (st : FastState) : Prop :=
  ∀ v, getMark st.marks v = 0

/-- Initialize a clean `FastState` for `db` with pre-allocated `marks` of size `numVars + 1`. -/
def initFastState (db : FastClauseDB) (numVars : Nat) : FastState :=
  { db := db, marks := Array.replicate (numVars + 1) 0, unsat := false }

theorem initFastState_clean (db : FastClauseDB) (numVars : Nat) :
    (initFastState db numVars).Clean := by
  intro v
  unfold initFastState getMark
  by_cases h : v < (Array.replicate (numVars + 1) (0 : UInt8)).size
  · simp
  · simp

/-- Pure single-step LRAT transition function (used directly by the streaming CLI). -/
def stepFast (st : FastState) (step : LratStep) : Option FastState :=
  if st.unsat then
    some st
  else
    match step with
    | .delete ids =>
      some { st with db := fastDbDelete st.db ids }
    | .addRup id c hints =>
      let (ok, marks') := checkLratRupFast st.db st.marks c hints
      if ok then
        some { db := fastDbSet st.db id c, marks := marks', unsat := c.isEmpty }
      else
        none
    | .addRat id piv c rh rath =>
      let (ok, marks') := checkLratRatFast st.db st.marks piv c rh rath
      if ok then
        some { db := fastDbSet st.db id c, marks := marks', unsat := c.isEmpty }
      else
        none

/--
**Theorem 1 (Single-Step Soundness & Cleanliness of `stepFast`):**
Every accepted step preserves `FastState.Clean` and equisatisfiability: if `st` was not yet
`unsat` and `st.db` was satisfiable, then `st'` is still not `unsat` and `st'.db` is satisfiable.
-/
theorem stepFast_sound (st st' : FastState) (step : LratStep)
    (hclean : st.Clean)
    (hstep : stepFast st step = some st') :
    st'.Clean ∧
    ((st.unsat = false ∧ (∃ a : Assign, fastDbEval a st.db)) →
     (st'.unsat = false ∧ (∃ a' : Assign, fastDbEval a' st'.db))) := by
  unfold stepFast at hstep
  split at hstep
  · rename_i hunsat
    injection hstep with hst; subst hst
    refine ⟨hclean, ?_⟩
    rintro ⟨hf, _⟩
    rw [hunsat] at hf; cases hf
  · rename_i hnotunsat
    cases step with
    | delete ids =>
      dsimp only at hstep
      injection hstep with hst; subst hst
      refine ⟨hclean, ?_⟩
      rintro ⟨hf, a, hdb⟩
      exact ⟨hf, a, fastDbEval_delete hdb⟩
    | addRup id c hints =>
      dsimp only at hstep
      have hcl := checkLratRupFast_clean st.db st.marks c hints hclean
      cases hchk : checkLratRupFast st.db st.marks c hints with
      | mk ok marks' =>
        rw [hchk] at hstep hcl
        dsimp only at hstep hcl
        cases ok with
        | false => cases hstep
        | true =>
          simp only [↓reduceIte] at hstep
          injection hstep with hst; subst hst
          refine ⟨hcl, ?_⟩
          rintro ⟨_, a, hdb⟩
          have hok : (checkLratRupFast st.db st.marks c hints).1 = true := by rw [hchk]
          have hc : Clause.eval a c = true :=
            checkLratRupFast_sound st.db st.marks c hints hclean hok a hdb
          have hne : c.isEmpty = false := by
            cases c with
            | nil => cases hc
            | cons _ _ => rfl
          exact ⟨hne, a, fastDbEval_set hdb hc⟩
    | addRat id piv c rh rath =>
      dsimp only at hstep
      have hcl := checkLratRatFast_clean st.db st.marks piv c rh rath hclean
      cases hchk : checkLratRatFast st.db st.marks piv c rh rath with
      | mk ok marks' =>
        rw [hchk] at hstep hcl
        dsimp only at hstep hcl
        cases ok with
        | false => cases hstep
        | true =>
          simp only [↓reduceIte] at hstep
          injection hstep with hst; subst hst
          refine ⟨hcl, ?_⟩
          rintro ⟨_, a, hdb⟩
          have hok : (checkLratRatFast st.db st.marks piv c rh rath).1 = true := by rw [hchk]
          obtain ⟨a', ha'⟩ :=
            checkLratRatFast_equisat st.db st.marks id piv c rh rath hclean hok ⟨a, hdb⟩
          have hne : c.isEmpty = false := by
            cases c with
            | nil =>
              have hnil := ha' id [] (fastDbSet_getElem?_self st.db id [])
              cases hnil
            | cons _ _ => rfl
          exact ⟨hne, a', ha'⟩

/-- Run a sequence of LRAT steps from `st`. -/
def runLratFast (st : FastState) : List LratStep → Option FastState
  | [] => some st
  | step :: rest =>
    match stepFast st step with
    | none => none
    | some st' => runLratFast st' rest

theorem runLratFast_sound (st st' : FastState) (steps : List LratStep)
    (hclean : st.Clean)
    (hrun : runLratFast st steps = some st') :
    st'.Clean ∧
    ((st.unsat = false ∧ (∃ a : Assign, fastDbEval a st.db)) →
     (st'.unsat = false ∧ (∃ a' : Assign, fastDbEval a' st'.db))) := by
  induction steps generalizing st with
  | nil =>
    simp only [runLratFast] at hrun
    injection hrun with hst; subst hst
    exact ⟨hclean, id⟩
  | cons step rest ih =>
    simp only [runLratFast] at hrun
    cases hs : stepFast st step with
    | none => rw [hs] at hrun; cases hrun
    | some st1 =>
      rw [hs] at hrun
      dsimp only at hrun
      have ⟨hcl1, hsat1⟩ := stepFast_sound st st1 step hclean hs
      have ⟨hcl2, hsat2⟩ := ih st1 hcl1 hrun
      exact ⟨hcl2, fun h => hsat2 (hsat1 h)⟩

/-- Check a full LRAT proof on a `FastClauseDB`. -/
def checkLratFast (db : FastClauseDB) (numVars : Nat) (steps : List LratStep) : Bool :=
  match runLratFast (initFastState db numVars) steps with
  | some st' => st'.unsat
  | none => false

/--
**Theorem 2 (Full Refutation Soundness of `checkLratFast`):**
If `checkLratFast db numVars steps = true`, then `db` is mathematically unsatisfiable
(`∀ a : Assign, ¬ fastDbEval a db`).
-/
theorem checkLratFast_sound (db : FastClauseDB) (numVars : Nat) (steps : List LratStep)
    (h : checkLratFast db numVars steps = true) :
    ∀ a : Assign, ¬ fastDbEval a db := by
  intro a hdb
  unfold checkLratFast at h
  cases hr : runLratFast (initFastState db numVars) steps with
  | none => rw [hr] at h; cases h
  | some st' =>
    rw [hr] at h
    dsimp only at h
    have ⟨_, hsat⟩ := runLratFast_sound (initFastState db numVars) st' steps
      (initFastState_clean db numVars) hr
    have ⟨hfalse, _⟩ := hsat ⟨rfl, a, hdb⟩
    rw [hfalse] at h; cases h

/-! ## 6. Kernel Witnesses (`PHP(3, 2)` and RAT + Delete) -/

/-- `PHP(3, 2)` as a `FastClauseDB` verified by `checkLratFast` in the Lean 4 kernel. -/
theorem cadical_php32_lrat_fast_verified :
    ∀ a : Assign, ¬ fastDbEval a (clauseDBToFast php32DB) :=
  checkLratFast_sound (clauseDBToFast php32DB) 6 cadicalPhp32Lrat (by decide)

/-- Full RUP + RAT + Deletion witness verified by `checkLratFast` in the Lean 4 kernel. -/
theorem lrat_rat_delete_fast_verified :
    ∀ a : Assign, ¬ fastDbEval a (clauseDBToFast ratDeleteDemoDB) :=
  checkLratFast_sound (clauseDBToFast ratDeleteDemoDB) 99 ratDeleteDemoProof (by decide)

/-! ## 1. Low-Level Zero-Allocation `ByteArray` Scanners -/

/-- Check if byte `b` is ASCII whitespace (`' '`, `'\t'`, `'\r'`, `'\n'`). -/
@[inline] private def isSpaceByte (b : UInt8) : Bool :=
  b == 32 || b == 9 || b == 13 || b == 10

/-- Check if byte `b` is horizontal whitespace (`' '`, `'\t'`, `'\r'`). -/
@[inline] private def isHSpaceByte (b : UInt8) : Bool :=
  b == 32 || b == 9 || b == 13

/-- Skip any whitespace bytes starting at `pos`. -/
private def skipSpaces (bs : ByteArray) (pos : Nat) : Nat :=
  if h : pos < bs.size then
    if isSpaceByte (bs.get! pos) then skipSpaces bs (pos + 1)
    else pos
  else pos
termination_by bs.size - pos

/-- Skip horizontal whitespace (`' '`, `'\t'`, `'\r'`) starting at `pos`. -/
private def skipHSpaces (bs : ByteArray) (pos : Nat) : Nat :=
  if h : pos < bs.size then
    if isHSpaceByte (bs.get! pos) then skipHSpaces bs (pos + 1)
    else pos
  else pos
termination_by bs.size - pos

/-- Advance `pos` past the next `'\n'` (or to `bs.size`). -/
private def skipLine (bs : ByteArray) (pos : Nat) : Nat :=
  if h : pos < bs.size then
    if bs.get! pos == 10 then pos + 1
    else skipLine bs (pos + 1)
  else pos
termination_by bs.size - pos


private theorem skipSpaces_ge (bs : ByteArray) (pos : Nat) : pos ≤ skipSpaces bs pos := by
  fun_induction skipSpaces bs pos with
  | case1 p hp hs ih => omega
  | case2 p hp hns => exact Nat.le_refl p
  | case3 p hnp => exact Nat.le_refl p

private theorem skipHSpaces_ge (bs : ByteArray) (pos : Nat) : pos ≤ skipHSpaces bs pos := by
  fun_induction skipHSpaces bs pos with
  | case1 p hp hs ih => omega
  | case2 p hp hns => exact Nat.le_refl p
  | case3 p hnp => exact Nat.le_refl p

private theorem skipLine_gt (bs : ByteArray) (pos : Nat) (h : pos < bs.size) : pos < skipLine bs pos := by
  fun_induction skipLine bs pos with
  | case1 p hp hb => omega
  | case2 p hp hnb ih =>
    by_cases h1 : p + 1 < bs.size
    · have := ih h1; omega
    · unfold skipLine; simp [h1]
  | case3 p hnp => exact absurd h hnp

@[inline] private def isAsciiWs (b : UInt8) : Bool :=
  b == 32 || b == 9 || b == 13 || b == 10

/-- Scan an unsigned decimal `Nat` starting at `pos`, requiring ASCII whitespace or EOF immediately after. -/
private def scanNatAux (bs : ByteArray) (pos : Nat) (acc : Nat) (hasDigit : Bool) :
    Option (Nat × Nat) :=
  if h : pos < bs.size then
    let b := bs.get! pos
    if b >= 48 && b <= 57 then
      scanNatAux bs (pos + 1) (acc * 10 + (b - 48).toNat) true
    else if hasDigit && isAsciiWs b then some (acc, pos)
    else none
  else if hasDigit then some (acc, pos)
  else none
termination_by bs.size - pos

@[inline] private def scanNat (bs : ByteArray) (pos : Nat) : Option (Nat × Nat) :=
  scanNatAux bs pos 0 false

/-- Scan a signed decimal integer as `(isNeg, absVal, newPos)`. -/
@[inline] private def scanSignedNat (bs : ByteArray) (pos : Nat) : Option (Bool × Nat × Nat) :=
  if pos < bs.size then
    let b := bs.get! pos
    if b == 45 then -- '-'
      match scanNat bs (pos + 1) with
      | some (n, pos') => some (true, n, pos')
      | none => none
    else
      match scanNat bs pos with
      | some (n, pos') => some (false, n, pos')
      | none => none
  else none

/-! ## 2. Fast `ByteArray` DIMACS CNF Parser -/

/-- Check whether byte offset `p` sits at the beginning of a line (modulo leading horizontal whitespace). -/
private def isAtLineStart (bs : ByteArray) : Nat → Bool
  | 0 => true
  | p + 1 =>
    let prev := bs.get! p
    if prev == 10 then true
    else if prev == 32 || prev == 9 || prev == 13 then isAtLineStart bs p
    else false

/-- Parse a strict `p cnf <numVars> <numClauses>` header line starting at `'p'`. -/
private def parsePcnfHeader (bs : ByteArray) (pos : Nat) :
    Except String (Nat × Nat × Nat) :=
  if !(pos + 1 < bs.size && (bs.get! (pos + 1) == 32 || bs.get! (pos + 1) == 9)) then
    .error s!"Malformed 'p' header (missing space after 'p') in DIMACS CNF at byte offset {pos}"
  else
    let p1 := skipHSpaces bs (pos + 1)
    if p1 + 3 <= bs.size &&
        bs.get! p1 == 99 && bs.get! (p1 + 1) == 110 && bs.get! (p1 + 2) == 102 &&
        (p1 + 3 < bs.size && (bs.get! (p1 + 3) == 32 || bs.get! (p1 + 3) == 9)) then
      let p2 := skipHSpaces bs (p1 + 3)
      match scanNat bs p2 with
      | none => .error s!"Invalid variable count in 'p cnf' header at byte offset {p2}"
      | some (hdrVars, p3) =>
        let p4 := skipHSpaces bs p3
        match scanNat bs p4 with
        | none => .error s!"Invalid clause count in 'p cnf' header at byte offset {p4}"
        | some (hdrClauses, p5) =>
          let p6 := skipHSpaces bs p5
          if p6 < bs.size && bs.get! p6 != 10 then
            .error s!"Unexpected trailing bytes in 'p cnf' header at byte offset {p6}"
          else
            let nextPos := if p6 < bs.size then p6 + 1 else p6
            .ok (hdrVars, hdrClauses, nextPos)
    else
      .error s!"Malformed 'p' header in DIMACS CNF at byte offset {pos}"

/-- Validate header counts at EOF / SATLIB `%` sentinel. -/
private def finishCnfParse (db : FastClauseDB) (curRev : List Lit)
    (maxVar numClauses : Nat) (hdr : Option (Nat × Nat)) :
    Except String (FastClauseDB × Nat × Nat) :=
  if !curRev.isEmpty then
    .error "Unterminated clause in DIMACS CNF (missing trailing 0)"
  else
    match hdr with
    | none => .error "Missing 'p cnf <vars> <clauses>' header in DIMACS CNF"
    | some (hdrVars, hdrClauses) =>
      if numClauses != hdrClauses then
        .error s!"DIMACS CNF clause count mismatch: header={hdrClauses}, parsed={numClauses}"
      else if maxVar > hdrVars then
        .error s!"DIMACS CNF variable {maxVar} exceeds header numVars={hdrVars}"
      else
        .ok (db, maxVar, numClauses)

/-- Parse DIMACS CNF clauses directly into a 1-based `FastClauseDB` (`db[0] = none`, `db[1..m]`). -/
private def parseCnfLoop (bs : ByteArray) (pos : Nat) (db : FastClauseDB)
    (curRev : List Lit) (maxVar : Nat) (numClauses : Nat) (hdr : Option (Nat × Nat)) :
    Except String (FastClauseDB × Nat × Nat) :=
  let p := skipSpaces bs pos
  have _hle : pos ≤ p := skipSpaces_ge bs pos
  if h : p < bs.size then
    let b := bs.get! p
    if b == 99 then -- 'c' comment (must be at line start and outside an open clause)
      if isAtLineStart bs p && curRev.isEmpty then
        have _hgt : pos < skipLine bs (skipSpaces bs pos) := Nat.lt_of_le_of_lt _hle (skipLine_gt bs p h)
        have _hlt : pos < bs.size := Nat.lt_of_le_of_lt _hle h
        parseCnfLoop bs (skipLine bs p) db curRev maxVar numClauses hdr
      else
        .error s!"Comment 'c' not allowed mid-line or inside a clause at byte offset {p}"
    else if b == 37 then -- '%' SATLIB EOF marker (must be at line start)
      if isAtLineStart bs p then
        finishCnfParse db curRev maxVar numClauses hdr
      else
        .error s!"SATLIB '%' marker not allowed mid-line at byte offset {p}"
    else if b == 112 then -- 'p cnf <V> <C>' (must appear at line start before any clause)
      if !isAtLineStart bs p then
        .error s!"Header 'p cnf' must appear at start of line at byte offset {p}"
      else if hdr.isSome then
        .error s!"Duplicate 'p cnf' header in DIMACS CNF at byte offset {p}"
      else if !curRev.isEmpty || numClauses > 0 then
        .error s!"Header 'p cnf' must precede all clauses at byte offset {p}"
      else
        match parsePcnfHeader bs p with
        | .error e => .error e
        | .ok (hv, hc, pos') =>
          if _hgt : p < pos' then
            parseCnfLoop bs pos' db curRev maxVar numClauses (some (hv, hc))
          else .error s!"Parser made no progress on 'p cnf' header at byte offset {p}"
    else
      if hdr.isNone then
        .error s!"Clause data encountered before 'p cnf' header at byte offset {p}"
      else
        match scanSignedNat bs p with
        | none => .error s!"Invalid token in DIMACS CNF at byte offset {p}"
        | some (isNeg, n, pos') =>
          if _hgt : p < pos' then
            if n == 0 then
              if isNeg then .error s!"Invalid literal -0 in DIMACS CNF at byte offset {p}"
              else
                parseCnfLoop bs pos' (db.push (some curRev.reverse)) [] maxVar (numClauses + 1) hdr
            else
              let lit : Lit := ⟨n, !isNeg⟩
              let maxVar' := if n > maxVar then n else maxVar
              parseCnfLoop bs pos' db (lit :: curRev) maxVar' numClauses hdr
          else .error s!"Parser made no progress in DIMACS CNF at byte offset {p}"
  else
    finishCnfParse db curRev maxVar numClauses hdr
termination_by bs.size - pos

/-- Parse a DIMACS CNF `ByteArray` into `(db, maxVar, numClauses)` with strict header and SATLIB `%` EOF checks. -/
def parseDimacsCnfFast (bs : ByteArray) : Except String (FastClauseDB × Nat × Nat) :=
  let initDb : FastClauseDB := (Array.mkEmpty 400000).push none
  parseCnfLoop bs 0 initDb [] 0 0 none

/-! ## 3. Fast Streaming `ByteArray` LRAT Line Parser & Verified Checker -/

/-- Parse positive deletion IDs up to `0` on the current line. -/
private def parseDelIds (bs : ByteArray) (pos : Nat) (accRev : List Nat) :
    Except String (List Nat × Nat) :=
  have _hle : pos ≤ skipHSpaces bs pos := skipHSpaces_ge bs pos
  let pos := skipHSpaces bs pos
  if _h : pos < bs.size then
    match scanNat bs pos with
    | none => .error s!"Invalid deletion clause ID at byte offset {pos}"
    | some (n, pos') =>
      if _hgt : pos < pos' then
        if n == 0 then .ok (accRev.reverse, pos')
        else parseDelIds bs pos' (n :: accRev)
      else .error s!"No progress parsing deletion ID at byte offset {pos}"
  else .error "Deletion step missing terminating 0"
termination_by bs.size - pos

/-- Parse clause literals up to `0` on the current line. -/
private def parseClauseLits (bs : ByteArray) (pos : Nat) (accRev : List Lit) :
    Except String (Clause × Nat) :=
  have _hle : pos ≤ skipHSpaces bs pos := skipHSpaces_ge bs pos
  let pos := skipHSpaces bs pos
  if _h : pos < bs.size then
    match scanSignedNat bs pos with
    | none => .error s!"Invalid literal in LRAT clause at byte offset {pos}"
    | some (isNeg, n, pos') =>
      if _hgt : pos < pos' then
        if n == 0 then
          if isNeg then .error s!"Invalid literal -0 in LRAT clause at byte offset {pos}"
          else .ok (accRev.reverse, pos')
        else parseClauseLits bs pos' (⟨n, !isNeg⟩ :: accRev)
      else .error s!"No progress parsing literal at byte offset {pos}"
  else .error "LRAT addition step missing clause terminator 0"
termination_by bs.size - pos

/-- Parse RAT sub-hints after the first negative hint `-curCid`. -/
private def parseRatSubHints (bs : ByteArray) (pos : Nat) (curCid : Nat)
    (curSubRev : List Nat) (pairsRev : List (Nat × List Nat)) :
    Except String (List (Nat × List Nat) × Nat) :=
  have _hle : pos ≤ skipHSpaces bs pos := skipHSpaces_ge bs pos
  let pos := skipHSpaces bs pos
  if _h : pos < bs.size then
    match scanSignedNat bs pos with
    | none => .error s!"Invalid RAT hint integer at byte offset {pos}"
    | some (isNeg, n, pos') =>
      if _hgt : pos < pos' then
        if n == 0 then
          if isNeg then .error s!"Invalid hint -0 in LRAT RAT step at byte offset {pos}"
          else .ok (((curCid, curSubRev.reverse) :: pairsRev).reverse, pos')
        else if isNeg then
          parseRatSubHints bs pos' n [] ((curCid, curSubRev.reverse) :: pairsRev)
        else
          parseRatSubHints bs pos' curCid (n :: curSubRev) pairsRev
      else .error s!"No progress parsing RAT hint at byte offset {pos}"
  else .error "LRAT RAT step missing hint terminator 0"
termination_by bs.size - pos

/-- Parse LRAT hints up to `0`: fast path returns `Sum.inl rupHints` if all positive,
    or `Sum.inr (rupHints, ratHints)` if any negative hint appears. -/
private def parseHints (bs : ByteArray) (pos : Nat) (rupRev : List Nat) :
    Except String ((List Nat ⊕ (List Nat × List (Nat × List Nat))) × Nat) :=
  have _hle : pos ≤ skipHSpaces bs pos := skipHSpaces_ge bs pos
  let pos := skipHSpaces bs pos
  if _h : pos < bs.size then
    match scanSignedNat bs pos with
    | none => .error s!"Invalid hint integer at byte offset {pos}"
    | some (isNeg, n, pos') =>
      if _hgt : pos < pos' then
        if n == 0 then
          if isNeg then .error s!"Invalid hint -0 in LRAT step at byte offset {pos}"
          else .ok (.inl rupRev.reverse, pos')
        else if isNeg then
          match parseRatSubHints bs pos' n [] [] with
          | .error e => .error e
          | .ok (ratPairs, pos'') => .ok (.inr (rupRev.reverse, ratPairs), pos'')
        else
          parseHints bs pos' (n :: rupRev)
      else .error s!"No progress parsing hint at byte offset {pos}"
  else .error "LRAT addition step missing hint terminator 0"
termination_by bs.size - pos

/-- Parse a single non-empty, non-comment LRAT line starting at `pos` into `(step, isAdd, nextPos)`. -/
private def parseOneLratLine (bs : ByteArray) (pos : Nat) :
    Except String (LratStep × Bool × Nat) :=
  match scanNat bs pos with
  | none => .error s!"Invalid LRAT step ID at byte offset {pos}"
  | some (id, pos1) =>
    let pos1 := skipHSpaces bs pos1
    if pos1 < bs.size && bs.get! pos1 == 100 then -- 'd'
      match parseDelIds bs (pos1 + 1) [] with
      | .error e => .error e
      | .ok (delIds, pos2) =>
        let pos2 := skipHSpaces bs pos2
        if pos2 < bs.size && bs.get! pos2 != 10 then
          .error s!"Unexpected trailing bytes after deletion 0 at byte offset {pos2}"
        else
          .ok (.delete delIds, false, if pos2 < bs.size then pos2 + 1 else pos2)
    else
      if id == 0 then
        .error s!"LRAT clause ID must be positive at byte offset {pos}"
      else
        match parseClauseLits bs pos1 [] with
        | .error e => .error e
        | .ok (clause, pos2) =>
          match parseHints bs pos2 [] with
          | .error e => .error e
          | .ok (hintsRes, pos3) =>
            let pos3 := skipHSpaces bs pos3
            if pos3 < bs.size && bs.get! pos3 != 10 then
              .error s!"Unexpected trailing bytes after hints in step {id} at byte offset {pos3}"
            else
              let nextPos := if pos3 < bs.size then pos3 + 1 else pos3
              match hintsRes with
              | .inl rupHints =>
                .ok (.addRup id clause rupHints, true, nextPos)
              | .inr (rupHints, ratHints) =>
                match clause with
                | [] => .error s!"RAT step {id} has empty clause (no pivot)"
                | pivot :: _ => .ok (.addRat id pivot clause rupHints ratHints, true, nextPos)

/--
Total fuel-bounded streaming LRAT verifier over a raw `ByteArray`.
Every parsed step is fed directly into `Db666.stepFast` without building `List LratStep`.
-/
private def verifyLratLoop (bs : ByteArray) :
    Nat → Nat → FastState → Nat → Nat → Except String (FastState × Nat × Nat)
  | 0, _, _, _, _ => .error "LRAT streaming verifier fuel exhausted"
  | fuel + 1, pos, st, addSteps, delSteps =>
    let pos := skipSpaces bs pos
    if pos < bs.size then
      if bs.get! pos == 99 then -- 'c' comment
        verifyLratLoop bs fuel (skipLine bs pos) st addSteps delSteps
      else
        match parseOneLratLine bs pos with
        | .error e => .error e
        | .ok (step, isAdd, nextPos) =>
          match stepFast st step with
          | none => .error s!"LRAT verification failed at byte offset {pos} (add={addSteps}, del={delSteps})"
          | some st' =>
            let addSteps' := if isAdd then addSteps + 1 else addSteps
            let delSteps' := if isAdd then delSteps else delSteps + 1
            verifyLratLoop bs fuel nextPos st' addSteps' delSteps'
    else
      .ok (st, addSteps, delSteps)

/-- Stream-verify an entire ASCII LRAT `ByteArray` starting from `st`. -/
def verifyLratBytesFast (bs : ByteArray) (st : FastState) :
    Except String (FastState × Nat × Nat) :=
  verifyLratLoop bs (bs.size + 1) 0 st 0 0

/-! ## 4. End-to-End Streaming CLI Soundness Theorem -/

private theorem verifyLratLoop_sound (bs : ByteArray) (fuel pos : Nat)
    (st st' : FastState) (addSteps delSteps addOut delOut : Nat)
    (hclean : st.Clean)
    (hloop : verifyLratLoop bs fuel pos st addSteps delSteps = .ok (st', addOut, delOut)) :
    st'.Clean ∧
    ((st.unsat = false ∧ (∃ a : Assign, fastDbEval a st.db)) →
     (st'.unsat = false ∧ (∃ a' : Assign, fastDbEval a' st'.db))) := by
  induction fuel generalizing pos st addSteps delSteps with
  | zero => simp [verifyLratLoop] at hloop
  | succ fuel ih =>
    unfold verifyLratLoop at hloop
    dsimp only at hloop
    split at hloop
    · split at hloop
      · exact ih _ st addSteps delSteps hclean hloop
      · cases hp : parseOneLratLine bs (skipSpaces bs pos) with
        | error e => rw [hp] at hloop; cases hloop
        | ok triple =>
          rw [hp] at hloop
          rcases triple with ⟨step, isAdd, nextPos⟩
          dsimp only at hloop
          cases hs : stepFast st step with
          | none => rw [hs] at hloop; cases hloop
          | some st1 =>
            rw [hs] at hloop
            dsimp only at hloop
            have ⟨hcl1, hsat1⟩ := stepFast_sound st st1 step hclean hs
            have ⟨hcl2, hsat2⟩ := ih nextPos st1 _ _ hcl1 hloop
            exact ⟨hcl2, fun h => hsat2 (hsat1 h)⟩
    · injection hloop with hpair
      injection hpair with hst _
      subst hst
      exact ⟨hclean, id⟩

/--
**End-to-End Streaming CLI Soundness Theorem (`verifyLratBytesFast_sound`):**
If `parseDimacsCnfFast cnfBytes = .ok (db, maxVar, numClauses)`,
`verifyLratBytesFast lratBytes (initFastState db maxVar) = .ok (st', addSteps, delSteps)`,
and `st'.unsat = true`, then `db` is mathematically unsatisfiable
(`∀ a : Assign, ¬ fastDbEval a db`).
-/
theorem verifyLratBytesFast_sound (cnfBytes lratBytes : ByteArray)
    (db : FastClauseDB) (maxVar numClauses : Nat)
    (st' : FastState) (addSteps delSteps : Nat)
    (_hCnf : parseDimacsCnfFast cnfBytes = .ok (db, maxVar, numClauses))
    (hLrat : verifyLratBytesFast lratBytes (initFastState db maxVar) = .ok (st', addSteps, delSteps))
    (hUnsat : st'.unsat = true) :
    ∀ a : Assign, ¬ fastDbEval a db := by
  intro a hdb
  have ⟨_, hsat⟩ := verifyLratLoop_sound lratBytes (lratBytes.size + 1) 0
    (initFastState db maxVar) st' 0 0 addSteps delSteps
    (initFastState_clean db maxVar) hLrat
  have ⟨hfalse, _⟩ := hsat ⟨rfl, a, hdb⟩
  rw [hfalse] at hUnsat
  cases hUnsat

end Db666

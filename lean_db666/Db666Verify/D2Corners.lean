import Db666Verify.D2Bands
import Db666Verify.KPortOrder

/-!
D2-01, §5. The rotation is a list in counterclockwise order. A clockwise walk
first traverses the prefix before its starting germ in reverse, then wraps
around to the end and traverses the remaining suffix in reverse. Theorems
below identify each step with the modular subscript used in `tk_hybrid_probe.py`.
-/

namespace Db666.D2Corners

variable {α : Type} [DecidableEq α]

/-- `corner_list_cw` at an outer vertex, excluding the reference edge. -/
def cornerListCW (rot : List α) (ref : α) : List α :=
  let i := rot.idxOf ref
  (rot.take i).reverse ++ (rot.drop (i + 1)).reverse

/-- Clockwise scan from `a` to the first occurrence of `b`, excluding both. -/
def sector (rot : List α) (a b : α) : List α :=
  let walk := cornerListCW rot a
  walk.take (walk.idxOf b)

/-- `split_corner_u` returns stretches 1 and 5 in this order. -/
def splitCornerU (rot : List α) (a b : α) : List α × List α :=
  (sector rot a b, sector rot b a)

/-- Assemble the four local walks for the surgery on the two path bands.
`e1` and `e2` are lists of crossing labels ordered along the oriented path. -/
def layout (e1 e2 hub rot1 rot2 : List α) (a b : α) : D2Bands.Layout α where
  e1 := e1
  e2 := e2
  v1 := cornerListCW rot1 a
  v2 := cornerListCW rot2 b
  top := (splitCornerU hub a b).1
  bot := (splitCornerU hub a b).2

variable {rot : List α} {a b e : α}

private theorem idx_at {l r : List α} (h : (l ++ a :: r).Nodup) :
    (l ++ a :: r).idxOf a = l.length := by
  have ha : a ∉ l := fun ha =>
    (List.nodup_append.mp h).2.2 a ha a (List.mem_cons_self ..) rfl
  simp [List.idxOf_append, ha]

private theorem corner_at {l r : List α} (h : (l ++ a :: r).Nodup) :
    cornerListCW (l ++ a :: r) a = l.reverse ++ r.reverse := by
  simp only [cornerListCW, idx_at h, List.take_left]
  rw [List.drop_append]
  simp

/-- All germs occur exactly once when the cut germ is put back at the start. -/
theorem corner_perm (nd : rot.Nodup) (ha : a ∈ rot) :
    (a :: cornerListCW rot a).Perm rot := by
  obtain ⟨l, r, rfl⟩ := List.append_of_mem ha
  rw [corner_at nd]
  exact ((l.reverse_perm.append r.reverse_perm).cons a).trans List.perm_middle.symm

theorem corner_length (ha : a ∈ rot) : (cornerListCW rot a).length = rot.length - 1 := by
  have hi := List.idxOf_lt_length_iff.mpr ha
  simp only [cornerListCW, List.length_append, List.length_reverse, List.length_take,
    List.length_drop]
  omega

theorem corner_nodup (nd : rot.Nodup) (ha : a ∈ rot) : (cornerListCW rot a).Nodup :=
  (List.nodup_cons.mp ((corner_perm nd ha).nodup_iff.mpr nd)).2

theorem mem_corner_iff (nd : rot.Nodup) (ha : a ∈ rot) :
    e ∈ cornerListCW rot a ↔ e ∈ rot ∧ e ≠ a := by
  have perm := corner_perm nd ha
  have absent := (List.nodup_cons.mp (perm.nodup_iff.mpr nd)).1
  rw [← perm.mem_iff, List.mem_cons]
  grind

/-- Python's `rot[(idx - step) % k]` at `step = j + 1`. The additional
turn in the dividend keeps the subtraction in the natural numbers. -/
theorem corner_get (ha : a ∈ rot) {j : Nat} (hj : j < (cornerListCW rot a).length) :
    (cornerListCW rot a)[j] =
      rot[(rot.idxOf a + rot.length - (j + 1)) % rot.length]'(
        Nat.mod_lt _ (by have := List.idxOf_lt_length_iff.mpr ha; omega)) := by
  have hi := List.idxOf_lt_length_iff.mpr ha
  have hj' : j < rot.length - 1 := by rwa [corner_length ha] at hj
  have len : (rot.take (rot.idxOf a)).length = rot.idxOf a := by
    rw [List.length_take, Nat.min_eq_left (Nat.le_of_lt hi)]
  simp only [cornerListCW] at hj ⊢
  by_cases h : j < rot.idxOf a
  · have hleft : j < (rot.take (rot.idxOf a)).reverse.length := by rw [List.length_reverse, len]; exact h
    rw [List.getElem_append_left hleft, List.getElem_reverse, List.getElem_take]
    have heq : rot.idxOf a + rot.length - (j + 1) = rot.idxOf a - (j + 1) + rot.length :=
      by omega
    congr 1
    rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    omega
  · have hright : (rot.take (rot.idxOf a)).reverse.length ≤ j := by rw [List.length_reverse, len]; omega
    rw [List.getElem_append_right hright, List.getElem_reverse,
      List.getElem_drop]
    congr 1
    rw [Nat.mod_eq_of_lt (by omega), List.length_drop, List.length_reverse, len]
    omega

/-! ## The two opposite cuts of the same rotation -/

private theorem ordered_cuts (l m r : List α)
    (nd : (l ++ a :: (m ++ b :: r)).Nodup) :
    cornerListCW (l ++ a :: (m ++ b :: r)) a = (l.reverse ++ r.reverse) ++ b :: m.reverse ∧
    cornerListCW (l ++ a :: (m ++ b :: r)) b = m.reverse ++ a :: (l.reverse ++ r.reverse) := by
  constructor
  · rw [corner_at nd]
    simp
  · have nd' : ((l ++ a :: m) ++ b :: r).Nodup := by simpa using nd
    simpa using corner_at nd'

private theorem both_cuts (nd : rot.Nodup) (ha : a ∈ rot) (hb : b ∈ rot) (hne : a ≠ b) :
    ∃ top bot, cornerListCW rot a = top ++ b :: bot ∧ cornerListCW rot b = bot ++ a :: top := by
  obtain ⟨l, r, rfl⟩ := List.append_of_mem ha
  rcases List.mem_append.mp hb with left | right
  · obtain ⟨s, t, rfl⟩ := List.append_of_mem left
    have nd' : (s ++ b :: (t ++ a :: r)).Nodup := by simpa using nd
    obtain ⟨cb, ca⟩ := ordered_cuts s t r nd'
    exact ⟨t.reverse, s.reverse ++ r.reverse, by simpa using ca, by simpa using cb⟩
  · obtain ⟨s, t, rfl⟩ := List.append_of_mem ((List.mem_cons.mp right).resolve_left hne.symm)
    exact ⟨l.reverse ++ t.reverse, s.reverse, ordered_cuts l s t nd⟩

private theorem sector_at {l r : List α} (nd : rot.Nodup) (ha : a ∈ rot)
    (walk : cornerListCW rot a = l ++ b :: r) : sector rot a b = l := by
  have hn := corner_nodup nd ha
  rw [walk] at hn
  simp only [sector, walk, idx_at hn, List.take_left]

/-- Cutting after the first germ gives the whole upper sector, the second
germ, then the lower sector in the exact order of the second scan. -/
theorem split_cycle (nd : rot.Nodup) (ha : a ∈ rot) (hb : b ∈ rot) (hne : a ≠ b) :
    cornerListCW rot a = sector rot a b ++ b :: sector rot b a := by
  obtain ⟨_, _, ca, cb⟩ := both_cuts nd ha hb hne
  rw [sector_at nd ha ca, sector_at nd hb cb]
  exact ca

/-- The concatenated output lists are a permutation of all remaining germs. -/
theorem split_perm (nd : rot.Nodup) (ha : a ∈ rot) (hb : b ∈ rot) (hne : a ≠ b) :
    (a :: b :: (sector rot a b ++ sector rot b a)).Perm rot := by
  have hp := corner_perm nd ha
  rw [split_cycle nd ha hb hne] at hp
  exact (List.perm_middle.symm.cons a).trans hp

theorem split_nodup (nd : rot.Nodup) (ha : a ∈ rot) (hb : b ∈ rot) (hne : a ≠ b) :
    (sector rot a b ++ sector rot b a).Nodup := by
  have hall := (split_perm nd ha hb hne).nodup_iff.mpr nd
  exact (List.nodup_cons.mp (List.nodup_cons.mp hall).2).2

theorem split_disjoint (nd : rot.Nodup) (ha : a ∈ rot) (hb : b ∈ rot) (hne : a ≠ b)
    (he : e ∈ sector rot a b) : e ∉ sector rot b a :=
  fun he' => (List.nodup_append.mp (split_nodup nd ha hb hne)).2.2 e he e he' rfl

theorem split_coverage (nd : rot.Nodup) (ha : a ∈ rot) (hb : b ∈ rot) (hne : a ≠ b) :
    (e ∈ sector rot a b ∨ e ∈ sector rot b a) ↔ e ∈ rot ∧ e ≠ a ∧ e ≠ b := by
  have hp := split_perm nd ha hb hne
  have hall := hp.nodup_iff.mpr nd
  rw [← hp.mem_iff]
  simp only [List.nodup_cons, List.mem_cons, List.mem_append] at hall ⊢
  grind

/-- The Python length assertion follows from the permutation, including
when one of the sectors is empty. -/
theorem split_length (nd : rot.Nodup) (ha : a ∈ rot) (hb : b ∈ rot) (hne : a ≠ b) :
    (splitCornerU rot a b).1.length + (splitCornerU rot a b).2.length = rot.length - 2 := by
  have h := (split_perm nd ha hb hne).length_eq
  simp only [List.length_cons, List.length_append, splitCornerU] at h ⊢
  omega

theorem sector_length (rot : List α) (a b : α) :
    (sector rot a b).length = (cornerListCW rot a).idxOf b := by
  simp only [sector, List.length_take, Nat.min_eq_left List.idxOf_le_length]

theorem sector_get (ha : a ∈ rot) {j : Nat} (hj : j < (sector rot a b).length) :
    (sector rot a b)[j] =
      rot[(rot.idxOf a + rot.length - (j + 1)) % rot.length]'(
        Nat.mod_lt _ (by have := List.idxOf_lt_length_iff.mpr ha; omega)) := by
  simp only [sector] at hj ⊢
  rw [List.getElem_take, corner_get ha]

/-- Membership in the first sector is exactly the strict comparison of the
two ranks in the clockwise corner dictionary. The reference germ and missing
edges receive the out-of-range index, hence fail this test. -/
theorem mem_sector_iff (nd : rot.Nodup) (ha : a ∈ rot) :
    e ∈ sector rot a b ↔ (cornerListCW rot a).idxOf e < (cornerListCW rot a).idxOf b := by
  have hn := corner_nodup nd ha
  simp only [sector, List.mem_take_iff_getElem, Nat.min_eq_left List.idxOf_le_length]
  constructor
  · rintro ⟨i, hi, he⟩
    rw [← he, hn.idxOf_getElem]
    exact hi
  · intro h
    have hi := Nat.lt_of_lt_of_le h List.idxOf_le_length
    exact ⟨_, h, List.getElem_idxOf hi⟩

/-- The step immediately after the sector is exactly the stop germ.
The scan reaches it before completing a full turn. -/
theorem sector_stop (nd : rot.Nodup) (ha : a ∈ rot) (hb : b ∈ rot) (hne : a ≠ b) :
    (sector rot a b).length + 1 < rot.length ∧
    (rot.idxOf a + rot.length - ((sector rot a b).length + 1)) % rot.length = rot.idxOf b := by
  have h := List.idxOf_lt_length_iff.mpr ((mem_corner_iff nd ha).mpr ⟨hb, hne.symm⟩)
  rw [sector_length]
  constructor
  · rw [corner_length ha] at h
    omega
  · have hs := corner_get ha h
    rw [List.getElem_idxOf h] at hs
    have hi := congrArg (fun e => rot.idxOf e) hs
    simpa only [nd.idxOf_getElem] using hi.symm

/-- The zero-based Python dictionary index agrees with the geometric rank
already used for single-edge cuts in K-01. -/
theorem corner_rank_eq {d : Nat} (nd : rot.Nodup) (len : rot.length = d+1)
    (r i : Fin (d+1)) (hne : i ≠ r) (hr : rot.idxOf a = r.val) (hi : rot.idxOf b = i.val) :
    (cornerListCW rot a).idxOf b = (KPortOrder.cornerRank r i hne).val := by
  have ha : a ∈ rot := List.idxOf_lt_length_iff.mp (by omega)
  have hb : b ∈ rot := List.idxOf_lt_length_iff.mp (by omega)
  have hab : a ≠ b := by
    rintro rfl
    exact hne (Fin.ext (hi.symm.trans hr))
  obtain ⟨lt, stop⟩ := sector_stop nd ha hb hab
  rw [sector_length, len] at lt
  rw [sector_length, len, hr, hi] at stop
  let rank : Fin d := ⟨(cornerListCW rot a).idxOf b, by omega⟩
  exact congrArg Fin.val ((KPortOrder.cornerRank_iff r i hne rank).mpr stop.symm).symm

theorem sector_empty_iff (nd : rot.Nodup) (ha : a ∈ rot) (hb : b ∈ rot) (hne : a ≠ b) :
    sector rot a b = [] ↔
      (rot.idxOf a + rot.length - 1) % rot.length = rot.idxOf b := by
  constructor
  · intro h
    have stop := (sector_stop nd ha hb hne).2
    simpa [h] using stop
  · intro h
    apply Classical.byContradiction
    intro hn
    have hpos : 0 < (sector rot a b).length :=
      Nat.pos_of_ne_zero (fun hzero => hn (List.length_eq_zero_iff.mp hzero))
    have first := sector_get ha hpos
    have heq : (sector rot a b)[0] = b := by
      have hh := List.idxOf_lt_length_iff.mpr hb
      simpa [h, List.getElem_idxOf hh] using first
    have hmem := List.getElem_mem hpos
    rw [heq] at hmem
    exact ((split_coverage nd ha hb hne).mp (Or.inl hmem)).2.2 rfl

theorem degree_two (nd : rot.Nodup) (ha : a ∈ rot) (hb : b ∈ rot) (hne : a ≠ b)
    (h : rot.length = 2) : splitCornerU rot a b = ([], []) := by
  have count := split_length nd ha hb hne
  rw [h] at count
  apply Prod.ext <;> apply List.length_eq_zero_iff.mp <;> omega

theorem degree_one (ha : a ∈ rot) (h : rot.length = 1) : cornerListCW rot a = [] := by
  apply List.length_eq_zero_iff.mp
  rw [corner_length ha, h]

end Db666.D2Corners

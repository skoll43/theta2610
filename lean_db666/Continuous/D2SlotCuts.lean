import D2EightArcs

/-!
# Choosing eight consecutive intervals for finitely many marked points

At each step, insert a cut after all marks of the current slot and
before every mark of a later slot. Including the previous cut and the
right endpoint in the comparison keeps every interval nonempty, even
when some or all slots have no marks.
-/

open Set

namespace Db666.D2Geometry

private theorem finite_gap {L R : Set ℝ} (hl : L.Finite) (hr : R.Finite)
    (nl : L.Nonempty) (nr : R.Nonempty) (ordered : ∀ x ∈ L, ∀ y ∈ R, x < y) :
    ∃ c : ℝ, (∀ x ∈ L, x < c) ∧ ∀ y ∈ R, c < y := by
  obtain ⟨x, hx, top⟩ := hl.isCompact.exists_isMaxOn nl continuousOn_id
  obtain ⟨y, hy, bot⟩ := hr.isCompact.exists_isMinOn nr continuousOn_id
  obtain ⟨c, h₁, h₂⟩ := exists_between (ordered x hx y hy)
  exact ⟨c, fun _ h => lt_of_le_of_lt (top h) h₁, fun _ h => lt_of_lt_of_le h₂ (bot h)⟩

theorem slot_cuts {α : Type} [Finite α] {u : α → ℝ} {s : α → Fin 8} {a b : ℝ}
    (ab : a < b) (inside : ∀ x, u x ∈ Ioo a b) (h : ∀ x y, s x < s y → u x < u y) :
    ∃ w : ℕ → ℝ, StrictMonoOn w (Iic 8) ∧ w 0 = a ∧ w 8 = b ∧
      ∀ x, u x ∈ Ioo (w (s x).val) (w ((s x).val + 1)) := by
  let cuts (n : ℕ) := {c : ℝ // c < b ∧ ∀ x, n ≤ (s x).val → c < u x}
  have next (n : ℕ) (p : cuts n) :
      ∃ q : cuts (n + 1), p.val < q.val ∧ ∀ x, (s x).val = n → u x < q.val := by
    let L := insert p.val (u '' {x | (s x).val = n})
    let R := insert b (u '' {x | n < (s x).val})
    have hl : L.Finite := ((Set.toFinite _).image u).insert _
    have hr : R.Finite := ((Set.toFinite _).image u).insert _
    have hp : p.val ∈ L := mem_insert _ _
    have hb : b ∈ R := mem_insert _ _
    have ordered : ∀ x ∈ L, ∀ y ∈ R, x < y := by
      intro x hx y hy
      rcases mem_insert_iff.mp hx with rfl | ⟨i, hi, rfl⟩
      · rcases mem_insert_iff.mp hy with rfl | ⟨j, hj, rfl⟩
        · exact p.property.1
        · exact p.property.2 j (le_of_lt hj)
      · rcases mem_insert_iff.mp hy with rfl | ⟨j, hj, rfl⟩
        · exact (inside i).2
        · exact h i j (show (s i).val < (s j).val from lt_of_eq_of_lt hi hj)
    obtain ⟨q, low, high⟩ := finite_gap hl hr ⟨_, hp⟩ ⟨_, hb⟩ ordered
    refine ⟨⟨q, high b hb, fun x hx => high _ (mem_insert_of_mem _ ⟨x, hx, rfl⟩)⟩,
      low _ hp, fun x hx => low _ (mem_insert_of_mem _ ⟨x, hx, rfl⟩)⟩
  let start : cuts 0 := ⟨a, ab, fun x _ => (inside x).1⟩
  let seq : ∀ n, cuts n := Nat.rec (motive := cuts) start (fun n p => (next n p).choose)
  have step (n : ℕ) : (seq n).val < (seq (n + 1)).val ∧
      ∀ x, (s x).val = n → u x < (seq (n + 1)).val :=
    (next n (seq n)).choose_spec
  let w (n : ℕ) := if n = 8 then b else (seq n).val
  refine ⟨w, ?_, rfl, ite_eq_left rfl, fun x => ?_⟩
  · intro i _ j hj hij
    have inc : StrictMono (fun n => (seq n).val) := strictMono_nat_of_lt_succ fun n => (step n).1
    have low : i < 8 := hij.trans_le hj
    rw [show w i = (seq i).val from ite_eq_right low.ne]
    by_cases last : j = 8
    · rw [show w j = b from ite_eq_left last]
      exact (seq i).property.1
    · rw [show w j = (seq j).val from ite_eq_right last]
      exact inc hij
  · constructor
    · rw [show w (s x).val = (seq (s x).val).val from ite_eq_right (s x).isLt.ne]
      exact (seq (s x).val).property.2 x le_rfl
    · unfold w
      split
      · exact (inside x).2
      · exact (step _).2 x rfl

end Db666.D2Geometry

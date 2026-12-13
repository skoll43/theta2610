import D2ConcreteTheta

/-!
# Face permutation and orbit counts in the array representation

The array routine exchanges the low bit of a dart before applying the
rotation. The counter scans the array indices and retains one index for
each successful orbit-minimum test.
-/

namespace Db666.D2Geometry

private theorem xor_twin (d : ℕ) : d ^^^ 1 = dartTwin d := by
  have div : (d ^^^ 1) / 2 = d / 2 := by rw [Nat.xor_div_two]; simp
  have odd : (d ^^^ 1) % 2 = 1 ↔ ¬ d % 2 = 1 := by rw [Nat.xor_mod_two_eq_one]; simp
  unfold dartTwin
  split <;> omega

theorem facePermOf_finToArr {n : ℕ} (s : Fin (2*n) → Fin (2*n)) :
    facePermOf (finToArr s) = finToArr (s ∘ @alphaFin n) := by
  unfold facePermOf
  rw [finToArr_size]
  apply congrArg Array.ofFn
  funext i
  rw [xor_twin, finToArr_getElem_bang s _ (dartTwin_lt i.isLt)]
  rfl

private theorem count_range (p : ℕ → Bool) (m : ℕ) :
    (List.range m).foldl (fun a i => if p i then a + 1 else a) 0 =
      ((Finset.range m).filter (fun i => p i)).card := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.range_succ, List.foldl_append, ih, Finset.range_add_one]
    cases h : p m <;> simp [Finset.filter_insert, h]

theorem countOrbits_card {m : ℕ} (s : Fin m → Fin m) (p : Fin m → Prop) [DecidablePred p]
    (h : ∀ i : Fin m, orbitMinAux (finToArr s) i.val i.val i.val m = i.val ↔ p i) :
    countOrbits (finToArr s) = (Finset.univ.filter p).card := by
  unfold countOrbits
  rw [finToArr_size, count_range]
  symm
  refine Finset.card_bij (fun i _ => i.val) ?_ ?_ ?_
  · intro i hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr i.isLt,
      beq_iff_eq.mpr ((h i).mpr (Finset.mem_filter.mp hi).2)⟩
  · exact fun _ _ _ _ he => Fin.ext he
  · intro i hi
    obtain ⟨lt, ok⟩ := Finset.mem_filter.mp hi
    let j : Fin m := ⟨i, Finset.mem_range.mp lt⟩
    exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (h j).mp (beq_iff_eq.mp ok)⟩, rfl⟩

end Db666.D2Geometry

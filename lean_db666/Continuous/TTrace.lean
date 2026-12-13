import TIntervals

/-!
# Parity along a trace

A crossing time can have either color. Only colors strictly to its
left and right contribute. Sort the distinct times before peeling off
the first crossing, so the input list need not be in geometric order.
-/

open Set
open scoped unitInterval

namespace Db666.ThetaT

private theorem parity_succ (n : Nat) :
    decide ((n + 1) % 2 = 1) = !decide (n % 2 = 1) := by
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not]
  omega

private theorem ordered_trace (color : I → Bool) {a b : I} (ab : a < b)
    (xs : List I) (sorted : xs.Pairwise (· < ·))
    (inside : ∀ x ∈ xs, x ∈ Ioo a b)
    (same : ∀ l r : I, a ≤ l → l ≤ r → r ≤ b → (∀ x ∈ xs, x ∉ Icc l r) →
      color l = color r)
    (flip : ∀ x ∈ xs, ∀ l r : I, a ≤ l → l < x → x < r → r ≤ b →
      ∃ u ∈ Ioo l x, ∃ v ∈ Ioo x r, color u ≠ color v) :
    (color a ^^ color b) = decide (xs.length % 2 = 1) := by
  induction xs generalizing a with
  | nil =>
    rw [same a b le_rfl ab.le le_rfl (by simp)]
    simp
  | cons x xs ih =>
    obtain ⟨before,rest⟩ := List.pairwise_cons.mp sorted
    obtain ⟨ax, xb⟩ := inside x List.mem_cons_self
    have next : ∃ r, x < r ∧ r ≤ b ∧ ∀ y ∈ xs, r ≤ y := by
      cases xs with
      | nil => exact ⟨b, xb, le_rfl, by simp⟩
      | cons y ys =>
        refine ⟨y, before y List.mem_cons_self,
          (inside y (List.mem_cons_of_mem x List.mem_cons_self)).2.le, ?_⟩
        intro z hz
        rcases List.mem_cons.mp hz with rfl | mem
        · exact le_rfl
        · exact ((List.pairwise_cons.mp rest).1 z mem).le
    obtain ⟨r, xr, rb, first⟩ := next
    obtain ⟨u,hu,v,hv,ne⟩ := flip x List.mem_cons_self a r le_rfl ax xr rb
    have au : color a = color u := by
      apply same a u le_rfl hu.1.le (hu.2.trans xb).le
      intro y hy mem
      rcases List.mem_cons.mp hy with rfl | h
      · exact hu.2.not_ge mem.2
      · exact (hu.2.trans (before y h)).not_ge mem.2
    have av := (ax.trans hv.1).le
    have tail : (color v ^^ color b) = decide (xs.length % 2 = 1) := by
      refine ih (hv.2.trans_le rb) rest ?_ ?_ ?_
      · intro y hy
        exact ⟨hv.2.trans_le (first y hy), (inside y (List.mem_cons_of_mem x hy)).2⟩
      · intro l s vl ls sb clear
        apply same l s (av.trans vl) ls sb
        intro y hy
        rcases List.mem_cons.mp hy with rfl | h
        · exact fun mem => (hv.1.trans_le vl).not_ge mem.1
        · exact clear y h
      · intro y hy l s vl
        exact flip y (List.mem_cons_of_mem x hy) l s (av.trans vl)
    rw [au, Bool.eq_not_of_ne ne, Bool.not_xor, tail, List.length_cons, parity_succ]

/-- Isolated color flips count modulo two. No regularity of the coloring
is assumed at the marked times, and the witnesses around different
crossings need not use a common radius. -/
theorem trace_parity (color : I → Bool) {a b : I} (ab : a < b)
    (xs : List I) (nodup : xs.Nodup) (inside : ∀ x ∈ xs, x ∈ Ioo a b)
    (same : ∀ l r : I, a ≤ l → l ≤ r → r ≤ b → (∀ x ∈ xs, x ∉ Icc l r) →
      color l = color r)
    (flip : ∀ x ∈ xs, ∀ l r : I, a ≤ l → l < x → x < r → r ≤ b →
      ∃ u ∈ Ioo l x, ∃ v ∈ Ioo x r, color u ≠ color v) :
    (color a ^^ color b) = decide (xs.length % 2 = 1) := by
  have perm := List.mergeSort_perm xs (fun x y => decide (x ≤ y))
  have weak := List.pairwise_mergeSort' (· ≤ ·) xs
  have distinct := List.nodup_iff_pairwise_ne.mp (perm.nodup_iff.mpr nodup)
  have strict := (weak.and distinct).imp (fun h => h.1.lt_of_ne h.2)
  rw [← perm.length_eq]
  apply ordered_trace color ab _ strict
  · exact fun x hx => inside x (perm.mem_iff.mp hx)
  · intro l r al lr rb clear
    exact same l r al lr rb fun x hx => clear x (perm.mem_iff.mpr hx)
  · exact fun x hx => flip x (perm.mem_iff.mp hx)

end Db666.ThetaT

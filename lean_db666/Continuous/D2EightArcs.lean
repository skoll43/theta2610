import D2Eight

/-!
# Cutting a closed parametrized boundary into eight arcs

The parametrization is injective on the half-open period. The right
endpoint of the last closed interval therefore has to be identified
with the left endpoint of the first. No periodicity outside this
interval is needed.
-/

open Set

namespace Db666.D2Geometry

variable {X : Type} {w : ℕ → ℝ} {g : ℝ → X}

private theorem node_bounds (inc : StrictMonoOn w (Iic 8)) (i : Fin 8) :
    w 0 ≤ w i.val ∧ w i.val < w (i.val + 1) ∧ w (i.val + 1) ≤ w 8 := by
  have hi : i.val ∈ Iic 8 := i.isLt.le
  have hj : i.val + 1 ∈ Iic 8 := i.isLt
  exact ⟨inc.monotoneOn (Nat.zero_le _) hi (Nat.zero_le _),
    inc hi hj (Nat.lt_succ_self _), inc.monotoneOn hj (mem_Iic.mpr le_rfl) i.isLt⟩

private theorem end_value (seam : g (w 8) = g (w 0)) (i : Fin 8) :
    g (w (i.val + 1)) = g (w (i + 1).val) := by
  by_cases h : i = 7
  · subst i
    exact seam
  · rw [show (i + 1).val = i.val + 1 by omega]

/-- Within the half-open period the only possible extra representative
of an arc point is the closing endpoint of the eighth interval. -/
private theorem arc_time (inc : StrictMonoOn w (Iic 8)) (seam : g (w 8) = g (w 0))
    (inj : InjOn g (Ico (w 0) (w 8))) {t : ℝ} (ht : t ∈ Ico (w 0) (w 8))
    {j : Fin 8} (h : g t ∈ g '' Icc (w j.val) (w (j.val + 1))) :
    t ∈ Icc (w j.val) (w (j.val + 1)) ∨ t = w 0 ∧ j = 7 := by
  obtain ⟨u, hu, eq⟩ := h
  obtain ⟨lo, _, hi⟩ := node_bounds inc j
  rcases (hu.2.trans hi).eq_or_lt with he | lt
  · have eq8 : w (j.val + 1) = w 8 := le_antisymm hi (he ▸ hu.2)
    have hj : j.val + 1 = 8 :=
      inc.injOn (show j.val + 1 ∈ Iic 8 from j.isLt) (mem_Iic.mpr le_rfl) eq8
    rw [he, seam] at eq
    exact .inr ⟨inj ht (left_mem_Ico.mpr (ht.1.trans_lt ht.2)) eq.symm, by omega⟩
  · have same : u = t := inj ⟨lo.trans hu.1, lt⟩ ht eq
    exact .inl (same ▸ hu)

/-- Every parameter strictly between consecutive breakpoints belongs
to exactly the corresponding closed boundary piece. -/
theorem eight_arc_only (inc : StrictMonoOn w (Iic 8)) (seam : g (w 8) = g (w 0))
    (inj : InjOn g (Ico (w 0) (w 8))) (i : Fin 8) (t : ℝ)
    (ht : t ∈ Ioo (w i.val) (w (i.val + 1))) (j : Fin 8) :
    g t ∈ g '' Icc (w j.val) (w (j.val + 1)) ↔ j = i := by
  constructor
  · intro h
    obtain ⟨lo, _, hi⟩ := node_bounds inc i
    have low := lo.trans_lt ht.1
    have mid : t ∈ Ico (w 0) (w 8) := ⟨low.le, ht.2.trans_le hi⟩
    have hu := (arc_time inc seam inj mid h).resolve_right fun he => low.ne' he.1
    have h₁ : j.val < i.val + 1 :=
      (inc.lt_iff_lt j.isLt.le i.isLt).mp (hu.1.trans_lt ht.2)
    have h₂ : i.val < j.val + 1 :=
      (inc.lt_iff_lt i.isLt.le j.isLt).mp (ht.1.trans_le hu.2)
    omega
  · rintro rfl
    exact ⟨t, Ioo_subset_Icc_self ht, rfl⟩

/-- The two pieces containing a seam are its outgoing and incoming
pieces, including the seam at index zero. -/
theorem eight_arc_seam (inc : StrictMonoOn w (Iic 8)) (seam : g (w 8) = g (w 0))
    (inj : InjOn g (Ico (w 0) (w 8))) (i j : Fin 8) :
    g (w i.val) ∈ g '' Icc (w j.val) (w (j.val + 1)) ↔ j = i ∨ j + 1 = i := by
  constructor
  · intro h
    obtain ⟨lo, step, hi⟩ := node_bounds inc i
    have mid : w i.val ∈ Ico (w 0) (w 8) := ⟨lo, step.trans_le hi⟩
    rcases arc_time inc seam inj mid h with hu | ⟨eq, last⟩
    · have h₁ : j.val ≤ i.val := (inc.le_iff_le j.isLt.le i.isLt.le).mp hu.1
      have h₂ : i.val ≤ j.val + 1 := (inc.le_iff_le i.isLt.le j.isLt).mp hu.2
      omega
    · have h₀ : i.val = 0 := inc.injOn i.isLt.le (Nat.zero_le _) eq
      omega
  · have step := (node_bounds inc j).2.1.le
    rintro (rfl | rfl)
    · exact ⟨_, left_mem_Icc.mpr step, rfl⟩
    · exact ⟨_, right_mem_Icc.mpr step, end_value seam j⟩

private theorem arc_meet (inc : StrictMonoOn w (Iic 8)) (seam : g (w 8) = g (w 0))
    (inj : InjOn g (Ico (w 0) (w 8))) {i j : Fin 8} (hne : i ≠ j) {p : X}
    (hi : p ∈ g '' Icc (w i.val) (w (i.val + 1)))
    (hj : p ∈ g '' Icc (w j.val) (w (j.val + 1))) :
    (i + 1 = j ∧ p = g (w j.val)) ∨ (j + 1 = i ∧ p = g (w i.val)) := by
  obtain ⟨t, ht, rfl⟩ := hi
  rcases ht.1.eq_or_lt with eq | low
  · subst t
    exact .inr ⟨((eight_arc_seam inc seam inj i j).mp hj).resolve_left hne.symm, rfl⟩
  rcases ht.2.eq_or_lt with eq | high
  · subst t
    rw [end_value seam i] at hj ⊢
    have adj := (eight_arc_seam inc seam inj (i + 1) j).mp hj
    have same : j = i + 1 := adj.resolve_right (by omega)
    exact .inl ⟨same.symm, by rw [same]⟩
  · exact (hne.symm ((eight_arc_only inc seam inj i t ⟨low, high⟩ j).mp hj)).elim

private theorem arc_cover (inc : StrictMonoOn w (Iic 8)) (seam : g (w 8) = g (w 0)) :
    g '' Ico (w 0) (w 8) = ⋃ i : Fin 8, g '' Icc (w i.val) (w (i.val + 1)) := by
  ext p
  rw [mem_iUnion]
  constructor
  · rintro ⟨t, ht, rfl⟩
    have ex : ∃ k : ℕ, t < w k := ⟨8, ht.2⟩
    have top : Nat.find ex ≤ 8 := Nat.find_min' ex ht.2
    have step := Nat.find_spec ex
    have pos : Nat.find ex ≠ 0 := by
      intro eq
      rw [eq] at step
      exact ht.1.not_gt step
    have low : w (Nat.find ex - 1) ≤ t := not_lt.mp (Nat.find_min ex (by omega))
    refine ⟨⟨Nat.find ex - 1, by omega⟩, t, ⟨low, ?_⟩, rfl⟩
    change t ≤ w (Nat.find ex - 1 + 1)
    rw [Nat.sub_add_cancel (by omega : 1 ≤ Nat.find ex)]
    exact step.le
  · rintro ⟨i, t, ht, rfl⟩
    obtain ⟨lo, step, hi⟩ := node_bounds inc i
    rcases (ht.2.trans hi).eq_or_lt with eq | lt
    · exact ⟨w 0, left_mem_Ico.mpr ((lo.trans_lt step).trans_le hi), by rw [eq, seam]⟩
    · exact ⟨t, ⟨lo.trans ht.1, lt⟩, rfl⟩

theorem eight_arcs [TopologicalSpace X] {N D : Set X}
    (inc : StrictMonoOn w (Iic 8)) (cont : Continuous g) (seam : g (w 8) = g (w 0))
    (inj : InjOn g (Ico (w 0) (w 8))) (comp : D = (interior N)ᶜ)
    (common : frontier N = frontier D) (cover : frontier D = g '' Ico (w 0) (w 8)) :
    Eight N D (fun i => g '' Icc (w i.val) (w (i.val + 1))) (fun i => g (w i.val)) := by
  refine ⟨comp, common, cover.trans (arc_cover inc seam), ?_, ?_, ?_, ?_⟩
  · intro i
    exact (isConnected_Icc (node_bounds inc i).2.1.le).image g cont.continuousOn
  · intro _
    exact isCompact_Icc.image cont
  · intro i
    ext p
    rw [mem_singleton_iff]
    constructor
    · rintro ⟨hi, hj⟩
      have h := arc_meet inc seam inj (i := i) (j := i + 1) (by omega) hi hj
      exact (h.resolve_right (fun h => (by omega : i + 1 + 1 ≠ i) h.1)).2
    · rintro rfl
      exact ⟨(eight_arc_seam inc seam inj _ _).mpr (.inr rfl),
        (eight_arc_seam inc seam inj _ _).mpr (.inl rfl)⟩
  · intro i j ne after before
    apply disjoint_left.mpr
    intro p hi hj
    rcases arc_meet inc seam inj ne hi hj with h | h
    · exact after h.1
    · exact before h.1

end Db666.D2Geometry

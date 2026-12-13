import D2Polyline

/-!
Replace the middle of an arc by part of a polygonal path. The replacement
starts at its last meeting with the left segment and stops at its first
subsequent meeting with the right segment. The retained tails have
positive length because both outer endpoints are outside the patch.
-/

open Set
open scoped unitInterval

namespace Db666.D2Geometry

open D2Plane

private theorem splice_timing {L R u v : I} (lr : L < R) (uv : u < v) :
    ∃ h : I → I, Continuous h ∧ StrictMonoOn h (Icc L R) ∧ h L = u ∧ h R = v ∧
      ∃ c d : ℝ, ∀ t ∈ Icc L R, (h t : ℝ) = c + (t : ℝ) * d := by
  let d := ((v : ℝ) - u) / ((R : ℝ) - L)
  have den : 0 < (R : ℝ) - L := sub_pos.mpr lr
  have pos : 0 < d := div_pos (sub_pos.mpr uv) den
  let w (t : I) := (u : ℝ) + ((t : ℝ) - L) * d
  have mono : StrictMono w := by
    intro s t st
    exact add_lt_add_right (mul_lt_mul_of_pos_right
      (sub_lt_sub_right (show (s : ℝ) < t from st) _) pos) _
  have start : w L = u := by simp [w]
  have finish : w R = v := by
    unfold w d
    rw [mul_div_cancel₀ _ den.ne', add_sub_cancel]
  let h (t : I) := projIcc 0 1 zero_le_one (w t)
  have val (t : I) (ht : t ∈ Icc L R) : (h t : ℝ) = w t := by
    have range : w t ∈ Icc (0 : ℝ) 1 :=
      ⟨u.2.1.trans (start ▸ mono.monotone ht.1), (mono.monotone ht.2).trans (finish ▸ v.2.2)⟩
    rw [show h t = ⟨w t, range⟩ from projIcc_of_mem zero_le_one range]
  refine ⟨h, continuous_projIcc.comp (show Continuous w by unfold w; fun_prop), ?_,
    Subtype.ext ((val L (left_mem_Icc.mpr lr.le)).trans start),
    Subtype.ext ((val R (right_mem_Icc.mpr lr.le)).trans finish),
    (u : ℝ) - (L : ℝ) * d, d, ?_⟩
  · intro s hs t ht st
    change (h s : ℝ) < h t
    rw [val s hs, val t ht]
    exact mono st
  · intro t ht
    rw [val t ht]
    unfold w
    ring

private theorem splice_blocks {L R : I} {h : I → I} {q g : I → Plane}
    (lr : L < R) (ch : Continuous h) (mono : StrictMonoOn h (Icc L R))
    (affine : ∃ c d : ℝ, ∀ t ∈ Icc L R, (h t : ℝ) = c + (t : ℝ) * d)
    (poly : Polyline q) (mid : EqOn g (q ∘ h) (Icc L R)) :
    ∃ s : Finset (I × I), (∀ t ∈ Icc L R, ∃ p ∈ s, t ∈ Icc p.1 p.2) ∧
      ∀ p ∈ s, L ≤ p.1 ∧ p.2 ≤ R ∧ LinearOn g p.1 p.2 := by
  obtain ⟨c, d, val⟩ := affine
  have part (b : ↥poly.blocks) : ∃ p : I × I,
      (L ≤ p.1 ∧ p.2 ≤ R ∧ LinearOn g p.1 p.2) ∧
      ∀ t ∈ Icc L R, h t ∈ Icc b.val.1 b.val.2 → t ∈ Icc p.1 p.2 := by
    let J := Icc L R ∩ h ⁻¹' Icc b.val.1 b.val.2
    by_cases ne : J.Nonempty
    · have compact : IsCompact J := (isClosed_Icc.inter (isClosed_Icc.preimage ch)).isCompact
      obtain ⟨x, hx⟩ := compact.exists_isLeast ne
      obtain ⟨y, hy⟩ := compact.exists_isGreatest ne
      refine ⟨(x,y), ⟨hx.1.1.1, hy.1.1.2, ?_⟩,
        fun t ht hb => ⟨hx.2 ⟨ht, hb⟩, hy.2 ⟨ht, hb⟩⟩⟩
      obtain ⟨p, w, eq⟩ := poly.linear b.val b.property
      refine ⟨(p.1 + c * w.1, p.2 + c * w.2), (d * w.1, d * w.2), fun t ht => ?_⟩
      have ht' : t ∈ Icc L R := Icc_subset_Icc hx.1.1.1 hy.1.1.2 ht
      have hb : h t ∈ Icc b.val.1 b.val.2 :=
        ⟨hx.1.2.1.trans (mono.monotoneOn hx.1.1 ht' ht.1),
          (mono.monotoneOn ht' hy.1.1 ht.2).trans hy.1.2.2⟩
      rw [mid ht', Function.comp_apply, eq _ hb, val _ ht']
      apply Prod.ext <;> dsimp <;> ring
    · refine ⟨(L,L), ⟨le_rfl, lr.le, g L, 0, ?_⟩,
        fun t ht hb => (ne ⟨t, ht, hb⟩).elim⟩
      intro t ht
      have same : t = L := le_antisymm ht.2 ht.1
      simp [same]
  let tile (b : ↥poly.blocks) := (part b).choose
  refine ⟨poly.blocks.attach.image tile, ?_, ?_⟩
  · intro t ht
    obtain ⟨b, hb, mem⟩ := poly.cover (h t)
    exact ⟨tile ⟨b, hb⟩, Finset.mem_image_of_mem _ (Finset.mem_attach _ _),
      (part ⟨b, hb⟩).choose_spec.2 t ht mem⟩
  · intro p hp
    obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp hp
    exact (part b).choose_spec.1

private theorem splice_tail {g f : I → Plane} {a b x y : I} (line : LinearOn f a b)
    (lo : a ≤ x) (hi : y ≤ b) (same : EqOn g f (Icc x y)) : LinearOn g x y := by
  obtain ⟨p, d, eq⟩ := line
  exact ⟨p, d, fun t ht => (same ht).trans (eq t (Icc_subset_Icc lo hi ht))⟩

theorem splice_arc {U : Set Plane} {f q : I → Plane} {a l r b : I}
    (cf : Continuous f) (inj : Function.Injective f) (al : a < l) (lr : l < r) (rb : r < b)
    (left : LinearOn f a l) (right : LinearOn f r b) (ca : f a ∉ U) (cb : f b ∉ U)
    (cq : Continuous q) (iq : Function.Injective q) (pq : Nonempty (Polyline q))
    (ql : q 0 = f l) (qr : q 1 = f r) (qu : ∀ t, q t ∈ U) :
    ∃ g : I → Plane, ContinuousOn g (Icc a b) ∧ InjOn g (Icc a b) ∧
      (∃ L R : I, a < L ∧ L < R ∧ R < b ∧ EqOn g f (Icc a L) ∧ EqOn g f (Icc R b)) ∧
      (∀ t ∈ Icc a b, g t = f t ∨ g t ∈ U) ∧
      (∃ s : Finset (I × I), (∀ t ∈ Icc a b, ∃ p ∈ s, t ∈ Icc p.1 p.2) ∧
        ∀ p ∈ s, a ≤ p.1 ∧ p.2 ≤ b ∧ LinearOn g p.1 p.2) := by
  let A := q ⁻¹' (f '' Icc a l)
  have compactA : IsCompact A := ((isCompact_Icc.image cf).isClosed.preimage cq).isCompact
  obtain ⟨u, endA⟩ := compactA.exists_isGreatest
    ⟨0, l, right_mem_Icc.mpr al.le, ql.symm⟩
  obtain ⟨L, hL, atL⟩ := endA.1
  let B := Ici u ∩ q ⁻¹' (f '' Icc r b)
  have compactB : IsCompact B :=
    (isClosed_Ici.inter ((isCompact_Icc.image cf).isClosed.preimage cq)).isCompact
  obtain ⟨v, startB⟩ := compactB.exists_isLeast
    ⟨1, unitInterval.le_one', r, left_mem_Icc.mpr rb.le, qr.symm⟩
  obtain ⟨R, hR, atR⟩ := startB.1.2
  have midLt := (hL.2.trans_lt lr).trans_le hR.1
  have uv : u < v := lt_of_le_of_ne startB.1.1 fun eq =>
    midLt.ne (inj (atL.trans ((congrArg q eq).trans atR.symm)))
  have lo : a < L := hL.1.lt_of_ne fun eq => ca (eq.symm ▸ atL.symm ▸ qu u)
  have hi : R < b := hR.2.lt_of_ne fun eq => cb (eq ▸ atR.symm ▸ qu v)
  obtain ⟨h, ch, mono, hu, hv, affine⟩ := splice_timing midLt uv
  let g (t : I) := if t ∈ Icc L R then q (h t) else f t
  have mid : EqOn g (q ∘ h) (Icc L R) := fun _ ht => ite_eq_left ht
  have outside {t : I} (ht : t ∉ Ioo L R) : g t = f t := by
    by_cases inside : t ∈ Icc L R
    · rw [mid inside, Function.comp_apply]
      rcases inside.1.eq_or_lt with eq | gt
      · rw [← eq, hu, atL]
      have eq := inside.2.eq_or_lt.resolve_right fun lt => ht ⟨gt, lt⟩
      rw [eq, hv, atR]
    · exact ite_eq_right inside
  have headEq : EqOn g f (Icc a L) := fun _ ht => outside fun h => h.1.not_ge ht.2
  have tailEq : EqOn g f (Icc R b) := fun _ ht => outside fun h => h.2.not_ge ht.1
  refine ⟨g, ?_, ?_, ⟨L, R, lo, midLt, hi, headEq, tailEq⟩, ?_, ?_⟩
  · have head := cf.continuousOn.congr headEq
    have body := (cq.comp ch).continuousOn.congr mid
    have tail := cf.continuousOn.congr tailEq
    have first := head.union_of_isClosed body isClosed_Icc isClosed_Icc
    rw [Icc_union_Icc_eq_Icc lo.le midLt.le] at first
    have all := first.union_of_isClosed tail isClosed_Icc isClosed_Icc
    rwa [Icc_union_Icc_eq_Icc (lo.trans midLt).le hi.le] at all
  · have disjoint {s t : I} (hs : s ∈ Ioo L R) (ht : t ∈ Icc a b)
        (off : t ∉ Ioo L R) : g s ≠ g t := by
      have sm := Ioo_subset_Icc_self hs
      have after : u < h s := hu ▸ mono (left_mem_Icc.mpr midLt.le) sm hs.1
      have before : h s < v := hv ▸ mono sm (right_mem_Icc.mpr midLt.le) hs.2
      rw [mid sm, Function.comp_apply, outside off]
      intro eq
      rcases le_or_gt t L with tl | tl
      · exact after.not_ge (endA.2 ⟨t, ⟨ht.1, tl.trans hL.2⟩, eq.symm⟩)
      · have rt : R ≤ t := le_of_not_gt fun lt => off ⟨tl, lt⟩
        exact before.not_ge (startB.2 ⟨after.le, t, ⟨hR.1.trans rt, ht.2⟩, eq.symm⟩)
    intro x hx y hy eq
    by_cases xmid : x ∈ Ioo L R
    · by_cases ymid : y ∈ Ioo L R
      · have xm := Ioo_subset_Icc_self xmid
        have ym := Ioo_subset_Icc_self ymid
        rw [mid xm, mid ym] at eq
        exact mono.injOn xm ym (iq eq)
      · exact (disjoint xmid hy ymid eq).elim
    · by_cases ymid : y ∈ Ioo L R
      · exact (disjoint ymid hx xmid eq.symm).elim
      · rw [outside xmid, outside ymid] at eq
        exact inj eq
  · intro t _
    by_cases ht : t ∈ Icc L R
    · exact .inr ((mid ht).symm ▸ qu (h t))
    · exact .inl (ite_eq_right ht)
  · obtain ⟨poly⟩ := pq
    obtain ⟨s, cover, linear⟩ := splice_blocks midLt ch mono affine poly mid
    refine ⟨insert (a, L) (insert (R, b) s), ?_, ?_⟩
    · intro t ht
      rcases le_or_gt t L with h | h
      · exact ⟨(a,L), by simp, ht.1, h⟩
      rcases le_or_gt R t with k | k
      · exact ⟨(R,b), by simp, k, ht.2⟩
      obtain ⟨p, hp, hm⟩ := cover t ⟨h.le, k.le⟩
      exact ⟨p, by simp [hp], hm⟩
    · intro p hp
      simp only [Finset.mem_insert] at hp
      rcases hp with rfl | rfl | mem
      · exact ⟨le_rfl, (midLt.trans hi).le, splice_tail left le_rfl hL.2 headEq⟩
      · exact ⟨(lo.trans midLt).le, le_rfl, splice_tail right hR.1 le_rfl tailEq⟩
      obtain ⟨hl, hr, line⟩ := linear p mem
      exact ⟨lo.le.trans hl, hr.trans hi.le, line⟩

end Db666.D2Geometry

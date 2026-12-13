import D2OneMove

/-!
Common refinements for finitely many words. Pull back each new subdivision
to the original time interval. Previously safe words remain safe on all
subintervals. A point regular for all moves keeps an open block around it
whenever it started in one.
-/

open Set
open scoped unitInterval

namespace Db666.D2Geometry

open D2Plane

variable {f : I → Plane} {a b x y : I}

private theorem x_between (line : LinearOn f a b) (hx : x ∈ Icc a b) :
    ((f a).1 ≤ (f x).1 ∧ (f x).1 ≤ (f b).1) ∨
    ((f b).1 ≤ (f x).1 ∧ (f x).1 ≤ (f a).1) := by
  obtain ⟨p, v, eq⟩ := line
  have hab := hx.1.trans hx.2
  rw [eq a (left_mem_Icc.mpr hab), eq b (right_mem_Icc.mpr hab), eq x hx]
  simp only [add_le_add_iff_left]
  rcases le_total 0 v.1 with h | h
  · exact .inl ⟨mul_le_mul_of_nonneg_right hx.1 h, mul_le_mul_of_nonneg_right hx.2 h⟩
  · exact .inr ⟨mul_le_mul_of_nonpos_right hx.2 h, mul_le_mul_of_nonpos_right hx.1 h⟩

private theorem move_sub (line : LinearOn f a b) (hx : x ∈ Icc a b) (hy : y ∈ Icc a b)
    (M : Move) (safe : M.Safe (f a) (f b)) : M.Safe (f x) (f y) := by
  cases M with
  | affine => trivial
  | hinge r m =>
    rcases safe with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · have bound {z : I} (hz : z ∈ Icc a b) : (f z).1 ≤ r :=
        (x_between line hz).elim (fun h => h.2.trans hb) (fun h => h.2.trans ha)
      exact .inl ⟨bound hx, bound hy⟩
    · have bound {z : I} (hz : z ∈ Icc a b) : r ≤ (f z).1 :=
        (x_between line hz).elim (fun h => ha.trans h.1) (fun h => hb.trans h.1)
      exact .inr ⟨bound hx, bound hy⟩

theorem LinearOn.safe_sub (line : LinearOn f a b) (hx : x ∈ Icc a b) (hy : y ∈ Icc a b)
    (W : Word) (safe : W.Safe (f a) (f b)) : W.Safe (f x) (f y) := by
  induction W generalizing f with
  | nil => trivial
  | cons M W ih =>
    rw [Word.Safe] at safe ⊢
    have step : LinearOn (M.eval ∘ f) a b := line.image [M] ⟨safe.1, trivial⟩
    exact ⟨move_sub line hx hy M safe.1, ih step safe.2⟩

namespace Polyline

private def Within (s r : Finset (I × I)) : Prop :=
  ∀ u ∈ s, ∃ b ∈ r, u.1 ∈ Icc b.1 b.2 ∧ u.2 ∈ Icc b.1 b.2

private def OpenBlock (s : Finset (I × I)) (t : I) : Prop :=
  ∃ u ∈ s, t ∈ Ioo u.1 u.2

private theorem Within.trans {r s t : Finset (I × I)}
    (h : Within r s) (k : Within s t) : Within r t := by
  intro u hu
  obtain ⟨v, hv, left, right⟩ := h u hu
  obtain ⟨b, hb, lo, hi⟩ := k v hv
  have sub := Icc_subset_Icc lo.1 hi.2
  exact ⟨b, hb, sub left, sub right⟩

private theorem Within.safe {D E : Polyline f} {W : Word}
    (h : Within E.blocks D.blocks) (safe : D.Safe W) : E.Safe W := by
  intro u hu
  obtain ⟨b, hb, left, right⟩ := h u hu
  exact (D.linear b hb).safe_sub left right W (safe b hb)

private def pull (D : Polyline f) (s : Finset (I × I)) (sub : Within s D.blocks)
    (cover : ∀ t, ∃ u ∈ s, t ∈ Icc u.1 u.2) : Polyline f where
  blocks := s
  cover := cover
  linear := by
    intro u hu
    obtain ⟨b, hb, left, right⟩ := sub u hu
    obtain ⟨p, v, eq⟩ := D.linear b hb
    exact ⟨p, v, fun z hz => eq z (Icc_subset_Icc left.1 right.2 hz)⟩

private theorem refine_move (D : Polyline f) (M : Move) :
    ∃ E : Polyline f, E.Safe [M] ∧ Within E.blocks D.blocks ∧
      ∀ t, OpenBlock D.blocks t → M.Regular (f t) → OpenBlock E.blocks t := by
  let pieces (b : ↥D.blocks) := (D.linear b.val b.property).oneMove M
  let parts (b : ↥D.blocks) := (pieces b).choose
  let s := D.blocks.attach.biUnion parts
  have incl (b : ↥D.blocks) {u : I × I} (hu : u ∈ parts b) : u ∈ s :=
    Finset.mem_biUnion.mpr ⟨b, Finset.mem_attach _ _, hu⟩
  have sub : Within s D.blocks := by
    intro u hu
    obtain ⟨b, _, h⟩ := Finset.mem_biUnion.mp hu
    obtain ⟨lo, hi, _⟩ := (pieces b).choose_spec.1 u h
    exact ⟨b.val, b.property, lo, hi⟩
  have cover (t : I) : ∃ u ∈ s, t ∈ Icc u.1 u.2 := by
    obtain ⟨b, hb, ht⟩ := D.cover t
    obtain ⟨u, hu, h⟩ := (pieces ⟨b, hb⟩).choose_spec.2.1 t ht
    exact ⟨u, incl ⟨b, hb⟩ hu, h⟩
  refine ⟨D.pull s sub cover, ?_, sub, ?_⟩
  · intro u hu
    obtain ⟨b, _, h⟩ := Finset.mem_biUnion.mp (show u ∈ s from hu)
    exact ⟨((pieces b).choose_spec.1 u h).2.2, trivial⟩
  · rintro t ⟨b, hb, ht⟩ reg
    obtain ⟨u, hu, h⟩ := (pieces ⟨b, hb⟩).choose_spec.2.2 t ht reg
    exact ⟨u, incl ⟨b, hb⟩ hu, h⟩

private theorem refine_word (D : Polyline f) (W : Word) :
    ∃ E : Polyline f, E.Safe W ∧ Within E.blocks D.blocks ∧
      ∀ t, OpenBlock D.blocks t → W.Regular (f t) → OpenBlock E.blocks t := by
  induction W generalizing f with
  | nil =>
    -- Discard empty reversed intervals, which a polyline is allowed to contain.
    let s := D.blocks.filter fun b => b.1 ≤ b.2
    have sub : Within s D.blocks := by
      intro b hb
      obtain ⟨h, le⟩ := Finset.mem_filter.mp hb
      exact ⟨b, h, left_mem_Icc.mpr le, right_mem_Icc.mpr le⟩
    have cover (t : I) : ∃ b ∈ s, t ∈ Icc b.1 b.2 := by
      obtain ⟨b, hb, ht⟩ := D.cover t
      exact ⟨b, Finset.mem_filter.mpr ⟨hb, ht.1.trans ht.2⟩, ht⟩
    refine ⟨D.pull s sub cover, fun _ _ => trivial, sub, ?_⟩
    rintro t ⟨b, hb, ht⟩ _
    exact ⟨b, Finset.mem_filter.mpr ⟨hb, (ht.1.trans ht.2).le⟩, ht⟩
  | cons M W ih =>
    obtain ⟨E, hs, sub, keep⟩ := D.refine_move M
    obtain ⟨F, hs', sub', keep'⟩ := ih (E.image [M] hs)
    let J := E.pull F.blocks sub' F.cover
    have first : J.Safe [M] := Within.safe sub' hs
    refine ⟨J, ?_, sub'.trans sub, ?_⟩
    · intro u hu
      exact ⟨(first u hu).1, hs' u hu⟩
    · intro t ht reg
      exact keep' t (keep t ht reg.1) reg.2

theorem refine_words (D : Polyline f) (ws : List Word) :
    ∃ E : Polyline f, (∀ W ∈ ws, E.Safe W) ∧
      (∀ u ∈ E.blocks, ∃ b ∈ D.blocks, u.1 ∈ Icc b.1 b.2 ∧ u.2 ∈ Icc b.1 b.2) ∧
      (∀ t : I, (∃ b ∈ D.blocks, t ∈ Ioo b.1 b.2) →
        (∀ W ∈ ws, W.Regular (f t)) → ∃ u ∈ E.blocks, t ∈ Ioo u.1 u.2) := by
  induction ws generalizing D with
  | nil =>
    obtain ⟨E, _, sub, keep⟩ := D.refine_word []
    exact ⟨E, by simp, sub, fun t ht _ => keep t ht trivial⟩
  | cons W ws ih =>
    obtain ⟨E, hs, sub, keep⟩ := D.refine_word W
    obtain ⟨F, hs', sub', keep'⟩ := ih E
    refine ⟨F, ?_, Within.trans sub' sub, ?_⟩
    · intro V hv
      rcases List.mem_cons.mp hv with rfl | h
      · exact Within.safe sub' hs
      · exact hs' V h
    · intro t ht reg
      exact keep' t (keep t ht (reg W (.head _))) (fun V h => reg V (.tail _ h))

end Polyline
end Db666.D2Geometry

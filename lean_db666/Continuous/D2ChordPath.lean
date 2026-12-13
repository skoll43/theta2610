import D2Facing

/-!
# D2-02. Orienting the extracted chord

The two facing ports are ordered by the labels of the cut arms.
Affine interpolation traverses the stored edge forwards or backwards
accordingly. Both orientations give the same embedded closed chord.
-/

open Set Topology
open scoped unitInterval

namespace Db666.D2Geometry

private theorem chord_between (a b t : I) :
    AffineMap.lineMap (a : ℝ) (b : ℝ) (t : ℝ) ∈ uIcc (a : ℝ) (b : ℝ) := by
  rw [← segment_eq_uIcc]
  exact lineMap_mem_segment ℝ _ _ t.2

noncomputable def chordTime (a b t : I) : I :=
  ⟨AffineMap.lineMap (a : ℝ) (b : ℝ) (t : ℝ),
    uIcc_subset_Icc a.2 b.2 (chord_between a b t)⟩

@[simp] theorem chordTime_zero (a b : I) : chordTime a b 0 = a :=
  Subtype.ext (AffineMap.lineMap_apply_zero (k := ℝ) _ _)

@[simp] theorem chordTime_one (a b : I) : chordTime a b 1 = b :=
  Subtype.ext (AffineMap.lineMap_apply_one (k := ℝ) _ _)

theorem chordTime_continuous (a b : I) : Continuous (chordTime a b) :=
  (AffineMap.lineMap_continuous.comp continuous_subtype_val).subtype_mk _

theorem chordTime_mem (a b t : I) : chordTime a b t ∈ uIcc a b :=
  mem_uIcc.mpr (mem_uIcc.mp (chord_between a b t))

theorem chordTime_range (a b : I) : range (chordTime a b) = uIcc a b :=
  Subset.antisymm (range_subset_iff.mpr (chordTime_mem a b))
    ((isPreconnected_range (chordTime_continuous a b)).ordConnected.uIcc_subset
      ⟨0, chordTime_zero a b⟩ ⟨1, chordTime_one a b⟩)

theorem chordTime_mono (a b : I) : StrictMono (chordTime a b) ↔ a < b := by
  constructor
  · intro increasing
    simpa using increasing (show (0 : I) < 1 from zero_lt_one)
  · intro ab s t st
    have pos : 0 < (b : ℝ) - a := sub_pos.mpr ab
    exact add_lt_add_left (mul_lt_mul_of_pos_right (show (s : ℝ) < t from st) pos) (a : ℝ)

theorem chordTime_anti (a b : I) : StrictAnti (chordTime a b) ↔ b < a := by
  constructor
  · intro decreasing
    simpa using decreasing (show (0 : I) < 1 from zero_lt_one)
  · intro ba s t st
    have neg : (b : ℝ) - a < 0 := sub_neg.mpr ba
    exact add_lt_add_left (mul_lt_mul_of_neg_right (show (s : ℝ) < t from st) neg) (a : ℝ)

theorem chordTime_injective {a b : I} (ne : a ≠ b) : Function.Injective (chordTime a b) := by
  rcases lt_or_gt_of_ne ne with h | h
  · exact ((chordTime_mono a b).mpr h).injective
  · exact ((chordTime_anti a b).mpr h).injective

theorem chordTime_interior {a b : I} (ne : a ≠ b) {t : I} (ht : t ∈ Ioo (0 : I) 1) :
    chordTime a b t ∈ Ioo (min a b) (max a b) := by
  rcases lt_or_gt_of_ne ne with h | h
  · have inc := (chordTime_mono a b).mpr h
    rw [min_eq_left h.le, max_eq_right h.le]
    exact ⟨(chordTime_zero a b).symm.trans_lt (inc ht.1), (inc ht.2).trans_eq (chordTime_one a b)⟩
  · have dec := (chordTime_anti a b).mpr h
    rw [min_eq_right h.le, max_eq_left h.le]
    exact ⟨(chordTime_one a b).symm.trans_lt (dec ht.2), (dec ht.1).trans_eq (chordTime_zero a b)⟩

variable {X : Type} [TopologicalSpace X] {g : I → X} {D : Set X} {a b : I}

/-- Reuse the embedding of the original subinterval. Compactness is
needed only for the map between parameter intervals. -/
theorem chordTime_proper (ct : Continuous g) (inj : Function.Injective g)
    (h : ProperChord g D (min a b) (max a b)) :
    ProperChord (g ∘ chordTime a b) D 0 1 := by
  have ne := min_lt_max.mp h.lt
  let lift (t : I) : Icc (min a b) (max a b) := ⟨chordTime a b t, chordTime_mem a b t⟩
  have cl : Continuous lift := (chordTime_continuous a b).subtype_mk _
  have il : Function.Injective lift := fun _ _ eq =>
    chordTime_injective ne (congrArg Subtype.val eq)
  have emb : IsEmbedding (g ∘ chordTime a b) :=
    h.embedding.comp (cl.isClosedEmbedding il).isEmbedding
  have span : (g ∘ chordTime a b) '' Icc (0 : I) 1 = g '' Icc (min a b) (max a b) := by
    rw [show Icc (0 : I) 1 = univ from Icc_bot_top, image_univ, range_comp, chordTime_range]
    rfl
  refine ⟨zero_lt_one, ?_, emb.comp IsEmbedding.subtypeVal, ?_, ?_, ?_,
    (isConnected_Icc zero_le_one).image _ (ct.comp (chordTime_continuous a b)).continuousOn⟩
  · simpa only [Function.comp_apply, chordTime_zero, chordTime_one] using inj.ne ne
  · rw [span]
    exact h.subset
  · rw [span, h.boundary, Function.comp_apply, Function.comp_apply, chordTime_zero, chordTime_one]
    rcases le_total a b with hab | hba
    · rw [min_eq_left hab, max_eq_right hab]
    · rw [min_eq_right hba, max_eq_left hba, pair_comm]
  · rintro _ ⟨t, ht, rfl⟩
    exact h.open_subset ⟨_, chordTime_interior ne ht, rfl⟩

theorem oriented_chord (ct : Continuous g) (inj : Function.Injective g)
    (h : ProperChord g D (min a b) (max a b)) :
    ∃ w : I → I, Continuous w ∧ w 0 = a ∧ w 1 = b ∧ range w = uIcc a b ∧
      (StrictMono w ↔ a < b) ∧ (StrictAnti w ↔ b < a) ∧ ProperChord (g ∘ w) D 0 1 :=
  ⟨chordTime a b, chordTime_continuous a b, chordTime_zero a b, chordTime_one a b,
    chordTime_range a b, chordTime_mono a b, chordTime_anti a b, chordTime_proper ct inj h⟩

end Db666.D2Geometry

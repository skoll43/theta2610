import R3ArcMatch

/-!
# Pulling a square window back to the three selected edges

The prescribed trace inside the closed square has a unique lift through
the corresponding original arc. Its parameter range is an interval,
possibly traversed backwards. The order of its ends identifies which
tail abuts each of the two template ports.
-/

open Set
open scoped unitInterval

namespace Db666.R3

open D2Geometry D2Plane SphereReduction Theta2610Encoder Template

variable {U : Drawing}

structure Window (A : Chart U) (t : Triple) (J : Plane ≃ₜ Plane) where
  lo : Strand → I
  hi : Strand → I
  left : ∀ i, 0 < lo i
  right : ∀ i, hi i < 1
  ordered : ∀ i, lo i < hi i
  central : ∀ i, J '' range (strand true i) = A.path (label t i) '' Icc (lo i) (hi i)
  inside : ∀ i s, A.path (label t i) s ∈ J '' Metric.closedBall 0 4 ↔ s ∈ Icc (lo i) (hi i)
  π : Strand → Bool ≃ Bool
  ends : ∀ i d, A.path (label t i) (if π i d then hi i else lo i) = J (Template.port (i,d))

/-- A simple subarc in a simple arc covers a closed interval of the
original clock. The homeomorphism onto the range supplies the lift and
the intermediate value theorem supplies every intermediate clock value. -/
theorem subarc_interval {f g : I → Plane} (cf : Continuous f) (fi : Function.Injective f)
    (cg : Continuous g) (gi : Function.Injective g) (sub : range g ⊆ range f) :
    ∃ (l h : I) (π : Bool ≃ Bool), l < h ∧ range g = f '' Icc l h ∧
      ∀ d : Bool, f (if π d then h else l) = g (if d then 1 else 0) := by
  let F := (cf.isClosedEmbedding fi).isEmbedding.toHomeomorph
  let G : I → ↥(range f) := fun t => ⟨g t, sub (mem_range_self t)⟩
  let k := F.symm ∘ G
  have ck : Continuous k := F.symm.continuous.comp (cg.subtype_mk _)
  have agree (u : I) : f (k u) = g u := congrArg Subtype.val (F.apply_symm_apply (G u))
  have ki : Function.Injective k := fun u v eq =>
    gi ((agree u).symm.trans ((congrArg f eq).trans (agree v)))
  have img : range g = f '' (k '' Icc 0 1) := by
    rw [show Icc (0 : I) 1 = univ from Icc_bot_top, image_univ, ← range_comp]
    exact congrArg range (funext agree).symm
  have on : ContinuousOn k (Icc 0 1) := ck.continuousOn
  rcases lt_or_gt_of_ne (ki.ne zero_ne_one) with lt | gt
  · have inc := ContinuousOn.strictMonoOn_of_injOn_Icc zero_le_one lt.le on ki.injOn
    rw [ContinuousOn.image_Icc_of_monotoneOn zero_le_one on inc.monotoneOn] at img
    refine ⟨k 0, k 1, Equiv.refl Bool, lt, img, ?_⟩
    rintro (_ | _)
    · exact agree 0
    · exact agree 1
  · have dec := ContinuousOn.strictAntiOn_of_injOn_Icc zero_le_one gt.le on ki.injOn
    rw [ContinuousOn.image_Icc_of_antitoneOn zero_le_one on dec.antitoneOn] at img
    refine ⟨k 1, k 0, Equiv.swap false true, gt, img, ?_⟩
    rintro (_ | _)
    · exact agree 0
    · exact agree 1

theorem window_of_traces (A : Chart U) {t : Triple} (J : Plane ≃ₜ Plane)
    (traces : ∀ (i : Strand) (z : Plane), z ∈ Metric.closedBall (0 : Plane) 4 →
      (J z ∈ range (A.path (label t i)) ↔ z ∈ range (strand true i)))
    (ends : ∀ e : Edge, ∀ s : I, s = 0 ∨ s = 1 →
      A.path e s ∉ J '' Metric.closedBall 0 4) : Nonempty (Window A t J) := by
  have sub (i : Strand) : range (J ∘ strand true i) ⊆ range (A.path (label t i)) := by
    rintro _ ⟨s, rfl⟩
    exact (traces i _ (Exterior.strand_mem true i s)).mpr (mem_range_self s)
  choose lo hi π ordered img ports using fun i =>
    subarc_interval (A.continuous _) (A.injective _)
      (J.continuous.comp (strand_continuous true i))
      (J.injective.comp (strand_injective true i)) (sub i)
  have central (i : Strand) :
      J '' range (strand true i) = A.path (label t i) '' Icc (lo i) (hi i) :=
    (range_comp J (strand true i)).symm.trans (img i)
  have inside (i : Strand) (s : I) :
      A.path (label t i) s ∈ J '' Metric.closedBall 0 4 ↔ s ∈ Icc (lo i) (hi i) := by
    constructor
    · rintro ⟨z, hz, eq⟩
      have mem := (traces i z hz).mp ⟨s, eq.symm⟩
      have hit : A.path (label t i) s ∈ J '' range (strand true i) := ⟨z, mem, eq⟩
      rw [central] at hit
      obtain ⟨v, hv, same⟩ := hit
      exact A.injective _ same ▸ hv
    · intro hs
      have hit : A.path (label t i) s ∈ J '' range (strand true i) :=
        (central i).symm ▸ mem_image_of_mem _ hs
      exact image_mono (range_subset_iff.mpr (Exterior.strand_mem true i)) hit
  refine ⟨⟨lo, hi, ?_, ?_, ordered, central, inside, π, ?_⟩⟩
  · intro i
    exact unitInterval.pos_iff_ne_zero.mpr fun eq => ends _ _ (.inl eq)
      ((inside i _).mpr (left_mem_Icc.mpr (ordered i).le))
  · intro i
    exact unitInterval.lt_one_iff_ne_one.mpr fun eq => ends _ _ (.inr eq)
      ((inside i _).mpr (right_mem_Icc.mpr (ordered i).le))
  · intro i d
    exact (ports i d).trans (congrArg J (Template.endpoints true i d))

end Db666.R3

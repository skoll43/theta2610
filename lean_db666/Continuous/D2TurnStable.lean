import D2TripodTurn

/-!
# Stability of the turn of a tripod

At each time record the numerator and denominator vectors of the three
secants. The product of the quotients is continuous at these data. By
compactness in both time and the interpolation parameter, one tolerance
keeps the segment from the original product to each perturbed product
away from zero. The endpoints of this homotopy stay at 1 and -1.
-/

open Set Filter Topology
open scoped unitInterval

namespace Db666.D2Geometry.Tripod

open D2Plane

noncomputable section

private abbrev Sample := Plane × Plane
private abbrev Samples := Sample × Sample × Sample

private def sample (f g : I → Plane) (t : I) : Sample :=
  (g t - f (unitInterval.symm t), f 0 - f 1)

private def samples (f g h : I → Plane) (t : I) : Samples :=
  (sample f g t, sample g h t, sample h f t)

private def ratio (p : Sample) : ℂ := planeZ p.1 / planeZ p.2

private def value (p : Samples) : ℂ := ratio p.1 * ratio p.2.1 * ratio p.2.2

private def interpolate (s : I) (x y : ℂ) : ℂ := x + ((s : ℝ) : ℂ) * (y - x)

variable {f g h f' g' h' : I → Plane}

private theorem sample_cont (cf : Continuous f) (cg : Continuous g) :
    Continuous (sample f g) :=
  (cg.sub (cf.comp unitInterval.continuous_symm)).prodMk continuous_const

private theorem ratio_cont {p : Sample} (hp : planeZ p.2 ≠ 0) : ContinuousAt ratio p :=
  (planeZ_continuous.comp continuous_fst).continuousAt.div
    (planeZ_continuous.comp continuous_snd).continuousAt hp

private theorem value_cont (a : Tripod f g h) (t : I) :
    ContinuousAt value (samples f g h t) := by
  let p := samples f g h t
  have ca : ContinuousAt (fun x : Samples => ratio x.1) p :=
    (ratio_cont (p := p.1) a.fg.start_ne).comp continuousAt_fst
  have cb : ContinuousAt (fun x : Samples => ratio x.2.1) p :=
    (ratio_cont (p := p.2.1) a.gh.start_ne).comp_of_eq continuousAt_snd.fst rfl
  have cc : ContinuousAt (fun x : Samples => ratio x.2.2) p :=
    (ratio_cont (p := p.2.2) a.hf.start_ne).comp_of_eq continuousAt_snd.snd rfl
  exact (ca.mul cb).mul cc

private theorem interpolate_cont {X : Type} [TopologicalSpace X] {s : X → I} {u v : X → ℂ}
    {x : X} (hs : ContinuousAt s x) (hu : ContinuousAt u x) (hv : ContinuousAt v x) :
    ContinuousAt (fun t => interpolate (s t) (u t) (v t)) x :=
  hu.add ((Complex.continuous_ofReal.continuousAt.comp
    (continuous_subtype_val.continuousAt.comp hs)).mul (hv.sub hu))

private theorem product_value (a : Tripod f g h) (t : I) :
    value (samples f g h t) = (a.product t).val := rfl

private theorem safe_perturbations (a : Tripod f g h) :
    ∀ᶠ d in 𝓝 (0 : Samples), ∀ z ∈ (univ : Set (I × I)),
      interpolate z.1 (a.product z.2).val (value (samples f g h z.2 + d)) ≠ 0 := by
  have cs : Continuous (samples f g h) := (sample_cont a.first a.second).prodMk
    ((sample_cont a.second a.third).prodMk (sample_cont a.third a.first))
  apply isCompact_univ.eventually_forall_of_forall_eventually
  intro z _
  let p : Samples × (I × I) → Samples := fun y => samples f g h y.2.2 + y.1
  have cp : Continuous p := (cs.comp continuous_snd.snd).add continuous_fst
  have cv : ContinuousAt (value ∘ p) (0, z) :=
    (value_cont a z.2).comp_of_eq cp.continuousAt (add_zero _)
  have cu := (a.product.continuous.subtype_val.comp
    (continuous_snd.snd : Continuous (fun y : Samples × (I × I) => y.2.2))).continuousAt
      (x := ((0 : Samples), z))
  apply (interpolate_cont continuousAt_snd.fst cu cv).eventually_ne
  change interpolate z.1 (a.product z.2).val (value (samples f g h z.2 + 0)) ≠ 0
  rw [add_zero, product_value a, interpolate, sub_self, mul_zero, add_zero]
  exact (a.product z.2).property

private theorem sample_close {δ : ℝ} (cf : ∀ t, dist (f' t) (f t) < δ / 2)
    (cg : ∀ t, dist (g' t) (g t) < δ / 2) (t : I) :
    dist (sample f' g' t) (sample f g t) < δ := by
  rw [Prod.dist_eq, max_lt_iff]
  exact ⟨(dist_sub_sub_le _ _ _ _).trans_lt ((add_lt_add (cg t) (cf _)).trans_eq
    (add_halves δ)), (dist_sub_sub_le _ _ _ _).trans_lt
      ((add_lt_add (cf 0) (cf 1)).trans_eq (add_halves δ))⟩

private theorem turn_of_segment (a : Tripod f g h) (b : Tripod f' g' h')
    (nz : ∀ s t, interpolate s (a.product t).val (b.product t).val ≠ 0) :
    b.turn = a.turn := by
  have hom : a.product.HomotopicRel b.product {0, 1} := by
    refine ⟨⟨⟨⟨fun z => ⟨interpolate z.1 (a.product z.2).val (b.product z.2).val,
      nz z.1 z.2⟩, ?_⟩, ?_, ?_⟩, ?_⟩⟩
    · apply Continuous.subtype_mk
      apply continuous_iff_continuousAt.mpr
      intro z
      exact interpolate_cont continuousAt_fst
        (a.product.continuous.subtype_val.comp continuous_snd).continuousAt
        (b.product.continuous.subtype_val.comp continuous_snd).continuousAt
    · intro t
      apply Subtype.ext
      change interpolate 0 (a.product t).val (b.product t).val = (a.product t).val
      simp [interpolate]
    · intro t
      apply Subtype.ext
      change interpolate 1 (a.product t).val (b.product t).val = (b.product t).val
      simp [interpolate]
    · intro s t ht
      apply Subtype.ext
      change interpolate s (a.product t).val (b.product t).val = (a.product t).val
      rcases ht with rfl | ht
      · simp [interpolate, a.product_start, b.product_start]
      obtain rfl : t = 1 := ht
      simp [interpolate, a.product_end, b.product_end]
  exact (congrArg Complex.im (Complex.isCoveringMap_exp.liftPath_apply_one_eq_of_homotopicRel
    hom 0 a.base b.base)).symm

/-- One uniform tolerance works for all nearby tripods, with no restrictions
on the motion of the common vertex or of the endpoints. -/
theorem turn_stable (a : Tripod f g h) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ {f' g' h' : I → Plane} (b : Tripod f' g' h'),
      (∀ t, dist (f' t) (f t) < ε) → (∀ t, dist (g' t) (g t) < ε) →
      (∀ t, dist (h' t) (h t) < ε) → b.turn = a.turn := by
  obtain ⟨δ, pos, safe⟩ := Metric.mem_nhds_iff.mp (safe_perturbations a)
  refine ⟨δ / 2, half_pos pos, ?_⟩
  intro f' g' h' b cf cg ch
  apply turn_of_segment a b
  intro s t
  have close : dist (samples f' g' h' t) (samples f g h t) < δ := by
    rw [Prod.dist_eq, max_lt_iff]
    refine ⟨sample_close cf cg t, ?_⟩
    rw [Prod.dist_eq, max_lt_iff]
    exact ⟨sample_close cg ch t, sample_close ch cf t⟩
  have mem : samples f' g' h' t - samples f g h t ∈ Metric.ball (0 : Samples) δ := by
    rwa [Metric.mem_ball, dist_zero_right, ← dist_eq_norm]
  have avoid := safe mem (s, t) (mem_univ _)
  dsimp only at avoid
  rwa [add_sub_cancel, product_value b] at avoid

end
end Db666.D2Geometry.Tripod

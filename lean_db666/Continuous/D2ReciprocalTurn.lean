import D2TripodBoundary

/-!
# Local orientation under complex inversion

For a tripod avoiding the origin the cyclic order at the root is
unchanged by z ↦ 1/z. We use a deformation of the normalized secants.
-/

open Set Filter Topology
open scoped unitInterval

namespace Db666.D2Geometry

open D2Plane
noncomputable section

def recipZ (p : Plane) : Plane := (((planeZ p)⁻¹).re, ((planeZ p)⁻¹).im)

namespace Tripod

variable {f g h : I → Plane}

private theorem nz_coord (nf : ∀ t, f t ≠ 0) (t : I) : planeZ (f t) ≠ 0 := by
  simpa using planeZ_sub_ne (nf t)

/-- Each arm contributes a loop that contracts by truncating the arm. -/
private def correction (f : I → Plane) (s t : I) : ℂ :=
  planeZ (f 0) * planeZ (f s) /
    (planeZ (f (s * t)) * planeZ (f (s * unitInterval.symm t)))

private theorem corr_ne (nf : ∀ t, f t ≠ 0) (s t : I) : correction f s t ≠ 0 :=
  div_ne_zero (mul_ne_zero (nz_coord nf _) (nz_coord nf _))
    (mul_ne_zero (nz_coord nf _) (nz_coord nf _))

private theorem corr_cont (cf : Continuous f) (nf : ∀ t, f t ≠ 0) :
    Continuous (fun x : I × I => correction f x.1 x.2) := by
  have c := planeZ_continuous.comp cf
  exact (continuous_const.mul (c.comp continuous_fst)).div
    ((c.comp (continuous_fst.mul continuous_snd)).mul
      (c.comp (continuous_fst.mul (unitInterval.continuous_symm.comp continuous_snd))))
    (fun _ => mul_ne_zero (nz_coord nf _) (nz_coord nf _))

private theorem corr_zero (nf : ∀ t, f t ≠ 0) (t : I) : correction f 0 t = 1 := by
  simp [correction, nz_coord nf]

private theorem corr_ends (nf : ∀ t, f t ≠ 0) (s t : I) (ht : t ∈ ({0,1} : Set I)) :
    correction f s t = 1 := by
  simp only [mem_insert_iff, mem_singleton_iff] at ht
  rcases ht with rfl | rfl <;> simp [correction, mul_comm, nz_coord nf]

private theorem inv_diff (x y : Plane) (nx : planeZ x ≠ 0) (ny : planeZ y ≠ 0) :
    planeZ (recipZ x - recipZ y) = -planeZ (x - y) / (planeZ x * planeZ y) := by
  change (planeZ x)⁻¹ - (planeZ y)⁻¹ = -(planeZ x - planeZ y) / _
  field_simp
  ring

private theorem recip_secant (nf : ∀ t, f t ≠ 0) (ng : ∀ t, g t ≠ 0) (t : I) :
    secant (recipZ ∘ f) (recipZ ∘ g) t = secant f g t *
      (planeZ (f 0) * planeZ (f 1) / (planeZ (g t) * planeZ (f (unitInterval.symm t)))) := by
  simp only [secant,Function.comp_apply,inv_diff _ _ (nz_coord ng _) (nz_coord nf _),
    inv_diff _ _ (nz_coord nf _) (nz_coord nf _)]
  simp only [div_eq_mul_inv, mul_inv, inv_neg, inv_inv]
  ring

private theorem recip_product (a : Tripod f g h) (nf : ∀ t, f t ≠ 0)
    (ng : ∀ t, g t ≠ 0) (nh : ∀ t, h t ≠ 0)
    (b : Tripod (recipZ ∘ f) (recipZ ∘ g) (recipZ ∘ h)) (t : I) :
    (b.product t).val = (a.product t).val * correction f 1 t *
      correction g 1 t * correction h 1 t := by
  simp only [product, ContinuousMap.coe_mk, recip_secant nf ng, recip_secant ng nh,
    recip_secant nh nf, correction, one_mul, div_eq_mul_inv, mul_inv]
  ring

theorem recip_turn (a : Tripod f g h) (nf : ∀ t, f t ≠ 0)
    (ng : ∀ t, g t ≠ 0) (nh : ∀ t, h t ≠ 0)
    (b : Tripod (recipZ ∘ f) (recipZ ∘ g) (recipZ ∘ h)) : b.turn = a.turn := by
  have hom : a.product.HomotopicRel b.product {0,1} := by
    refine ⟨⟨⟨⟨fun x => ⟨(a.product x.2).val * correction f x.1 x.2 *
        correction g x.1 x.2 * correction h x.1 x.2,
      mul_ne_zero (mul_ne_zero (mul_ne_zero (a.product x.2).property (corr_ne nf _ _))
        (corr_ne ng _ _)) (corr_ne nh _ _)⟩, ?_⟩, ?_, ?_⟩,?_⟩⟩
    · exact ((((continuous_subtype_val.comp (a.product.continuous.comp continuous_snd)).mul
        (corr_cont a.first nf)).mul (corr_cont a.second ng)).mul (corr_cont a.third nh)).subtype_mk _
    · intro t
      apply Subtype.ext
      simp [corr_zero nf,corr_zero ng,corr_zero nh]
    · intro t
      exact Subtype.ext (recip_product a nf ng nh b t).symm
    · intro s t ht
      apply Subtype.ext
      simp [corr_ends nf s t ht,corr_ends ng s t ht,corr_ends nh s t ht]
  exact congrArg Complex.im (Complex.isCoveringMap_exp.liftPath_apply_one_eq_of_homotopicRel
    hom 0 a.base b.base).symm

end Tripod

end
end Db666.D2Geometry

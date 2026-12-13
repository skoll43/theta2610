import D2FlipTurn

/-!
# Reflection of a plane chart

Reflection in the horizontal axis conjugates each normalized secant.
Conjugating the logarithm preserves its initial value zero and negates
the imaginary part at the other endpoint.
-/

open scoped unitInterval ComplexConjugate

namespace Db666.D2Geometry

open D2Plane

noncomputable def M : Plane ≃ₜ Plane where
  toFun p := (p.1, -p.2)
  invFun p := (p.1, -p.2)
  left_inv p := by simp
  right_inv p := by simp
  continuous_toFun := continuous_fst.prodMk continuous_snd.neg
  continuous_invFun := continuous_fst.prodMk continuous_snd.neg

theorem M_apply (p : Plane) : M p = (p.1, -p.2) := rfl

@[simp] theorem M_symm : M.symm = M := rfl

@[simp] theorem M_involutive (p : Plane) : M (M p) = p := M.symm_apply_apply p

variable {f g h : I → Plane}

theorem Fork.mirror (a : Fork f g) : Fork (M ∘ f) (M ∘ g) :=
  ⟨congrArg M a.1, fun i j eq => a.2 i j (M.injective eq)⟩

theorem Tripod.mirror (a : Tripod f g h) : Tripod (M ∘ f) (M ∘ g) (M ∘ h) :=
  ⟨M.continuous.comp a.first, M.continuous.comp a.second, M.continuous.comp a.third,
    a.fg.mirror, a.gh.mirror, a.hf.mirror⟩

private theorem mirror_diff (p q : Plane) :
    planeZ (M p - M q) = conj (planeZ (p - q)) := by
  apply Complex.ext
  · rfl
  · change -p.2 - -q.2 = -(p.2 - q.2)
    ring

theorem mirror_secant (f g : I → Plane) (t : I) :
    secant (M ∘ f) (M ∘ g) t = conj (secant f g t) := by
  simp only [secant, Function.comp_apply, mirror_diff, map_div₀]

theorem Tripod.mirror_product (a : Tripod f g h) (t : I) :
    (a.mirror.product t).val = conj (a.product t).val := by
  change secant (M ∘ f) (M ∘ g) t * secant (M ∘ g) (M ∘ h) t *
    secant (M ∘ h) (M ∘ f) t = conj (secant f g t * secant g h t * secant h f t)
  rw [mirror_secant, mirror_secant, mirror_secant, map_mul, map_mul]

@[simp] theorem Tripod.mirror_turn (a : Tripod f g h) : a.mirror.turn = -a.turn := by
  let E := Complex.isCoveringMap_exp
  let L := E.liftPath a.product 0 a.base
  have start : L 0 = 0 := ((E.eq_liftPath_iff a.base).mp rfl).2.2
  have lifted : conj ∘ L = ⇑(E.liftPath a.mirror.product 0 a.mirror.base) := by
    apply (E.eq_liftPath_iff a.mirror.base).mpr
    refine ⟨Complex.continuous_conj.comp L.continuous, funext fun t => Subtype.ext ?_,
      (congrArg conj start).trans (map_zero _)⟩
    change Complex.exp (conj (L t)) = (a.mirror.product t).val
    rw [Complex.exp_conj, a.mirror_product]
    exact congrArg conj (congrArg Subtype.val (congrFun (E.liftPath_lifts a.product 0 a.base) t))
  change (E.liftPath a.mirror.product 0 a.mirror.base 1).im = -(L 1).im
  rw [← lifted]
  exact Complex.conj_im _

end Db666.D2Geometry

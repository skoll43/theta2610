import D2PlaneZ
import D2Branch
import Mathlib.Topology.Homotopy.Lifting

/-!
# An orientation invariant of an embedded tripod

For an ordered pair of arms traverse the first backwards and the second
forwards, taking their difference at each time. Normalize by the initial
difference. Multiplying the three consecutive secants gives a path from
1 to -1, even if the root and all three endpoints move. The imaginary part
of the continuous logarithm starting at zero is therefore fixed at the end
of every deformation through tripods.
-/

open Set Filter Topology
open scoped unitInterval

namespace Db666.D2Geometry

open D2Plane

noncomputable section

variable {f g h : I → Plane}

theorem planeZ_continuous : Continuous planeZ := by
  have eq : planeZ = fun p : Plane => (p.1 : ℂ) + (p.2 : ℂ) * Complex.I :=
    funext fun p => (Complex.re_add_im (planeZ p)).symm
  rw [eq]
  fun_prop

theorem planeZ_sub_ne {p q : Plane} (ne : p ≠ q) : planeZ (p - q) ≠ 0 := by
  intro eq
  apply ne
  apply sub_eq_zero.mp
  exact Prod.ext (congrArg Complex.re eq) (congrArg Complex.im eq)

theorem Fork.start_ne (a : Fork f g) : planeZ (f 0 - f 1) ≠ 0 :=
  planeZ_sub_ne fun eq => one_ne_zero (a.2 1 0 (eq.symm.trans a.1)).1

theorem Fork.nonzero (a : Fork f g) (t : I) : secant f g t ≠ 0 := by
  refine div_ne_zero (planeZ_sub_ne ?_) a.start_ne
  intro eq
  obtain ⟨left,right⟩ := a.2 _ _ eq.symm
  rw [right,unitInterval.symm_zero] at left
  exact one_ne_zero left

theorem Fork.start (a : Fork f g) : secant f g 0 = 1 := by
  rw [secant,unitInterval.symm_zero,← a.1,div_self a.start_ne]

theorem Fork.finish (a : Fork f g) :
    secant f g 1 = -planeZ (g 0 - g 1) / planeZ (f 0 - f 1) := by
  rw [secant,unitInterval.symm_one]
  congr 1
  rw [a.1,← neg_sub (g 0) (g 1)]
  apply Complex.ext <;> rfl

theorem Fork.cont (a : Fork f g) (cf : Continuous f) (cg : Continuous g) :
    Continuous (secant f g) :=
  (planeZ_continuous.comp (cg.sub (cf.comp unitInterval.continuous_symm))).div
    continuous_const (fun _ => a.start_ne)

theorem secant_family {F G : I → I → Plane}
    (cf : Continuous (Function.uncurry F)) (cg : Continuous (Function.uncurry G))
    (h : ∀ s, Fork (F s) (G s)) :
    Continuous (fun x : I × I => secant (F x.1) (G x.1) x.2) := by
  have c₁ := cf.comp (continuous_fst.prodMk (unitInterval.continuous_symm.comp
    (continuous_snd : Continuous (Prod.snd : I × I → I))))
  have c₂ (i : I) := cf.comp ((continuous_fst : Continuous (Prod.fst : I × I → I)).prodMk
    (continuous_const (y := i)))
  exact (planeZ_continuous.comp (cg.sub c₁)).div
    (planeZ_continuous.comp ((c₂ 0).sub (c₂ 1))) (fun x => (h x.1).start_ne)

namespace Tripod

def product (a : Tripod f g h) : C(I, {z : ℂ // z ≠ 0}) :=
  ⟨fun t => ⟨secant f g t * secant g h t * secant h f t,
    mul_ne_zero (mul_ne_zero (a.fg.nonzero t) (a.gh.nonzero t)) (a.hf.nonzero t)⟩,
    (((a.fg.cont a.first a.second).mul (a.gh.cont a.second a.third)).mul
      (a.hf.cont a.third a.first)).subtype_mk _⟩

theorem product_start (a : Tripod f g h) : (a.product 0).val = 1 := by
  change secant f g 0 * secant g h 0 * secant h f 0 = 1
  simp [a.fg.start,a.gh.start,a.hf.start]

theorem product_end (a : Tripod f g h) : (a.product 1).val = -1 := by
  change secant f g 1 * secant g h 1 * secant h f 1 = -1
  rw [a.fg.finish,a.gh.finish,a.hf.finish]
  have x := a.fg.start_ne
  have y := a.gh.start_ne
  have z := a.hf.start_ne
  field_simp

theorem base (a : Tripod f g h) :
    a.product 0 = (⟨Complex.exp 0,Complex.exp_ne_zero 0⟩ : {z : ℂ // z ≠ 0}) :=
  Subtype.ext (a.product_start.trans Complex.exp_zero.symm)

def turn (a : Tripod f g h) : ℝ :=
  (Complex.isCoveringMap_exp.liftPath a.product 0 a.base 1).im

theorem turn_invariant {F G H : I → I → Plane}
    (cf : Continuous (Function.uncurry F)) (cg : Continuous (Function.uncurry G))
    (ch : Continuous (Function.uncurry H)) (a : ∀ s, Tripod (F s) (G s) (H s)) :
    (a 0).turn = (a 1).turn := by
  have hom : (a 0).product.HomotopicRel (a 1).product {0,1} := by
    refine ⟨⟨⟨⟨fun x => (a x.1).product x.2, ?_⟩, fun _ => rfl,fun _ => rfl⟩,?_⟩⟩
    · exact (((secant_family cf cg (fun s => (a s).fg)).mul
        (secant_family cg ch (fun s => (a s).gh))).mul
          (secant_family ch cf (fun s => (a s).hf))).subtype_mk _
    · intro s t ht
      change (a s).product t = (a 0).product t
      rcases ht with rfl | ht
      · exact Subtype.ext ((a s).product_start.trans (a 0).product_start.symm)
      obtain rfl : t = 1 := ht
      exact Subtype.ext ((a s).product_end.trans (a 0).product_end.symm)
  exact congrArg Complex.im (Complex.isCoveringMap_exp.liftPath_apply_one_eq_of_homotopicRel
    hom 0 (a 0).base (a 1).base)

end Tripod

end
end Db666.D2Geometry

import R3Residual
import R3Loop

/-!
# The triangle of a valid crossing triple is a simple closed curve

Read the sides in the order a, b, c, starting at the crossing of c and a.
The unique point of contact of any two original edges is already their
common corner. Other edges need not avoid the triangle for this result.
-/

open Set
open scoped unitInterval

namespace Db666.R3

open Theta2610Encoder D2Geometry D2Plane ContinuousCrossingOrder

variable {S : S2JordanSchoenfliesModel} [TopologicalSpace S.Point]
variable {T : TopologicalS2Thrackle S theta2610SimpleGraph}
variable {P : ParameterizedEdges T} (A : PlaneFamily P)
variable {e f x y : Edge}

noncomputable def sidePath (A : PlaneFamily P) (e x y : Edge) (hx : Cross e x) (hy : Cross e y) :
    I → Plane :=
  A.path e ∘ chordTime (P.crossingParameter e x hx) (P.crossingParameter e y hy)

theorem sidePath_continuous (hx : Cross e x) (hy : Cross e y) :
    Continuous (sidePath A e x y hx hy) :=
  (A.continuous e).comp (chordTime_continuous ..)

theorem sidePath_injective (hx : Cross e x) (hy : Cross e y) (xy : x ≠ y) :
    Function.Injective (sidePath A e x y hx hy) :=
  (A.injective e).comp (chordTime_injective (mt (P.crossingParameter_injective e x y hx hy) xy))

theorem sidePath_range (hx : Cross e x) (hy : Cross e y) :
    range (sidePath A e x y hx hy) = side A e x y hx hy := by
  rw [sidePath, range_comp, chordTime_range, side]

theorem sidePath_range_rev (hx : Cross e x) (hy : Cross e y) :
    range (sidePath A e x y hx hy) = side A e y x hy hx := by
  rw [sidePath_range, side, side, uIcc_comm]

theorem sidePath_join (hx : Cross e x) (ef : Cross e f) (fe : Cross f e) (hy : Cross f y) :
    sidePath A e x f hx ef 1 = sidePath A f e y fe hy 0 := by
  simp only [sidePath, Function.comp_apply, chordTime_one, chordTime_zero]
  exact A.crossing_center ef

theorem sidePath_only (ex : ExactArcs T) (hx : Cross e x) (ef : Cross e f)
    (fe : Cross f e) (hy : Cross f y) (xf : x ≠ f) (ey : e ≠ y)
    (u v : I) (eq : sidePath A e x f hx ef u = sidePath A f e y fe hy v) :
    u = 1 ∧ v = 0 := by
  have ne : e ≠ f := by
    rintro rfl
    exact Bool.false_ne_true ((theta2610SimpleGraph.mustCross_irrefl e).symm.trans ef)
  have same := A.path_eq.mp eq
  have left := ((P.kTime_iff ex ne _).mp ⟨_, same.symm⟩).trans (P.kTime_cross ne ef)
  have right := ((P.kTime_iff ex ne.symm _).mp ⟨_, same⟩).trans (P.kTime_cross ne.symm fe)
  exact ⟨chordTime_injective (mt (P.crossingParameter_injective e x f hx ef) xf)
      (left.trans (chordTime_one _ _).symm),
    chordTime_injective (mt (P.crossingParameter_injective f e y fe hy) ey)
      (right.trans (chordTime_zero _ _).symm)⟩

theorem triangle_jordan (ex : ExactArcs T) {t : Triple} (ok : t.Valid) :
    ∃ γ : ℝ → Plane, Continuous γ ∧ Function.Periodic γ 1 ∧
      InjOn γ (Ico 0 1) ∧ range γ = triangle A ok := by
  obtain ⟨ab, bc, hab, hac, hbc⟩ := ok
  have ac := ab.trans bc
  have hba := (theta2610SimpleGraph.mustCross_symm t.b t.a).trans hab
  have hca := (theta2610SimpleGraph.mustCross_symm t.c t.a).trans hac
  have hcb := (theta2610SimpleGraph.mustCross_symm t.c t.b).trans hbc
  obtain ⟨γ, ct, per, inj, img⟩ := triangle_loop
    (sidePath A t.a t.c t.b hac hab) (sidePath A t.b t.a t.c hba hbc)
    (sidePath A t.c t.b t.a hcb hca)
    (sidePath_continuous A hac hab) (sidePath_continuous A hba hbc)
    (sidePath_continuous A hcb hca)
    (sidePath_injective A hac hab bc.ne') (sidePath_injective A hba hbc ac.ne)
    (sidePath_injective A hcb hca ab.ne')
    (sidePath_join A hac hab hba hbc) (sidePath_join A hba hbc hcb hca)
    (sidePath_join A hcb hca hac hab)
    (sidePath_only A ex hac hab hba hbc bc.ne' ac.ne)
    (sidePath_only A ex hba hbc hcb hca ac.ne ab.ne')
    (sidePath_only A ex hcb hca hac hab ab.ne' bc.ne')
  refine ⟨γ, ct, per, inj, ?_⟩
  rw [img, sidePath_range_rev A hac hab, sidePath_range A hba hbc,
    sidePath_range_rev A hcb hca]
  rfl

end Db666.R3

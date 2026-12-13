import R3BoundaryMap
import R3Template
import D2ChordPath

/-!
# A parametrized triangle for each Reidemeister III diagram

Orient the three sides by visiting the rising, falling and horizontal
strands in that order. The boundary starts at the common point of the
horizontal and rising strands, just as for the corresponding graph edges.
-/

open Set
open scoped unitInterval

namespace Db666.R3.Template

open D2Plane D2Geometry

noncomputable section

def modelSide (b : Bool) (i j k : Strand) : I → Plane :=
  strand b i ∘ chordTime (time b i j) (time b i k)

theorem modelSide_continuous (b : Bool) (i j k : Strand) : Continuous (modelSide b i j k) :=
  (strand_continuous b i).comp (chordTime_continuous ..)

theorem modelSide_injective (b : Bool) {i j k : Strand} (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) :
    Function.Injective (modelSide b i j k) :=
  (strand_injective b i).comp (chordTime_injective (time_ne b ij ik jk))

theorem modelSide_join (b : Bool) {i j k : Strand} (ik : i ≠ k) :
    modelSide b i j k 1 = modelSide b k i j 0 := by
  simp only [modelSide,Function.comp_apply,chordTime_one,chordTime_zero]
  exact (crossing_iff b ik _ _).mpr ⟨rfl,time_symm b k i⟩

theorem modelSide_only (b : Bool) {i j k : Strand} (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k)
    (u v : I) (eq : modelSide b i j k u = modelSide b k i j v) : u = 1 ∧ v = 0 := by
  obtain ⟨left,right⟩ := (crossing_iff b ik _ _).mp eq
  exact ⟨chordTime_injective (time_ne b ij ik jk) (left.trans (chordTime_one ..).symm),
    chordTime_injective (time_ne b ik.symm jk.symm ij)
      ((right.trans (time_symm b i k)).trans (chordTime_zero ..).symm)⟩

def modelTriangle (b : Bool) : ThreeSides Plane where
  f := modelSide b .up .middle .down
  g := modelSide b .down .up .middle
  h := modelSide b .middle .down .up
  cf := modelSide_continuous ..
  cg := modelSide_continuous ..
  ch := modelSide_continuous ..
  fi := modelSide_injective b (by decide) (by decide) (by decide)
  gi := modelSide_injective b (by decide) (by decide) (by decide)
  hi := modelSide_injective b (by decide) (by decide) (by decide)
  fg := modelSide_join b (by decide)
  gh := modelSide_join b (by decide)
  hf := modelSide_join b (by decide)
  onlyFG := modelSide_only b (by decide) (by decide) (by decide)
  onlyGH := modelSide_only b (by decide) (by decide) (by decide)
  onlyHF := modelSide_only b (by decide) (by decide) (by decide)

theorem mem_modelSide (b : Bool) (i j k : Strand) (z : Plane) :
    z ∈ range (modelSide b i j k) ↔
      z.1 ∈ uIcc (meetX b i j) (meetX b i k) ∧ z.2 = height b i z.1 := by
  rw [modelSide,range_comp,chordTime_range,← abscissa_time b i j,← abscissa_time b i k]
  constructor
  · rintro ⟨u,hu,rfl⟩
    refine ⟨?_,rfl⟩
    change abscissa u ∈ _
    simp only [mem_uIcc,abscissa_strict.le_iff_le]
    exact mem_uIcc.mp hu
  · rintro ⟨hx,hy⟩
    have ca : Continuous abscissa := (continuous_const.mul continuous_subtype_val).sub continuous_const
    obtain ⟨u,hu,eq⟩ := intermediate_value_uIcc ca.continuousOn hx
    exact ⟨u,hu,Prod.ext eq ((congrArg (height b i) eq).trans hy.symm)⟩

private theorem diagonal (b : Bool) (x y : ℝ) :
    (x ∈ uIcc (phase b) 0 ∧ y = x) ∨ (x ∈ uIcc 0 (-phase b) ∧ y = -x) ↔
      |x| = phase b * y ∧ phase b * y ≤ 1 := by
  cases b <;> rcases le_total 0 x with h | h <;>
    simp only [phase, Bool.false_eq_true, ↓reduceIte, mem_uIcc, neg_neg,
      neg_one_mul,one_mul,abs_of_nonneg,abs_of_nonpos,h] <;> grind

private theorem horizontal (b : Bool) (x y : ℝ) :
    x ∈ uIcc (-phase b) (phase b) ∧ y = phase b * roof x ↔
      |x| ≤ 1 ∧ phase b * y = 1 := by
  have interval : x ∈ uIcc (-phase b) (phase b) ↔ |x| ≤ 1 := by
    cases b <;> simp only [phase,Bool.false_eq_true,↓reduceIte,neg_neg,mem_uIcc,abs_le] <;> grind
  rw [interval]
  apply and_congr_right
  intro h
  rw [central (h.trans (by norm_num)),mul_one]
  cases b <;> simp [phase,neg_eq_iff_eq_neg]

theorem mem_modelTriangle (b : Bool) (z : Plane) :
    z ∈ (modelTriangle b).carrier ↔
      (|z.1| = phase b * z.2 ∧ phase b * z.2 ≤ 1) ∨
      (|z.1| ≤ 1 ∧ phase b * z.2 = 1) := by
  simp only [ThreeSides.carrier,modelTriangle,mem_union,mem_modelSide,meetX,height]
  exact or_congr (diagonal b z.1 z.2) (horizontal b z.1 z.2)

end
end Db666.R3.Template

import R3OriginalSides
import R3ModelFace
import R3Local

/-!
# Placing the three complete sides of the template

The boundary map pairs the labelled sides and retains their chord
parameters. In a chart with a bounded empty face, its plane extension
identifies the two closed domains. This stops at the three corners:
it imposes no identification on the continuations of the arcs.
-/

open Set
open scoped unitInterval

namespace Db666.R3

open D2Plane D2Geometry SphereReduction Theta2610Encoder Template

variable {U : Drawing} {A : Chart U} {t : Triple} {ht : t.Valid}

structure Alignment (S : Square A ht) (b : Bool) where
  J : Plane ≃ₜ Plane
  up : ∀ u, J ((modelTriangle b).f u) = (originalTriangle A ht).f u
  down : ∀ u, J ((modelTriangle b).g u) = (originalTriangle A ht).g u
  middle : ∀ u, J ((modelTriangle b).h u) = (originalTriangle A ht).h u
  boundary : ∀ z, level b z = 0 ↔ J z ∈ triangle A ht
  inside : ∀ z, level b z < 0 ↔ ‖S.F (J z)‖ < 1

theorem Square.align (S : Square A ht) (sf : RelativeSchoenflies) (b : Bool) :
    Nonempty (Alignment S b) := by
  let M := modelTriangle b
  let T := originalTriangle A ht
  obtain ⟨e,f,g,h⟩ := M.matching T
  obtain ⟨J,mark⟩ := sf M.circle T.circle e
  have boundary (z : Plane) : level b z = 0 ↔ J z ∈ triangle A ht := by
    rw [level_rim, ← mem_modelTriangle, ← original_carrier]
    change z ∈ M.carrier ↔ J z ∈ T.carrier
    constructor
    · intro hz
      rw [show J z = (e ⟨z,hz⟩).val from mark ⟨z,hz⟩]
      exact (e ⟨z,hz⟩).property
    · intro hz
      obtain ⟨y,hy⟩ := e.surjective ⟨_,hz⟩
      have eq : J y = J z := (mark y).trans (congrArg Subtype.val hy)
      exact J.injective eq ▸ y.property
  refine ⟨⟨J,fun u => (mark ⟨_,M.mem_f u⟩).trans (f u),
    fun u => (mark ⟨_,M.mem_g u⟩).trans (g u),
    fun u => (mark ⟨_,M.mem_h u⟩).trans (h u),boundary,?_⟩⟩
  let H := S.F.symm.trans J.symm
  have rim (z : Plane) : level b (H z) = 0 ↔ ‖z‖ = 1 := by
    rw [boundary,← S.boundary]
    simp only [H,Homeomorph.trans_apply,Homeomorph.apply_symm_apply]
  intro z
  simpa only [H,Homeomorph.trans_apply,Homeomorph.symm_apply_apply] using
    level_inside H rim (S.F (J z))

namespace Alignment

variable {S : Square A ht} {b : Bool} (L : Alignment S b)

theorem empty_interior {z : Plane} (hz : |z.1| < phase b * z.2 ∧ phase b * z.2 < 1) :
    L.J z ∉ drawing A :=
  fun draw => ((L.inside _).mp ((level_neg b z).mpr hz)).not_ge (S.one_le draw)

theorem closed_face :
    L.J '' {z | level b z ≤ 0} ∩ drawing A = triangle A ht := by
  apply Subset.antisymm
  · rintro _ ⟨⟨z,hz,rfl⟩,draw⟩
    exact (L.boundary z).mp (le_antisymm hz (le_of_not_gt fun lt =>
      ((L.inside z).mp lt).not_ge (S.one_le draw)))
  · intro x hx
    refine ⟨⟨L.J.symm x,?_,L.J.apply_symm_apply x⟩,triangle_subset A ht hx⟩
    exact ((L.boundary _).mpr (by rwa [Homeomorph.apply_symm_apply])).le

theorem corner (i : Bool) :
    L.J (if i then (phase b,phase b) else (-phase b,phase b)) =
      (originalTriangle A ht).h (if i then 1 else 0) := by
  rw [← L.middle]
  apply congrArg L.J
  change _ = modelSide b .middle .down .up _
  cases i <;> simp only [modelSide,Function.comp_apply,Bool.false_eq_true,↓reduceIte,
    chordTime_zero,chordTime_one, strand,abscissa_time,Template.height,meetX]
  all_goals cases b <;> norm_num [roof,phase]

theorem origin : L.J 0 = (originalTriangle A ht).f 1 := by
  rw [← L.up]
  apply congrArg L.J
  change _ = modelSide b .up .middle .down 1
  simp only [modelSide, Function.comp_apply, chordTime_one, strand, abscissa_time, Template.height, meetX]
  rfl

end Alignment

theorem aligned_of_free (sf : RelativeSchoenflies) (pole : Oriented A)
    (ht : t.Valid) (free : Free (read A) t) :
    ∃ (B : Chart U) (N : Neighborhood B ht), Oriented B ∧ Matches (read A) (read B) ∧
      ∀ b, Nonempty (Alignment N.square b) := by
  obtain ⟨B,first,same,⟨N⟩⟩ := neighborhood_of_free sf pole ht free
  exact ⟨B,N,first,same,N.square.align sf⟩

end Db666.R3

import R3Extensions

/-!
# Gluing plane homeomorphisms on a finite closed cover

The pieces need not have disjoint interiors. Forward agreement gives a
continuous map on the source cover. Agreement of the inverses on the
image cover lets us construct its continuous inverse the same way.
-/

open Set

namespace Db666.R3

open D2Plane

private theorem paste_three (A B C : Set Plane)
    (a : IsClosed A) (b : IsClosed B) (c : IsClosed C)
    (cov : ∀ z, z ∈ A ∨ z ∈ B ∨ z ∈ C) (F G H : Plane ≃ₜ Plane)
    (ab : EqOn F G (A ∩ B)) (ac : EqOn F H (A ∩ C)) (bc : EqOn G H (B ∩ C)) :
    ∃ K : Plane → Plane, Continuous K ∧ EqOn K F A ∧ EqOn K G B ∧ EqOn K H C := by
  classical
  let K (z : Plane) := if z ∈ A then F z else if z ∈ B then G z else H z
  have ka : EqOn K F A := fun _ h => ite_eq_left h
  have kb : EqOn K G B := by
    intro z hz
    by_cases ha : z ∈ A
    · exact (ka ha).trans (ab ⟨ha,hz⟩)
    · simp only [K, ite_eq_right ha, ite_eq_left hz]
  have kc : EqOn K H C := by
    intro z hz
    by_cases ha : z ∈ A
    · exact (ka ha).trans (ac ⟨ha,hz⟩)
    by_cases hb : z ∈ B
    · exact (kb hb).trans (bc ⟨hb,hz⟩)
    · simp only [K, ite_eq_right ha, ite_eq_right hb]
  have ca : ContinuousOn K A := F.continuous.continuousOn.congr ka
  have cb : ContinuousOn K B := G.continuous.continuousOn.congr kb
  have cc : ContinuousOn K C := H.continuous.continuousOn.congr kc
  have whole : A ∪ (B ∪ C) = univ := eq_univ_of_forall cov
  refine ⟨K,continuousOn_univ.mp ?_,ka,kb,kc⟩
  rw [← whole]
  exact ca.union_of_isClosed (cb.union_of_isClosed cc b c) a (b.union c)

theorem glue_three (A B C : Set Plane) (a : IsClosed A) (b : IsClosed B) (c : IsClosed C)
    (cov : ∀ z, z ∈ A ∨ z ∈ B ∨ z ∈ C) (F G H : Plane ≃ₜ Plane)
    (cov' : ∀ z, z ∈ F '' A ∨ z ∈ G '' B ∨ z ∈ H '' C)
    (ab : EqOn F G (A ∩ B)) (ac : EqOn F H (A ∩ C)) (bc : EqOn G H (B ∩ C))
    (ab' : EqOn F.symm G.symm ((F '' A) ∩ (G '' B)))
    (ac' : EqOn F.symm H.symm ((F '' A) ∩ (H '' C)))
    (bc' : EqOn G.symm H.symm ((G '' B) ∩ (H '' C))) :
    ∃ K : Plane ≃ₜ Plane, EqOn K F A ∧ EqOn K G B ∧ EqOn K H C := by
  obtain ⟨K,ck,ka,kb,kc⟩ := paste_three A B C a b c cov F G H ab ac bc
  obtain ⟨L,cl,la,lb,lc⟩ := paste_three _ _ _ (F.isClosedMap _ a) (G.isClosedMap _ b)
    (H.isClosedMap _ c) cov' F.symm G.symm H.symm ab' ac' bc'
  have left : Function.LeftInverse L K := by
    intro z
    rcases cov z with h | h | h
    · rw [ka h, la (mem_image_of_mem _ h), F.symm_apply_apply]
    · rw [kb h, lb (mem_image_of_mem _ h), G.symm_apply_apply]
    · rw [kc h, lc (mem_image_of_mem _ h), H.symm_apply_apply]
  have onto : Function.Surjective K := by
    intro z
    rcases cov' z with ⟨x,h,rfl⟩ | ⟨x,h,rfl⟩ | ⟨x,h,rfl⟩
    · exact ⟨x,ka h⟩
    · exact ⟨x,kb h⟩
    · exact ⟨x,kc h⟩
  have right : Function.RightInverse L K := by
    intro z
    obtain ⟨x,rfl⟩ := onto z
    exact congrArg K (left x)
  exact ⟨⟨⟨K,L,left,right⟩,ck,cl⟩,ka,kb,kc⟩

theorem glue_two (A B : Set Plane) (a : IsClosed A) (b : IsClosed B)
    (cov : ∀ z, z ∈ A ∨ z ∈ B) (F G : Plane ≃ₜ Plane)
    (cov' : ∀ z, z ∈ F '' A ∨ z ∈ G '' B)
    (ab : EqOn F G (A ∩ B)) (ab' : EqOn F.symm G.symm ((F '' A) ∩ (G '' B))) :
    ∃ K : Plane ≃ₜ Plane, EqOn K F A ∧ EqOn K G B := by
  obtain ⟨K,ka,kb,_⟩ := glue_three A B ∅ a b isClosed_empty
    (fun z => (cov z).imp_right Or.inl) F G G (fun z => (cov' z).imp_right Or.inl)
    ab (by simp) (eqOn_refl _ _) ab' (by simp) (eqOn_refl _ _)
  exact ⟨K,ka,kb⟩

end Db666.R3

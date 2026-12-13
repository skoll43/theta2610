import R3WedgePatch
import R3Corners
import R3CornerChart

/-!
# A supported correction at an aligned corner

The local chart fixes the two positive rays. Restrict its support so
that every part of the triangle boundary in that support is on one of
those rays. The bounded side then remains the bounded side under the
global correction.
-/

open Set Filter Topology

namespace Db666.R3.Alignment

open D2Geometry D2Plane SphereReduction Template

variable {U : Drawing} {A : Chart U} {t : Triple} {ht : t.Valid} {S : Square A ht}

theorem inside_of_boundary_fixed {b : Bool} (L : Alignment S b) (F : Plane ≃ₜ Plane)
    (fix : ∀ z, level b z = 0 → F z = z) (z : Plane) :
    level b (F z) < 0 ↔ level b z < 0 := by
  have rim (x : Plane) : level b (F x) = 0 ↔ level b x = 0 := by
    constructor
    · intro h
      have same : F x = x := F.injective (fix (F x) h)
      rwa [same] at h
    · intro h
      rw [fix x h,h]
  let H := S.F.symm.trans (L.J.symm.trans F)
  have square (x : Plane) : level b (H x) = 0 ↔ ‖x‖ = 1 := by
    rw [Homeomorph.trans_apply,Homeomorph.trans_apply,rim,L.boundary,← S.boundary,
      L.J.apply_symm_apply,S.F.apply_symm_apply]
  rw [L.inside z]
  simpa only [H,Homeomorph.trans_apply,Homeomorph.symm_apply_apply] using
    level_inside H square (S.F (L.J z))

theorem corner_support (L : Alignment S true) (k : Strand) (V : Set Plane)
    (nb : V ∈ 𝓝 (cornerMap k 0)) (upper : UpperPatch) :
    ∃ F : Plane ≃ₜ Plane, (∀ z, z ∉ V → F z = z) ∧
      (∀ z, level true z = 0 → F z = z) ∧
      (∀ z, level true z ≤ 0 → level true (F z) ≤ 0) ∧
      ∀ᶠ z in 𝓝 (cornerMap k 0), ∀ i : Strand,
        L.J (F z) ∈ range (A.path (label t i)) ↔ OnLine i z := by
  let C := cornerMap k
  obtain ⟨H,h0,hor,vert,w,test⟩ := L.corner_chart k
  let D := C ⁻¹' V ∩ {x : Plane | level true (C x) = 0 → (wedge x).2 = 0}
  have near : D ∈ 𝓝 (0 : Plane) := by
    refine inter_mem (C.continuous.tendsto 0 nb) ?_
    filter_upwards [corner_level k] with x levelAt
    exact fun onRim => (wedge_base x).mpr (levelAt.2.mp onRim)
  obtain ⟨K,outside,axes,same⟩ := wedge_patch upper H h0 hor vert w D near
  have fixed (x : Plane) (h : level true (C x) = 0) : K x = x := by
    by_cases inside : x ∈ D
    · rcases x with ⟨a,b⟩
      rcases (wedge_base _).mp (inside.2 h) with ⟨ha,hb⟩ | ⟨ha,hb⟩
      · change b = 0 at hb
        subst b
        exact (axes a ha).1
      · change a = 0 at ha
        subst a
        exact (axes b hb).2
    exact outside x inside
  let F := C.symm.trans (K.trans C)
  have fix (z : Plane) (h : level true z = 0) : F z = z := by
    change C (K (C.symm z)) = z
    rw [fixed _ (by rwa [C.apply_symm_apply]), C.apply_symm_apply]
  refine ⟨F,?_,fix,?_,?_⟩
  · intro z hz
    have off : C.symm z ∉ D := fun h => hz (C.apply_symm_apply z ▸
      (show C (C.symm z) ∈ V from h.1))
    change C (K (C.symm z)) = z
    rw [outside _ off,C.apply_symm_apply]
  · intro z hz
    rcases hz.eq_or_lt with eq | lt
    · rw [fix z eq,eq]
    exact ((L.inside_of_boundary_fixed F fix z).mpr lt).le
  · have back : Tendsto C.symm (𝓝 (C 0)) (𝓝 0) := by
      simpa only [C.symm_apply_apply] using C.symm.continuous.tendsto (C 0)
    filter_upwards [back.eventually same,back.eventually test] with z eq hz i
    change L.J (C (K (C.symm z))) ∈ _ ↔ _
    rw [eq]
    simpa only [C,Homeomorph.apply_symm_apply] using hz i

end Db666.R3.Alignment

import SphereTransport

/-!
# Pulling back alternation from the concrete sphere

Transport the drawing and use the inverse homeomorphism in its plane
chart. This keeps the plane paths fixed. Preservation of crossing
parameters then identifies the marked arc systems and their crossing sets.
-/

namespace Db666.D2Geometry.SphereTransport

open D2Plane ContinuousCrossingOrder

variable {S : S2JordanSchoenfliesModel} [TopologicalSpace S.Point]
variable {G : SimpleGraphFin} {T : TopologicalS2Thrackle S G}
variable (P : ParameterizedEdges T) (ψ : S.Point ≃ₜ Sphere)
    (h : ExactArcs T) (charts : Charts P ψ) (A : PlaneFamily P)

noncomputable def family : PlaneFamily (Concrete.parameters (drawing P ψ h charts)) where
  ψ := ψ.symm.trans A.ψ
  path := A.path
  realize e t := by
    rw [Homeomorph.trans_apply, edgePath, ψ.symm_apply_apply, A.realize]

theorem family_mesh : (family P ψ h charts A).mesh = A.mesh := by
  funext e
  apply Finset.ext
  intro t
  simp only [PlaneFamily.mem_mesh, crossingParameter]

theorem family_crossings : (family P ψ h charts A).crossings = A.crossings := by
  unfold PlaneFamily.crossings
  simp only [crossingParameter]
  rfl

theorem family_system :
    (family P ψ h charts A).system (Concrete.exactArcs (drawing P ψ h charts)) =
      A.system h := by
  unfold PlaneFamily.system
  rw [ArcSystem.mk.injEq]
  exact ⟨rfl, family_mesh P ψ h charts A⟩

include ψ charts in
/-- A chart for both germs at each independent crossing implies
alternation in every plane family of the original parametrized drawing. -/
theorem alternating : A.Alternating h := by
  have alt := Concrete.alternating (family P ψ h charts A)
  unfold PlaneFamily.Alternating at alt
  rw [family_crossings, family_system] at alt
  exact alt

end Db666.D2Geometry.SphereTransport

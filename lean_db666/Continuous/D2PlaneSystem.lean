import D2ContinuousMesh
import D2SystemFans
import D2RadialCuts
import D2SphereChart

/-!
# The marked arc system associated to a continuous thrackle

The sphere chart, injective paths and the exactness of abstract arc
membership suffice here. Cyclic alternation is a separate local condition
at each crossing. It is stated in terms of the original continuous arcs.
-/
open Set Filter Topology
open scoped unitInterval

namespace Db666.D2Geometry

open D2Plane

open D2Incidence ContinuousCrossingOrder

variable {S : S2JordanSchoenfliesModel} {G : SimpleGraphFin}
variable [TopologicalSpace S.Point] {T : TopologicalS2Thrackle S G}
variable {P : ParameterizedEdges T}

theorem plane_family (P : ParameterizedEdges T) (ψ : S.Point ≃ₜ Sphere) :
    Nonempty (PlaneFamily P) := by
  obtain ⟨J,f,eq⟩ := sphere_chart P ψ
  exact ⟨⟨J,f,eq⟩⟩

namespace PlaneFamily

variable (A : PlaneFamily P) (exactArcs : ExactArcs T)

noncomputable def system (A : PlaneFamily P) (h : ExactArcs T) :
    ArcSystem (Fin G.numEdges) where
  f := A.path
  mesh := A.mesh
  zero _ := A.mem_mesh.mpr (.inl rfl)
  one _ := A.mem_mesh.mpr (.inr (.inl rfl))
  cont := A.continuous
  inj := A.injective
  hit ne eq := A.meet_mem h ne eq

def crossings : Set Plane :=
  {p | ∃ e d, ∃ hc : G.mustCross e d = true, A.path e (P.crossingParameter e d hc) = p}

include exactArcs

theorem crossing_node {p : Plane} (hp : p ∈ A.crossings) : (A.system exactArcs).Node p := by
  obtain ⟨e,d,hc,eq⟩ := hp
  exact ⟨e,_,A.crossing_mem hc,eq⟩

theorem crossings_finite : A.crossings.Finite :=
  (A.system exactArcs).nodes_finite.subset (fun _ => A.crossing_node exactArcs)

def Alternating (A : PlaneFamily P) (h : ExactArcs T) : Prop :=
  ∀ p ∈ A.crossings, (A.system h).Alternates p

end PlaneFamily
end Db666.D2Geometry

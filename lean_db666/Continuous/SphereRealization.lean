import SphereBridge
import D2FiniteCounterexample

/-!
# What a geometric realization of the abstract sphere data supplies

The base type S.Point has no prescribed topology. Pull back the sphere
topology along a point equivalence. A realization only concerns the
points, arcs and transverse contacts of S. It says nothing about the
graph, its dart permutation, the pole orders, or a truth assignment.
-/

open Set
open scoped unitInterval

namespace Db666.D2Geometry

open D2Plane D2Incidence ContinuousCrossingOrder

/-- The geometric part of the interface consumed by the prefix proof.
The interior test is needed only in the direction not supplied by S. -/
structure SphereRealization (S : S2JordanSchoenfliesModel) where
  point : S.Point ≃ Sphere
  arc : S.SimpleArc → Concrete.SimpleArc
  start : ∀ a, (arc a).path 0 = point (S.arcEndpoints a).1
  finish : ∀ a, (arc a).path 1 = point (S.arcEndpoints a).2
  member : ∀ a x, point x ∈ range (arc a).path ↔ S.arcMem a x
  inside : ∀ a x, (arc a).Interior (point x) → S.arcInterior a x
  axes : ∀ a b x, S.crossesTransverselyAt a b x →
    Concrete.Axes (arc a) (arc b) (point x) ∨ Concrete.Axes (arc b) (arc a) (point x)

namespace SphereRealization

noncomputable section

variable {S : S2JordanSchoenfliesModel} {G : SimpleGraphFin}
variable (R : SphereRealization S)

/-- Install a topology only locally for this realization. -/
abbrev topology : TopologicalSpace S.Point := TopologicalSpace.induced R.point inferInstance

def chart : letI := R.topology; S.Point ≃ₜ Sphere := by
  letI := R.topology
  exact {
    toEquiv := R.point
    continuous_toFun := continuous_induced_dom
    continuous_invFun := by
      apply continuous_induced_rng.mpr
      change Continuous (R.point ∘ R.point.symm)
      simpa using (continuous_id : Continuous (id : Sphere → Sphere)) }

variable (T : TopologicalS2Thrackle S G)

def parameters : letI := R.topology; ParameterizedEdges T := by
  letI := R.topology
  exact {
    edgePath e :=
      { toFun := R.chart.symm ∘ (R.arc (T.edgeArc e)).path
        continuous_toFun := R.chart.symm.continuous.comp (R.arc (T.edgeArc e)).continuous
        source' := by
          apply R.chart.injective
          rw [Function.comp_apply,Homeomorph.apply_symm_apply,R.start,T.edge_endpoints]
          rfl
        target' := by
          apply R.chart.injective
          rw [Function.comp_apply,Homeomorph.apply_symm_apply,R.finish,T.edge_endpoints]
          rfl }
    injective e := R.chart.symm.injective.comp (R.arc (T.edgeArc e)).injective
    range_eq e x := by
      rw [← R.member]
      exact ⟨fun ⟨t,eq⟩ => ⟨t,(R.chart.symm_apply_eq.mp eq)⟩,
        fun ⟨t,eq⟩ => ⟨t,R.chart.symm_apply_eq.mpr eq⟩⟩ }

theorem time (e : Fin G.numEdges) (t : I) :
    letI := R.topology
    R.point ((R.parameters T).edgePath e t) = (R.arc (T.edgeArc e)).path t :=
  R.point.apply_symm_apply _

include R in
theorem exact : ExactArcs T := by
  let _ := R.topology
  intro e x mem
  obtain ⟨t,rfl⟩ := ((R.parameters T).range_eq e x).mpr mem
  rcases (show (0 : I) ≤ t from bot_le).eq_or_lt with eq | lt
  · rw [← eq]; exact .inl ((R.parameters T).edgePath e).source
  rcases (show t ≤ (1 : I) from le_top).eq_or_lt with eq | gt
  · rw [eq]; exact .inr (.inl ((R.parameters T).edgePath e).target)
  exact .inr (.inr (R.inside _ _ ⟨t,⟨lt,gt⟩,(R.time T e t).symm⟩))

theorem arc_eq (e : Fin G.numEdges) :
    letI := R.topology
    SphereTransport.arc (R.parameters T) R.chart e = R.arc (T.edgeArc e) := by
  let _ := R.topology
  unfold SphereTransport.arc
  rw [Concrete.SimpleArc.mk.injEq]
  exact funext (R.time T e)

theorem charts : letI := R.topology; SphereTransport.Charts (R.parameters T) R.chart := by
  let _ := R.topology
  intro e d hc
  rw [R.arc_eq T e,R.arc_eq T d]
  exact R.axes _ _ _ ((R.parameters T).crossingParameter_spec e d hc)

def drawing : TopologicalS2Thrackle Concrete.model G :=
  letI := R.topology
  SphereTransport.drawing (R.parameters T) R.chart (R.exact T) (R.charts T)

theorem drawing_arc (e : Fin G.numEdges) : (R.drawing T).edgeArc e = R.arc (T.edgeArc e) :=
  R.arc_eq T e

def chain (H : EdgeChainRealization T) : EdgeChainRealization (R.drawing T) :=
  ⟨H.chain,H.chain_nonempty,H.chain_head,H.chain_last,H.chain_steps,H.chain_exhaustive⟩

theorem theta_prefix (U : TopologicalS2Thrackle S theta2610SimpleGraph) :
    letI := R.topology
    GeometricPrefix (R.parameters U) (R.exact U) :=
  letI := R.topology
  SphereTransport.prefix (R.parameters U) R.chart (R.exact U) (R.charts U)

end

end SphereRealization

/-- The concrete model realizes its own geometric interface. -/
noncomputable def Concrete.realization : SphereRealization Concrete.model where
  point := Equiv.refl _
  arc := id
  start _ := rfl
  finish _ := rfl
  member _ _ := Iff.rfl
  inside _ _ := id
  axes _ _ _ h := h.2.2

/-- The abstract axioms, even with an actual chain witness, do not
ensure a realization of the point carrier as a sphere. -/
theorem c5_no_realization : IsEmpty (SphereRealization c5S2Model) :=
  ⟨fun R => (c5_no_sphere_chart R.topology).false R.chart⟩

theorem insufficient_abstract_data :
    ¬ ∀ (S : S2JordanSchoenfliesModel) (G : SimpleGraphFin)
      (T : TopologicalS2Thrackle S G), EdgeChainRealization T → Nonempty (SphereRealization S) := by
  intro supply
  obtain ⟨R⟩ := supply c5S2Model c5SimpleGraph c5PentagramThrackle c5EdgeChainRealization
  exact c5_no_realization.false R

end Db666.D2Geometry

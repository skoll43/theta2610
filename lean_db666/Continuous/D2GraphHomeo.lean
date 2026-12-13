import D2Redraw

/-!
# The homeomorphism of the embedded graphs

The quotient of the disjoint union of the parameter intervals identifies
exactly equal points of the drawing. Both images are compact Hausdorff
realizations of that same quotient. The homeomorphism below acts on the
edge unions, with no assertion about an extension to the ambient sphere.
-/
open Set Filter Topology
open scoped unitInterval

namespace Db666.D2Geometry

open D2Plane

open ContinuousCrossingOrder

private theorem homeo_of_same_fibers {X Y Z : Type}
    [TopologicalSpace X] [CompactSpace X] [TopologicalSpace Y] [T2Space Y]
    [TopologicalSpace Z] [T2Space Z] {f : X → Y} {g : X → Z}
    (cf : Continuous f) (cg : Continuous g) (same : ∀ x y, f x = f y ↔ g x = g y) :
    ∃ J : range f ≃ₜ range g, ∀ x, J (rangeFactorization f x) = rangeFactorization g x := by
  let F : C(X, range f) := ⟨rangeFactorization f,cf.rangeFactorization⟩
  let G : C(X, range g) := ⟨rangeFactorization g,cg.rangeFactorization⟩
  have onto : Function.Surjective F := rangeFactorization_surjective
  have onto' : Function.Surjective G := rangeFactorization_surjective
  have quot : IsQuotientMap F :=
    F.continuous.isClosedMap.isQuotientMap F.continuous onto
  have factor : Function.FactorsThrough G F :=
    fun x y eq => Subtype.ext ((same x y).mp (congrArg Subtype.val eq))
  let H := quot.lift G factor
  have spec (x : X) : H (F x) = G x := ContinuousMap.congr_fun (quot.lift_comp G factor) x
  have bij : Function.Bijective H := by
    constructor
    · intro a b eq
      obtain ⟨x,rfl⟩ := onto a
      obtain ⟨y,rfl⟩ := onto b
      rw [spec,spec] at eq
      exact Subtype.ext ((same x y).mpr (congrArg Subtype.val eq))
    · intro z
      obtain ⟨x,rfl⟩ := onto' z
      exact ⟨F x,spec x⟩
  let _ := isCompact_iff_compactSpace.mp (isCompact_range cf)
  have c : Continuous (Equiv.ofBijective H bij) := H.continuous
  exact ⟨c.homeoOfEquivCompactToT2,spec⟩

variable {S : S2JordanSchoenfliesModel} {G : SimpleGraphFin}
variable [TopologicalSpace S.Point] {T : TopologicalS2Thrackle S G}
variable {P : ParameterizedEdges T}

noncomputable def edgePoint (P : ParameterizedEdges T) (x : Fin G.numEdges × I) : S.Point :=
  P.edgePath x.1 x.2

theorem Redraw.graph_homeo (R : Redraw P) :
    ∃ J : range (edgePoint P) ≃ₜ range (edgePoint R.edges),
      ∀ e t, J (rangeFactorization (edgePoint P) (e,t)) =
        rangeFactorization (edgePoint R.edges) (e,t) := by
  let _ := R.ψ.isEmbedding.t2Space
  have old : Continuous (edgePoint P) :=
    continuous_prod_of_discrete_left.mpr (fun e => (P.edgePath e).continuous)
  have new : Continuous (edgePoint R.edges) :=
    continuous_prod_of_discrete_left.mpr (fun e => (R.edges.edgePath e).continuous)
  obtain ⟨J,eq⟩ := homeo_of_same_fibers old new
    (fun x y => (R.draw_eq_iff x.1 y.1 x.2 y.2).symm)
  exact ⟨J,fun e t => eq (e,t)⟩

end Db666.D2Geometry

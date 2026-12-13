import D2SphereChart
import D2SimplePath
import D2Regularization

/-!
# A concrete sphere model for the thrackle input

Every arc comes with its parametrization. A Jordan curve is supplied by
a homeomorphism carrying it to the unit square boundary. This model does
not construct such a chart for an arbitrary Jordan embedding. Likewise,
the remaining incidence and rotation data are still part of the input.

Here `crossOdd` *means* endpoint-side parity. No count of intersections
of a path with a Jordan curve is used in this definition.
-/

open Set
open scoped unitInterval

namespace Db666.D2Geometry.Concrete

open D2Plane ContinuousCrossingOrder

structure SimpleArc where
  path : I → Sphere
  continuous : Continuous path
  injective : Function.Injective path

def SimpleArc.Interior (a : SimpleArc) (p : Sphere) : Prop :=
  ∃ t ∈ Ioo (0 : I) 1, a.path t = p

/-- One chart for both germs. Throughout an open square about the
crossing their images are exactly the two coordinate axes. -/
def Axes (a b : SimpleArc) (p : Sphere) : Prop :=
  ∃ φ : Sphere ≃ₜ Sphere, φ p = ((0 : Plane) : Sphere) ∧
    ∃ δ : ℝ, 0 < δ ∧ ∀ x y : ℝ, |x| < δ → |y| < δ →
      (φ.symm ((x, y) : Plane) ∈ range a.path ↔ y = 0) ∧
      (φ.symm ((x, y) : Plane) ∈ range b.path ↔ x = 0)

theorem Axes.irrefl (a : SimpleArc) (p : Sphere) : ¬ Axes a a p := by
  rintro ⟨φ, _, δ, pos, h⟩
  obtain ⟨hor, ver⟩ := h (δ / 2) 0
    (by rw [abs_of_pos (half_pos pos)]; exact half_lt_self pos)
    (by simpa using pos)
  exact (half_pos pos).ne' (ver.mp (hor.mpr rfl))

def Crosses (a b : SimpleArc) (p : Sphere) : Prop :=
  a.Interior p ∧ b.Interior p ∧ (Axes a b p ∨ Axes b a p)

abbrev JordanCurve := Sphere ≃ₜ Sphere

def curveMem (J : JordanCurve) (p : Sphere) : Prop :=
  J p ∈ ((↑) : Plane → Sphere) '' Metric.sphere (0 : Plane) 1

open scoped Classical in
noncomputable def sideOf (J : JordanCurve) (p : Sphere) : Bool :=
  decide (J p ∈ D2Plane.inner)

theorem sides_nonempty (J : JordanCurve) :
    (∃ p, ¬ curveMem J p ∧ sideOf J p = true) ∧
    (∃ q, ¬ curveMem J q ∧ sideOf J q = false) := by
  refine ⟨⟨J.symm ((0 : Plane) : Sphere), ?_, ?_⟩,
    ⟨J.symm OnePoint.infty, ?_, ?_⟩⟩
  · simp [curveMem]
  · simp [sideOf, D2Plane.inner]
  · simpa only [curveMem, Homeomorph.apply_symm_apply] using
      (OnePoint.infty_notMem_image_coe (s := Metric.sphere (0 : Plane) 1))
  · simp [sideOf, D2Plane.inner]

noncomputable abbrev model : S2JordanSchoenfliesModel where
  Point := Sphere
  SimpleArc := SimpleArc
  JordanCurve := JordanCurve
  arcMem a := (· ∈ range a.path)
  arcInterior := SimpleArc.Interior
  arcEndpoints a := (a.path 0, a.path 1)
  arc_endpoints_ne a := a.injective.ne zero_ne_one
  arc_endpoints_mem _ := ⟨mem_range_self _, mem_range_self _⟩
  arc_interior_subset := by
    rintro a _ ⟨t, _, rfl⟩
    exact mem_range_self _
  arc_interior_ne_endpoints := by
    rintro a _ ⟨t, ⟨l, r⟩, rfl⟩
    exact ⟨a.injective.ne l.ne', a.injective.ne r.ne⟩
  curveMem := curveMem
  sideOf := sideOf
  crossOdd p q J := sideOf J p != sideOf J q
  jordan_separation_parity _ _ _ _ _ := rfl
  schoenflies_two_disks_nonempty := sides_nonempty
  crossesTransverselyAt := Crosses
  transverse_symm _ _ _ := ⟨fun ⟨u, v, h⟩ => ⟨v, u, h.symm⟩,
    fun ⟨u, v, h⟩ => ⟨v, u, h.symm⟩⟩
  transverse_in_interior _ _ _ h := ⟨h.1, h.2.1⟩
  transverse_irrefl a p h := h.2.2.elim (Axes.irrefl a p) (Axes.irrefl a p)

variable {G : SimpleGraphFin} (T : TopologicalS2Thrackle model G)

/-- The parametrizations stored in the input arcs, with their prescribed
graph endpoints. -/
noncomputable def parameters : ParameterizedEdges T where
  edgePath e :=
    { toFun := (T.edgeArc e).path
      continuous_toFun := (T.edgeArc e).continuous
      source' := congrArg Prod.fst (T.edge_endpoints e)
      target' := congrArg Prod.snd (T.edge_endpoints e) }
  injective e := (T.edgeArc e).injective
  range_eq _ _ := Iff.rfl

theorem exactArcs : ExactArcs T := by
  rintro e _ ⟨t, rfl⟩
  rcases (show (0 : I) ≤ t from bot_le).eq_or_lt with rfl | h₀
  · exact .inl (parameters T |>.edgePath e).source
  rcases (show t ≤ (1 : I) from le_top).eq_or_lt with rfl | h₁
  · exact .inr (.inl (parameters T |>.edgePath e).target)
  exact .inr (.inr ⟨t, ⟨h₀, h₁⟩, rfl⟩)

/-- Polygonal redrawing from this input needs no additional ambient
identification or choice of edge parametrizations. -/
theorem polygonal :
    ∃ A : PlaneFamily (parameters T), ∀ ε : ℝ, 0 < ε →
      ∃ R : Redraw (parameters T), A.Represents (exactArcs T) R ε ∧
        ∃ D : PlanarDrawing R.edges, D.path = R.F ∧ D.ψ = Homeomorph.refl Sphere :=
  sphere_polygonal (parameters T) (Homeomorph.refl Sphere) (exactArcs T)

end Db666.D2Geometry.Concrete

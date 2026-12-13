import D2Planarization

/-!
# Subdivision of continuous plane arcs at their crossings

In a chart avoiding infinity on every edge, the endpoints and the
mandatory crossing parameters give a finite mesh. A closed subarc
between consecutive nodes cannot meet the interior of another one.
-/

open Set
open scoped unitInterval

namespace Db666.D2Geometry

open D2Plane D2Incidence ContinuousCrossingOrder

variable {S : S2JordanSchoenfliesModel} {G : SimpleGraphFin}
variable [TopologicalSpace S.Point] {T : TopologicalS2Thrackle S G}
variable {P : ParameterizedEdges T}

structure PlaneFamily (P : ParameterizedEdges T) where
  ψ : S.Point ≃ₜ Sphere
  path : Fin G.numEdges → I → Plane
  realize : ∀ e t, ψ (P.edgePath e t) = (path e t : Sphere)

namespace PlaneFamily

variable (A : PlaneFamily P) {e f : Fin G.numEdges} {a b u v t z : I}

theorem continuous (e : Fin G.numEdges) : Continuous (A.path e) :=
  OnePoint.isOpenEmbedding_coe.isEmbedding.continuous_iff.mpr
    ((A.ψ.continuous.comp (P.edgePath e).continuous).congr (A.realize e))

theorem path_eq {z t : I} : A.path e t = A.path f z ↔ P.edgePath e t = P.edgePath f z := by
  rw [← A.ψ.injective.eq_iff, A.realize, A.realize, OnePoint.coe_injective.eq_iff]

theorem injective (e : Fin G.numEdges) : Function.Injective (A.path e) :=
  fun _ _ eq => P.injective e (A.path_eq.mp eq)

noncomputable def mesh (_ : PlaneFamily P) (e : Fin G.numEdges) : Finset I :=
  insert 0 (insert 1 (Finset.univ.image fun f => if h : G.mustCross e f = true
    then P.crossingParameter e f h else 0))

theorem mem_mesh : t ∈ A.mesh e ↔ t = 0 ∨ t = 1 ∨
    ∃ f, ∃ h : G.mustCross e f = true, t = P.crossingParameter e f h := by
  rw [mesh, Finset.mem_insert, Finset.mem_insert, Finset.mem_image]
  constructor
  · rintro (zero | one | ⟨f, _, eq⟩)
    · exact .inl zero
    · exact .inr (.inl one)
    · split at eq
      · exact .inr (.inr ⟨f, ‹G.mustCross e f = true›, eq.symm⟩)
      · exact .inl eq.symm
  · rintro (zero | one | ⟨f, h, rfl⟩)
    · exact .inl zero
    · exact .inr (.inl one)
    · exact .inr (.inr ⟨f, Finset.mem_univ _, by simp [h]⟩)

theorem crossing_mem (hc : G.mustCross e f = true) :
    P.crossingParameter e f hc ∈ A.mesh e :=
  A.mem_mesh.mpr (.inr (.inr ⟨f, hc, rfl⟩))

theorem meet_mem (exactArcs : ExactArcs T) (ne : e ≠ f) (eq : A.path e t = A.path f z) :
    t ∈ A.mesh e := by
  have ends : Ends G e (G.endpoints e).1 (G.endpoints e).2 := .inl rfl
  obtain ⟨x, contact⟩ := contact_exists T ne.symm ends
  have meet := (contact.unique (P.edgePath e t)).mp
    ⟨(range_iff P exactArcs f _).mp ⟨z, (A.path_eq.mp eq).symm⟩,
     (range_iff P exactArcs e _).mp ⟨t, rfl⟩⟩
  by_cases first : Incident G f (G.endpoints e).1
  · exact A.mem_mesh.mpr (.inl (P.injective e
      (meet.trans ((contact.hub.mpr first).trans (P.edgePath e).source.symm))))
  by_cases last : Incident G f (G.endpoints e).2
  · exact A.mem_mesh.mpr (.inr (.inl (P.injective e
      (meet.trans ((contact.corner.mpr last).trans (P.edgePath e).target.symm)))))
  have cross := (S.transverse_symm _ _ _).mp (contact.crossing.mpr ⟨first, last⟩)
  cases hc : G.mustCross e f with
  | false =>
    exact (T.adj_no_interior_intersection e f x ne hc
      (S.transverse_in_interior _ _ _ cross)).elim
  | true =>
    have time := P.crossing_parameter_unique e f hc t _ (meet.symm ▸ cross)
      (P.crossingParameter_spec e f hc)
    exact A.mem_mesh.mpr (.inr (.inr ⟨f, hc, time⟩))

theorem interior_unique (exactArcs : ExactArcs T)
    (h : Consecutive (A.mesh e) a b) (k : Consecutive (A.mesh f) u v)
    (ht : t ∈ Ioo a b) (hz : z ∈ Icc u v) (eq : A.path e t = A.path f z) :
    e = f ∧ a = u ∧ b = v := by
  have same : e = f := by_contra fun ne => h.2.2.2 t (A.meet_mem exactArcs ne eq) ht
  subst f
  obtain rfl := A.injective e eq
  exact ⟨rfl, h.unique k ht hz⟩

end PlaneFamily
end Db666.D2Geometry

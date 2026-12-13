import R3Site
import R3PatchTimes

/-!
# Incidences of the replacement arcs

An encounter involving an exterior edge occurs at the same parameters
as in the original chart. A pair of template strands instead meets at
the prescribed interior time. These two facts control all incidences,
including contacts at vertices and the exclusion of triple crossings.
-/

open Set
open scoped unitInterval

namespace Db666.R3.Site

open D2Geometry D2Plane SphereReduction Theta2610Encoder Template Template.Exterior

variable {U : Drawing} {A : Chart U} {t : Triple} (W : Site t A)
variable {e f g : Edge} {s u : I} {p : Sphere}

private theorem labels_cross (ht : t.Valid) {i j : Strand} (ne : i ≠ j) :
    Cross (label t i) (label t j) := by
  obtain ⟨_, _, ab, ac, bc⟩ := ht
  have rev : ∀ {x y : Edge}, Cross x y → Cross y x :=
    fun {x y} h => (theta2610SimpleGraph.mustCross_symm y x).trans h
  cases i <;> cases j <;> first
    | exact (ne rfl).elim
    | exact ab
    | exact ac
    | exact bc
    | exact rev ab
    | exact rev ac
    | exact rev bc

theorem exists_meeting (h : Cross e f) :
    ∃ s ∈ Ioo (0 : I) 1, ∃ u ∈ Ioo (0 : I) 1, W.path e s = W.path f u := by
  by_cases out : t.Outside e ∨ t.Outside f
  · have rev := (theta2610SimpleGraph.mustCross_symm f e).trans h
    let P := Concrete.parameters U
    exact ⟨_, P.crossingParameter_interior _ _ h, _, P.crossingParameter_interior _ _ rev,
      (W.outside_iff out _ _).mpr (A.crossing_center h)⟩
  obtain ⟨i, rfl⟩ := (label_cases t e).resolve_left (mt Or.inl out)
  obtain ⟨j, rfl⟩ := (label_cases t f).resolve_left (mt Or.inr out)
  have ne : i ≠ j := fun eq => Patch.cross_ne h (congrArg (label t) eq)
  have inner := clock_interior (!W.b) i j
  exact ⟨_, W.tick_interior i inner, _, W.tick_interior j inner,
    (W.inside_iff ne _ _).mpr ⟨rfl, rfl⟩⟩

private theorem contact_cases (ht : t.Valid) (eq : W.path e s = W.path f u) :
    A.path e s = A.path f u ∨
      (Cross e f ∧ s ∈ Ioo (0 : I) 1 ∧ u ∈ Ioo (0 : I) 1) := by
  by_cases same : e = f
  · subst f
    exact .inl (congrArg (A.path e) (W.injective e eq))
  rcases label_cases t e with out | ⟨i, rfl⟩
  · exact .inl ((W.outside_iff (.inl out) _ _).mp eq)
  rcases label_cases t f with out | ⟨j, rfl⟩
  · exact .inl ((W.outside_iff (.inr out) _ _).mp eq)
  have ne : i ≠ j := fun h => same (congrArg (label t) h)
  obtain ⟨rfl, rfl⟩ := (W.inside_iff ne _ _).mp eq
  have inner := clock_interior (!W.b) i j
  exact .inr ⟨labels_cross ht ne, W.tick_interior i inner, W.tick_interior j inner⟩

theorem arc_ends (e : Edge) :
    ((W.arc e).path 0, (W.arc e).path 1) =
      (A.ψ (U.vertexPos (theta2610SimpleGraph.endpoints e).1),
       A.ψ (U.vertexPos (theta2610SimpleGraph.endpoints e).2)) := by
  let P := Concrete.parameters U
  exact Prod.ext
    ((congrArg ((↑) : Plane → Sphere) (W.start e)).trans
      ((A.realize e 0).symm.trans (congrArg A.ψ (P.edgePath e).source)))
    ((congrArg ((↑) : Plane → Sphere) (W.finish e)).trans
      ((A.realize e 1).symm.trans (congrArg A.ψ (P.edgePath e).target)))

theorem no_vertex (ht : t.Valid) (e : Edge) (v : Fin 17) :
    ¬ (W.arc e).Interior (A.ψ (U.vertexPos v)) := by
  rintro ⟨s, hs, h⟩
  have len : 0 < (D2ThetaRotation.rotation false v).length := by
    rw [D2ThetaRotation.rotation_length]
    split <;> decide
  have inc := (D2ThetaRotation.mem_rotation_iff false v _).mp (List.getElem_mem len)
  obtain ⟨f, u, term, vert⟩ : ∃ f : Edge, ∃ u : I, (u = 0 ∨ u = 1) ∧
      (U.edgeArc f).path u = U.vertexPos v := by
    let d := (D2ThetaRotation.rotation false v)[0]
    rcases inc with hv | hv
    · exact ⟨d, 0, .inl rfl, (congrArg Prod.fst (U.edge_endpoints d)).trans
        (congrArg U.vertexPos hv.symm)⟩
    · exact ⟨d, 1, .inr rfl, (congrArg Prod.snd (U.edge_endpoints d)).trans
        (congrArg U.vertexPos hv.symm)⟩
  have fixed : W.path f u = A.path f u :=
    term.elim (fun a => a.symm ▸ W.start f) (fun a => a.symm ▸ W.finish f)
  have meet : W.path e s = W.path f u := by
    rw [fixed]
    exact OnePoint.coe_injective (h.trans ((congrArg A.ψ vert.symm).trans (A.realize f u)))
  rcases W.contact_cases ht meet with old | ⟨_, _, inside⟩
  · exact U.edge_no_extra_vertex e v ⟨s, hs, (A.path_eq.mp old).trans vert⟩
  · exact term.elim inside.1.ne' inside.2.ne

theorem adjacent (ht : t.Valid) (ne : e ≠ f)
    (dep : theta2610SimpleGraph.mustCross e f = false) :
    ¬ ((W.arc e).Interior p ∧ (W.arc f).Interior p) := by
  rintro ⟨⟨s, hs, rfl⟩, ⟨u, hu, eq⟩⟩
  have meet : W.path e s = W.path f u := OnePoint.coe_injective eq.symm
  rcases W.contact_cases ht meet with old | ⟨hc, _⟩
  · exact U.adj_no_interior_intersection e f _ ne dep
      ⟨⟨s, hs, rfl⟩, ⟨u, hu, (A.path_eq.mp old).symm⟩⟩
  · exact Bool.false_ne_true (dep.symm.trans hc)

private theorem unique_time (h : Cross e f) {s' u' : I}
    (eq : W.path e s = W.path f u) (eq' : W.path e s' = W.path f u') : s = s' := by
  by_cases out : t.Outside e ∨ t.Outside f
  · exact (Patch.time_from_meet A h ((W.outside_iff out _ _).mp eq)).symm.trans
      (Patch.time_from_meet A h ((W.outside_iff out _ _).mp eq'))
  obtain ⟨i, rfl⟩ := (label_cases t e).resolve_left (mt Or.inl out)
  obtain ⟨j, rfl⟩ := (label_cases t f).resolve_left (mt Or.inr out)
  have ne : i ≠ j := fun a => Patch.cross_ne h (congrArg (label t) a)
  exact ((W.inside_iff ne _ _).mp eq).1.trans ((W.inside_iff ne _ _).mp eq').1.symm

theorem unique_point {q : Sphere} (h : Cross e f)
    (ep : (W.arc e).Interior p) (fp : (W.arc f).Interior p)
    (eq : (W.arc e).Interior q) (fq : (W.arc f).Interior q) : p = q := by
  obtain ⟨s, _, rfl⟩ := ep
  obtain ⟨u, _, a⟩ := fp
  obtain ⟨s', _, rfl⟩ := eq
  obtain ⟨u', _, b⟩ := fq
  exact congrArg (W.arc e).path
    (W.unique_time h (s := s) (u := u) (s' := s') (u' := u')
      (OnePoint.coe_injective a.symm) (OnePoint.coe_injective b.symm))

private theorem outside_triple (out : t.Outside e) (ef : e ≠ f) (eg : e ≠ g) (fg : f ≠ g)
    (ep : (W.arc e).Interior p) (fp : (W.arc f).Interior p)
    (gp : (W.arc g).Interior p) : False := by
  obtain ⟨s, hs, rfl⟩ := ep
  obtain ⟨u, hu, a⟩ := fp
  obtain ⟨v, hv, b⟩ := gp
  have transfer {d : Edge} {w : I} (meet : (W.arc d).path w = (W.arc e).path s) :
      (U.edgeArc d).path w = (U.edgeArc e).path s :=
    A.path_eq.mp ((W.outside_iff (e := d) (.inr out) w s).mp (OnePoint.coe_injective meet))
  exact U.no_triple_crossing e f g _ ef eg fg
    ⟨s, hs, rfl⟩ ⟨u, hu, transfer a⟩ ⟨v, hv, transfer b⟩

/-- With an exterior edge, three coincident visits would already be
coincident before replacement. With three interior edges, the template
itself excludes a common point. -/
theorem no_triple (ef : e ≠ f) (eg : e ≠ g) (fg : f ≠ g)
    (ep : (W.arc e).Interior p) (fp : (W.arc f).Interior p)
    (gp : (W.arc g).Interior p) : False := by
  rcases label_cases t e with out | ⟨i, rfl⟩
  · exact W.outside_triple out ef eg fg ep fp gp
  rcases label_cases t f with out | ⟨j, rfl⟩
  · exact W.outside_triple out ef.symm fg eg fp ep gp
  rcases label_cases t g with out | ⟨k, rfl⟩
  · exact W.outside_triple out eg.symm fg.symm ef gp ep fp
  obtain ⟨s, _, rfl⟩ := ep
  obtain ⟨u, _, a⟩ := fp
  obtain ⟨v, _, b⟩ := gp
  have first : W.path (label t i) s = W.path (label t j) u := OnePoint.coe_injective a.symm
  have second : W.path (label t i) s = W.path (label t k) v := OnePoint.coe_injective b.symm
  rw [W.path_label, W.path_label] at first second
  exact W.E.no_triple (!W.b) (i := i) (j := j) (k := k)
    (fun h => ef (congrArg (label t) h)) (fun h => eg (congrArg (label t) h))
    (fun h => fg (congrArg (label t) h)) first second

end Db666.R3.Site

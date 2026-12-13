import D2Planar
import D2Mesh

/-!
# Splitting the drawing at all crossings and bends

The planarization mesh and the blocks for the crossing frames have
different purposes. The mesh splits both intersecting edges at their
intersection. The frame construction needs the two full segments through
that point before the split.
-/

open Set Filter Topology
open scoped unitInterval

namespace Db666.D2Geometry

open D2Incidence D2Plane ContinuousCrossingOrder

variable {S : S2JordanSchoenfliesModel} {G : SimpleGraphFin}
variable [TopologicalSpace S.Point] {T : TopologicalS2Thrackle S G}
variable {P : ParameterizedEdges T} {c : Cut G}

namespace PlanarDrawing

variable (D : PlanarDrawing P)
variable {e f : Fin G.numEdges} {a b u v t z : I}

noncomputable def mesh (e : Fin G.numEdges) : Finset I :=
  insert 0 (insert 1 (((D.poly e).blocks.biUnion (fun b => {b.1,b.2})) ∪
    (Finset.univ.image (fun f => if h : G.mustCross e f = true
      then P.crossingParameter e f h else 0))))

theorem crossing_mem (hc : G.mustCross e f = true) :
    P.crossingParameter e f hc ∈ D.mesh e := by
  refine Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
    (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨f, Finset.mem_univ f, ?_⟩)))
  simp [hc]

theorem path_eq {z t : I} : D.path e t = D.path f z ↔ P.edgePath e t = P.edgePath f z := by
  rw [← D.ψ.injective.eq_iff, D.realize, D.realize, OnePoint.coe_injective.eq_iff]

/-- Every parameter where another edge meets this one is a mesh node. -/
theorem meet_mem (exactArcs : ExactArcs T) (ne : e ≠ f) (eq : D.path e t = D.path f z) :
    t ∈ D.mesh e := by
  have ends : Ends G e (G.endpoints e).1 (G.endpoints e).2 := .inl rfl
  obtain ⟨x,k⟩ := contact_exists T ne.symm ends
  have meet := (k.unique (P.edgePath e t)).mp
    ⟨(range_iff P exactArcs f _).mp ⟨z, (D.path_eq.mp eq).symm⟩,
     (range_iff P exactArcs e _).mp ⟨t,rfl⟩⟩
  by_cases head : Incident G f (G.endpoints e).1
  · have ht : t = 0 := P.injective e
      (meet.trans ((k.hub.mpr head).trans (P.edgePath e).source.symm))
    simp [ht, mesh]
  by_cases tail : Incident G f (G.endpoints e).2
  · have ht : t = 1 := P.injective e
      (meet.trans ((k.corner.mpr tail).trans (P.edgePath e).target.symm))
    simp [ht, mesh]
  have tr := (S.transverse_symm _ _ _).mp (k.crossing.mpr ⟨head,tail⟩)
  cases hc : G.mustCross e f with
  | false =>
    exact (T.adj_no_interior_intersection _ _ x ne hc (S.transverse_in_interior _ _ _ tr)).elim
  | true =>
    rw [P.crossing_parameter_unique e f hc t _ (meet.symm ▸ tr) (P.crossingParameter_spec _ _ hc)]
    exact D.crossing_mem hc

theorem mesh_piece (h : Consecutive (D.mesh e) a b) :
    LinearOn (D.path e) a b ∧ D.path e a ≠ D.path e b := by
  refine ⟨h.linear (D.poly e) ?_, fun eq => h.2.2.1.ne (P.injective e (D.path_eq.mp eq))⟩
  intro i hi
  have mem {t : I} (ht : t ∈ ({i.1,i.2} : Finset I)) : t ∈ D.mesh e :=
    Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
      (Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨i,hi,ht⟩)))
  exact ⟨mem (by simp),mem (by simp)⟩

theorem pieces_cover (e : Fin G.numEdges) (t : I) :
    ∃ a b, Consecutive (D.mesh e) a b ∧ t ∈ Icc a b ∧
      LinearOn (D.path e) a b ∧ D.path e a ≠ D.path e b := by
  obtain ⟨a,b,h,ht⟩ := mesh_cover (s := D.mesh e) (by simp [mesh]) (by simp [mesh]) t
  exact ⟨a,b,h,ht,D.mesh_piece h⟩

/-- Even a closed segment meeting the relative interior of a mesh segment
must be the very same segment of the same edge. -/
theorem interior_unique (exactArcs : ExactArcs T)
    (h : Consecutive (D.mesh e) a b) (k : Consecutive (D.mesh f) u v)
    (ht : t ∈ Ioo a b) (hz : z ∈ Icc u v) (eq : D.path e t = D.path f z) :
    e = f ∧ a = u ∧ b = v := by
  by_cases ne : e ≠ f
  · exact (h.2.2.2 t (D.meet_mem exactArcs ne eq) ht).elim
  obtain rfl := not_ne_iff.mp ne
  obtain rfl := P.injective e (D.path_eq.mp eq)
  exact ⟨rfl,h.unique k ht hz⟩

theorem meet_only_ends (exactArcs : ExactArcs T)
    (h : Consecutive (D.mesh e) a b) (k : Consecutive (D.mesh f) u v)
    (different : ¬ (e = f ∧ a = u ∧ b = v))
    (ht : t ∈ Icc a b) (hz : z ∈ Icc u v) (eq : D.path e t = D.path f z) :
    (t = a ∨ t = b) ∧ (z = u ∨ z = v) := by
  constructor
  · rcases ht.1.eq_or_lt with rfl | l
    · exact .inl rfl
    rcases ht.2.eq_or_lt with rfl | r
    · exact .inr rfl
    exact (different (D.interior_unique exactArcs h k ⟨l,r⟩ hz eq)).elim
  · rcases hz.1.eq_or_lt with rfl | l
    · exact .inl rfl
    rcases hz.2.eq_or_lt with rfl | r
    · exact .inr rfl
    obtain ⟨ef,au,bv⟩ := D.interior_unique exactArcs k h ⟨l,r⟩ ht eq.symm
    exact (different ⟨ef.symm,au.symm,bv.symm⟩).elim

/-- A finite planarization of the supplied polygonal drawing. This does
not require a straightening, a rotation test or crossing determinants. -/
theorem planarization (exactArcs : ExactArcs T) :
    ∃ nodes : Fin G.numEdges → Finset I,
      (∀ e f (hc : G.mustCross e f = true), P.crossingParameter e f hc ∈ nodes e) ∧
      (∀ e t, ∃ a b, Consecutive (nodes e) a b ∧ t ∈ Icc a b) ∧
      (∀ e a b, Consecutive (nodes e) a b →
        LinearOn (D.path e) a b ∧ D.path e a ≠ D.path e b) ∧
      ∀ e f a b u v t z, Consecutive (nodes e) a b → Consecutive (nodes f) u v →
        ¬ (e = f ∧ a = u ∧ b = v) → t ∈ Icc a b → z ∈ Icc u v →
        D.path e t = D.path f z → (t = a ∨ t = b) ∧ (z = u ∨ z = v) := by
  refine ⟨D.mesh, fun _ _ => D.crossing_mem, ?_, fun _ _ _ => D.mesh_piece,
    fun _ _ _ _ _ _ _ _ => D.meet_only_ends exactArcs⟩
  intro e t
  obtain ⟨a,b,h,ht,_⟩ := D.pieces_cover e t
  exact ⟨a,b,h,ht⟩

end PlanarDrawing
end Db666.D2Geometry

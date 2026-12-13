import Db666Verify.ContinuousTopologyBridge
import Db666Verify.D2Chord

/-!
# D2-01. Incidences on a two-edge cut

We work with the two endpoints and the open interior of every edge. The
abstract sphere interface guarantees containment in `arcMem` but does not
require every point of `arcMem` to be one of these points.
-/

namespace Db666.D2Incidence

variable {S : S2JordanSchoenfliesModel} {G : SimpleGraphFin}

def Incident (G : SimpleGraphFin) (e : Fin G.numEdges) (v : Fin G.numVerts) : Prop :=
  v = (G.endpoints e).1 ∨ v = (G.endpoints e).2

def OnEdge (T : TopologicalS2Thrackle S G) (e : Fin G.numEdges) (p : S.Point) : Prop :=
  p = T.vertexPos (G.endpoints e).1 ∨ p = T.vertexPos (G.endpoints e).2 ∨
    S.arcInterior (T.edgeArc e) p

theorem onEdge_mem {T : TopologicalS2Thrackle S G} {e : Fin G.numEdges} {p : S.Point}
    (h : OnEdge T e p) : S.arcMem (T.edgeArc e) p := by
  have he := S.arc_endpoints_mem (T.edgeArc e)
  rw [T.edge_endpoints e] at he
  rcases h with rfl | rfl | hi
  · exact he.1
  · exact he.2
  · exact S.arc_interior_subset _ _ hi

theorem vertex_on_edge (T : TopologicalS2Thrackle S G) (e : Fin G.numEdges)
    (v : Fin G.numVerts) : OnEdge T e (T.vertexPos v) ↔ Incident G e v := by
  constructor
  · rintro (h | h | h)
    · exact .inl (T.vertexPos_inj _ _ h)
    · exact .inr (T.vertexPos_inj _ _ h)
    · exact False.elim (T.edge_no_extra_vertex e v h)
  · rintro (rfl | rfl)
    · exact .inl rfl
    · exact .inr (.inl rfl)

private theorem onEdge_cases {T : TopologicalS2Thrackle S G} {e : Fin G.numEdges} {p : S.Point}
    (h : OnEdge T e p) :
    (∃ v, Incident G e v ∧ p = T.vertexPos v) ∨ S.arcInterior (T.edgeArc e) p := by
  rcases h with h | h | h
  · exact .inl ⟨_, .inl rfl, h⟩
  · exact .inl ⟨_, .inr rfl, h⟩
  · exact .inr h

private theorem adjacent_iff {e f : Fin G.numEdges} (hne : e ≠ f) :
    G.edgesAdj e f = true ↔ ∃ v, Incident G e v ∧ Incident G f v := by
  have hn : e.val ≠ f.val := fun h => hne (Fin.ext h)
  simp only [SimpleGraphFin.edgesAdj, Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne,
    beq_iff_eq]
  rw [and_iff_right hn]
  simp only [← Fin.ext_iff]
  constructor
  · rintro (((h | h) | h) | h)
    · exact ⟨_, .inl rfl, .inl h⟩
    · exact ⟨_, .inl rfl, .inr h⟩
    · exact ⟨_, .inr rfl, .inl h⟩
    · exact ⟨_, .inr rfl, .inr h⟩
  · rintro ⟨v, he, hf⟩
    grind [Incident]

theorem unique_shared_vertex {e f : Fin G.numEdges} {u v : Fin G.numVerts}
    (hne : e ≠ f) (heu : Incident G e u) (hfu : Incident G f u)
    (hev : Incident G e v) (hfv : Incident G f v) : v = u := by
  have := G.no_parallel e f hne
  grind [Incident]

/-- Distinct edges through the same vertex intersect precisely there. -/
theorem shared_intersection (T : TopologicalS2Thrackle S G)
    {e f : Fin G.numEdges} {u : Fin G.numVerts}
    (hne : e ≠ f) (he : Incident G e u) (hf : Incident G f u) (p : S.Point) :
    OnEdge T e p ∧ OnEdge T f p ↔ p = T.vertexPos u := by
  constructor
  · rintro ⟨hp, hq⟩
    rcases onEdge_cases hp with ⟨v, hev, rfl⟩ | hi
    · exact congrArg T.vertexPos
        (unique_shared_vertex hne he hf hev ((vertex_on_edge T f v).mp hq))
    rcases onEdge_cases hq with ⟨v, _, rfl⟩ | hj
    · exact False.elim (T.edge_no_extra_vertex e v hi)
    have hmc : G.mustCross e f = false := by
      rw [G.distinct_edges_adj_xor_mustCross hne, (adjacent_iff hne).mpr ⟨u, he, hf⟩]
      rfl
    exact False.elim (T.adj_no_interior_intersection e f p hne hmc ⟨hi, hj⟩)
  · rintro rfl
    exact ⟨(vertex_on_edge ..).mpr he, (vertex_on_edge ..).mpr hf⟩

/-- A pair of independent edges has no shared terminal point. Its unique
intersection is the proper transverse crossing from the drawing. -/
theorem independent_intersection (T : TopologicalS2Thrackle S G)
    {e f : Fin G.numEdges} (hmc : G.mustCross e f = true) :
    ∃ x, S.crossesTransverselyAt (T.edgeArc e) (T.edgeArc f) x ∧
      ∀ p, OnEdge T e p ∧ OnEdge T f p ↔ p = x := by
  obtain ⟨x, hx⟩ := T.disjoint_exists_transverse e f hmc
  have hi := S.transverse_in_interior _ _ _ hx
  have hne : e ≠ f := by
    rintro rfl
    exact S.transverse_irrefl _ _ hx
  have hnone : ¬ ∃ v, Incident G e v ∧ Incident G f v := by
    intro h
    rw [G.distinct_edges_adj_xor_mustCross hne, (adjacent_iff hne).mpr h] at hmc
    contradiction
  refine ⟨x, hx, fun p => ?_⟩
  constructor
  · rintro ⟨hp, hq⟩
    rcases onEdge_cases hp with ⟨v, h, rfl⟩ | h1
    · exact False.elim (hnone ⟨v, h, (vertex_on_edge ..).mp hq⟩)
    rcases onEdge_cases hq with ⟨v, _, rfl⟩ | h2
    · exact False.elim (T.edge_no_extra_vertex _ _ h1)
    exact T.disjoint_unique_intersection e f _ _ hmc h1 h2 hi.1 hi.2
  · rintro rfl
    exact ⟨.inr (.inr hi.1), .inr (.inr hi.2)⟩

/-- Unoriented endpoints, allowing either stored direction on a cut edge. -/
def Ends (G : SimpleGraphFin) (e : Fin G.numEdges) (u v : Fin G.numVerts) : Prop :=
  G.endpoints e = (u, v) ∨ G.endpoints e = (v, u)

theorem Ends.incident {e : Fin G.numEdges} {u v : Fin G.numVerts}
    (h : Ends G e u v) (w : Fin G.numVerts) : Incident G e w ↔ w = u ∨ w = v := by
  rcases h with h | h <;> simp [Incident, h, or_comm]

/-- The three possibilities for a single encounter. Both directions of
each characterization hold, including at a vertex of high degree. -/
structure Contact (T : TopologicalS2Thrackle S G) (f e : Fin G.numEdges)
    (u v : Fin G.numVerts) (x : S.Point) : Prop where
  unique : ∀ p, OnEdge T f p ∧ OnEdge T e p ↔ p = x
  hub : x = T.vertexPos u ↔ Incident G f u
  corner : x = T.vertexPos v ↔ Incident G f v
  crossing : S.crossesTransverselyAt (T.edgeArc f) (T.edgeArc e) x ↔
    ¬ Incident G f u ∧ ¬ Incident G f v

theorem contact_exists (T : TopologicalS2Thrackle S G)
    {f e : Fin G.numEdges} {u v : Fin G.numVerts} (hne : f ≠ e) (ends : Ends G e u v) :
    ∃ x, Contact T f e u v x := by
  obtain ⟨x, only⟩ : ∃ x, ∀ p, OnEdge T f p ∧ OnEdge T e p ↔ p = x := by
    cases ha : G.edgesAdj f e with
    | true =>
      obtain ⟨w, hf, he⟩ := (adjacent_iff hne).mp ha
      exact ⟨T.vertexPos w, shared_intersection T hne hf he⟩
    | false =>
      have hmc := G.distinct_edges_adj_xor_mustCross hne
      rw [ha] at hmc
      obtain ⟨x, _, h⟩ := independent_intersection T hmc
      exact ⟨x, h⟩
  have atVertex (w : Fin G.numVerts) (hw : Incident G e w) :
      x = T.vertexPos w ↔ Incident G f w := by
    rw [eq_comm, ← only, vertex_on_edge, vertex_on_edge, and_iff_left hw]
  have hu := atVertex u ((ends.incident _).mpr (.inl rfl))
  have hv := atVertex v ((ends.incident _).mpr (.inr rfl))
  refine ⟨x, only, hu, hv, ?_⟩
  constructor
  · intro h
    have hi := (S.transverse_in_interior _ _ _ h).1
    exact ⟨fun h' => T.edge_no_extra_vertex f u (hu.mpr h' ▸ hi),
      fun h' => T.edge_no_extra_vertex f v (hv.mpr h' ▸ hi)⟩
  · rintro ⟨h1, h2⟩
    have ha : G.edgesAdj f e ≠ true := by
      intro h
      obtain ⟨w, hwf, hwe⟩ := (adjacent_iff hne).mp h
      rcases (ends.incident w).mp hwe with rfl | rfl
      · exact h1 hwf
      · exact h2 hwf
    have hmc : G.mustCross f e = true := by
      rw [G.distinct_edges_adj_xor_mustCross hne]
      simp [ha]
    obtain ⟨p, hp⟩ := T.disjoint_exists_transverse f e hmc
    have hi := S.transverse_in_interior _ _ _ hp
    have heq := (only p).mp ⟨.inr (.inr hi.1), .inr (.inr hi.2)⟩
    exact heq ▸ hp

/-- The path is oriented v₁ → u → v₂, independently of stored directions. -/
structure Cut (G : SimpleGraphFin) where
  e1 : Fin G.numEdges
  e2 : Fin G.numEdges
  u : Fin G.numVerts
  v1 : Fin G.numVerts
  v2 : Fin G.numVerts
  distinct : e1 ≠ e2
  ends1 : Ends G e1 u v1
  ends2 : Ends G e2 u v2

/-- The cases of `chords[f]` in their Python branch order, after skipping
the two cut edges and all remaining edges incident to the hub. -/
def modeOf {n : Nat} (tail head v1 v2 : Fin n) : D2Chord.Mode :=
  if (tail = v1 ∧ head = v2) ∨ (tail = v2 ∧ head = v1) then
    .v1v2 (decide (tail = v1))
  else if tail = v1 ∨ head = v1 then
    if tail = v1 then .v1Tail else .v1Head
  else if tail = v2 ∨ head = v2 then
    if head = v2 then .v2Head else .v2Tail
  else .mid

namespace Cut

variable (c : Cut G) (T : TopologicalS2Thrackle S G)

def Residual (f : Fin G.numEdges) : Prop := f ≠ c.e1 ∧ f ≠ c.e2

def OnPath (p : S.Point) : Prop := OnEdge T c.e1 p ∨ OnEdge T c.e2 p

def External (p : S.Point) : Prop :=
  (∃ v, v ≠ c.u ∧ v ≠ c.v1 ∧ v ≠ c.v2 ∧ p = T.vertexPos v) ∨
  (∃ f g, c.Residual f ∧ c.Residual g ∧
    S.crossesTransverselyAt (T.edgeArc f) (T.edgeArc g) p)

theorem vertices_distinct : c.u ≠ c.v1 ∧ c.u ≠ c.v2 ∧ c.v1 ≠ c.v2 := by
  have h1 := G.no_loops c.e1
  have h2 := G.no_loops c.e2
  have h3 := G.no_parallel c.e1 c.e2 c.distinct
  rcases c.ends1 with e | e <;> rcases c.ends2 with f | f <;> simp [e, f] at * <;> grind

theorem path_intersection (p : S.Point) :
    OnEdge T c.e1 p ∧ OnEdge T c.e2 p ↔ p = T.vertexPos c.u :=
  shared_intersection T c.distinct ((c.ends1.incident _).mpr (.inl rfl))
    ((c.ends2.incident _).mpr (.inl rfl)) p

theorem vertex_on_path (v : Fin G.numVerts) :
    c.OnPath T (T.vertexPos v) ↔ v = c.u ∨ v = c.v1 ∨ v = c.v2 := by
  rw [OnPath, vertex_on_edge, vertex_on_edge, c.ends1.incident, c.ends2.incident]
  grind

/-- The forbidden set has a finite enumeration, also when it is empty. -/
theorem external_finite : ∃ xs : List S.Point, ∀ p, c.External T p ↔ p ∈ xs := by
  classical
  let allPoints := (List.finRange G.numVerts).map T.vertexPos ++
    (List.finRange T.numCrossVerts).map T.crossPos
  refine ⟨allPoints.filter (fun p => decide (c.External T p)), fun p => ?_⟩
  rw [List.mem_filter, decide_eq_true_eq]
  refine ⟨fun h => ⟨?_, h⟩, And.right⟩
  rcases h with ⟨v, _, _, _, rfl⟩ | ⟨f, g, _, _, hx⟩
  · exact List.mem_append_left _ (List.mem_map.mpr ⟨v, List.mem_finRange _, rfl⟩)
  · obtain ⟨x, hx⟩ := T.crossPos_surj _ _ _ hx
    exact List.mem_append_right _ (List.mem_map.mpr ⟨x, List.mem_finRange _, hx⟩)

theorem external_disjoint {p : S.Point} (hp : c.External T p) : ¬ c.OnPath T p := by
  rcases hp with ⟨v, hu, h1, h2, rfl⟩ | ⟨f, g, hf, hg, hx⟩
  · rw [vertex_on_path]
    grind
  have hne : f ≠ g := by
    rintro rfl
    exact S.transverse_irrefl _ _ hx
  have hi := S.transverse_in_interior _ _ _ hx
  have off (e : Fin G.numEdges) (he : f ≠ e) (he' : g ≠ e) : ¬ OnEdge T e p := by
    intro h
    rcases onEdge_cases h with ⟨v, _, rfl⟩ | h'
    · exact T.edge_no_extra_vertex f v hi.1
    · exact T.no_triple_crossing f g e p hne he he' hi.1 hi.2 h'
  exact fun h => h.elim (off _ hf.1 hg.1) (off _ hf.2 hg.2)

/-- Every residual edge has exactly one encounter with each arm. The two
coincide precisely at the hub. Away from the hub each arm contributes either
its outer endpoint or a proper crossing, independently of the other arm. -/
theorem encounters {f : Fin G.numEdges} (hf : c.Residual f) :
    ∃ x y, (∀ p, OnEdge T f p ∧ c.OnPath T p ↔ p = x ∨ p = y) ∧
      (x = y ↔ Incident G f c.u) ∧
      Contact T f c.e1 c.u c.v1 x ∧ Contact T f c.e2 c.u c.v2 y := by
  obtain ⟨x, hx⟩ := contact_exists T hf.1 c.ends1
  obtain ⟨y, hy⟩ := contact_exists T hf.2 c.ends2
  refine ⟨x, y, ?_, ?_, hx, hy⟩
  · intro p
    rw [OnPath, and_or_left, hx.unique, hy.unique]
  · constructor
    · rintro rfl
      exact hx.hub.mp ((c.path_intersection T x).mp
        ⟨((hx.unique x).mpr rfl).2, ((hy.unique x).mpr rfl).2⟩)
    · intro h
      exact (hx.hub.mpr h).trans (hy.hub.mpr h).symm

theorem hub_only {f : Fin G.numEdges} (hf : c.Residual f) (hu : Incident G f c.u)
    (p : S.Point) : OnEdge T f p ∧ c.OnPath T p ↔ p = T.vertexPos c.u := by
  obtain ⟨x, y, h, _, hx, hy⟩ := c.encounters T hf
  rw [h, hx.hub.mpr hu, hy.hub.mpr hu, or_self]

theorem two_contacts {f : Fin G.numEdges} (hf : c.Residual f) (hu : ¬ Incident G f c.u) :
    ∃ x y, x ≠ y ∧ (∀ p, OnEdge T f p ∧ c.OnPath T p ↔ p = x ∨ p = y) ∧
      (x = T.vertexPos c.v1 ↔ Incident G f c.v1) ∧
      (y = T.vertexPos c.v2 ↔ Incident G f c.v2) ∧
      (S.crossesTransverselyAt (T.edgeArc f) (T.edgeArc c.e1) x ↔ ¬ Incident G f c.v1) ∧
      (S.crossesTransverselyAt (T.edgeArc f) (T.edgeArc c.e2) y ↔ ¬ Incident G f c.v2) := by
  obtain ⟨x, y, h, heq, hx, hy⟩ := c.encounters T hf
  exact ⟨x, y, fun e => hu (heq.mp e), h, hx.corner, hy.corner,
    hx.crossing.trans (and_iff_right hu), hy.crossing.trans (and_iff_right hu)⟩

def mode (f : Fin G.numEdges) : D2Chord.Mode :=
  modeOf (G.endpoints f).1 (G.endpoints f).2 c.v1 c.v2

private theorem contact_at_endpoint {f e : Fin G.numEdges} {x : S.Point}
    {v w : Fin G.numVerts} (he : Ends G e c.u v) (hx : Contact T f e c.u v x)
    (hu : ¬ Incident G f c.u) (hw : Incident G f w) :
    x = T.vertexPos w ↔ w = v := by
  have hwu : w ≠ c.u := fun h => hu (h ▸ hw)
  rw [eq_comm, ← hx.unique, vertex_on_edge, vertex_on_edge, he.incident]
  exact (and_iff_right hw).trans (or_iff_right hwu)

/-- The mode determined by graph endpoints agrees with the one computed
from the two ranked encounters. Only the rank tests for the two ends of
`f` are needed, with no assumption on the order of the two intervals. -/
theorem mode_correct {f : Fin G.numEdges} {x y : S.Point}
    (hu : ¬ Incident G f c.u) (hx : Contact T f c.e1 c.u c.v1 x)
    (hy : Contact T f c.e2 c.u c.v2 y) (d : D2Chord.Cut)
    (xt : d.j1.pos = 0 ↔ x = T.vertexPos (G.endpoints f).1)
    (xh : d.j1.pos = d.last ↔ x = T.vertexPos (G.endpoints f).2)
    (yt : d.j2.pos = 0 ↔ y = T.vertexPos (G.endpoints f).1)
    (yh : d.j2.pos = d.last ↔ y = T.vertexPos (G.endpoints f).2) :
    d.mode = c.mode f := by
  have t1 := xt.trans (c.contact_at_endpoint T c.ends1 hx hu (.inl rfl))
  have h1 := xh.trans (c.contact_at_endpoint T c.ends1 hx hu (.inr rfl))
  have t2 := yt.trans (c.contact_at_endpoint T c.ends2 hy hu (.inl rfl))
  have h2 := yh.trans (c.contact_at_endpoint T c.ends2 hy hu (.inr rfl))
  have distinct := c.vertices_distinct.2.2
  have noLoop := G.no_loops f
  simp only [D2Chord.Cut.mode, t1, t2, h1, h2, mode, modeOf]
  grind

end Cut
end Db666.D2Incidence

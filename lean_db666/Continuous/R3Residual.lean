import R3Connected
import R3Gaps

/-!
# Reidemeister III. A single exterior component meets the drawing

The triangle consists of three closed sides. Each point on a chosen
edge outside its side can travel towards an original vertex and reach
the remaining fifteen edges. During this trip the other two sides cannot
intervene, since their unique contacts are endpoints of the removed side.
-/

open Set
open scoped unitInterval

namespace Db666.R3

open Theta2610Encoder D2Geometry D2Plane D2Incidence ContinuousCrossingOrder

variable {S : S2JordanSchoenfliesModel} [TopologicalSpace S.Point]
variable {T : TopologicalS2Thrackle S theta2610SimpleGraph}
variable {P : ParameterizedEdges T} (A : PlaneFamily P)
variable {sg : Edge → Edge → Bool} {hs : ∀ e x, Cross e x → sg e x = !(sg x e)}
variable {t : Triple} {e f x y : Edge}

private theorem reverse_cross {a b : Edge} (h : Cross a b) : Cross b a :=
  (theta2610SimpleGraph.mustCross_symm b a).trans h

noncomputable def triangle (A : PlaneFamily P) {t : Triple} (ok : t.Valid) : Set Plane :=
  side A t.a t.b t.c ok.2.2.1 ok.2.2.2.1 ∪
  side A t.b t.a t.c (reverse_cross ok.2.2.1) ok.2.2.2.2 ∪
  side A t.c t.a t.b (reverse_cross ok.2.2.2.1) (reverse_cross ok.2.2.2.2)

theorem remainder_avoids (ex : ExactArcs T) (ok : t.Valid)
    (free : Free (P.toCrossingPattern sg hs) t) :
    remainder A t ⊆ drawing A \ triangle A ok := by
  rintro z ⟨f, h, img⟩
  refine ⟨mem_iUnion.mpr ⟨f, img⟩, ?_⟩
  rintro ((a | b) | c)
  · exact disjoint_left.mp (side_disjoint A ex ok.2.2.1 ok.2.2.2.1 ok.2.1.ne free.1
      h.1 h.2.1 h.2.2) a img
  · exact disjoint_left.mp (side_disjoint A ex (reverse_cross ok.2.2.1) ok.2.2.2.2
      (ok.1.trans ok.2.1).ne free.2.1 h.2.1 h.1 h.2.2) b img
  · exact disjoint_left.mp (side_disjoint A ex (reverse_cross ok.2.2.2.1)
      (reverse_cross ok.2.2.2.2) ok.1.ne free.2.2 h.2.2 h.1 h.2.1) c img

private theorem tail_to_end {i a b : I} (out : i ∉ uIcc a b) :
    ∃ j : I, (j = 0 ∨ j = 1) ∧ ∀ r ∈ uIcc i j, r ∉ uIcc a b := by
  by_cases left : i < a ⊓ b
  · refine ⟨0, .inl rfl, ?_⟩
    rw [uIcc_of_ge unitInterval.nonneg']
    exact fun _ h m => left.not_ge (m.1.trans h.2)
  · have right := not_le.mp (show ¬i ≤ a ⊔ b from fun h => out ⟨not_lt.mp left, h⟩)
    refine ⟨1, .inr rfl, ?_⟩
    rw [uIcc_of_le unitInterval.le_one']
    exact fun _ h m => right.not_ge (h.1.trans m.2)

private theorem contact_parameter (ex : ExactArcs T) (h : Cross e x) {i : I}
    (m : A.path e i ∈ range (A.path x)) : i = P.crossingParameter e x h := by
  have ne : e ≠ x := by
    rintro rfl
    exact Bool.noConfusion ((theta2610SimpleGraph.mustCross_irrefl e).symm.trans h)
  obtain ⟨j, eq⟩ := m
  exact ((P.kTime_iff ex ne i).mp ⟨j, A.path_eq.mp eq⟩).trans (P.kTime_cross ne h)

private theorem tail_join (ex : ExactArcs T) (ok : t.Valid) (hx : Cross e x) (hy : Cross e y)
    (rest : ∀ d : Edge, d ≠ e → d ≠ x → d ≠ y → t.Outside d)
    (keep : side A e x y hx hy ⊆ triangle A ok)
    (cover : triangle A ok ⊆ side A e x y hx hy ∪ range (A.path x) ∪ range (A.path y))
    {i : I} (off : A.path e i ∉ triangle A ok) :
    ∃ z ∈ remainder A t, JoinedIn (drawing A \ triangle A ok) (A.path e i) z := by
  have out : i ∉ uIcc (P.crossingParameter e x hx) (P.crossingParameter e y hy) :=
    fun h => off (keep ⟨i, h, rfl⟩)
  obtain ⟨j, endpt, avoid⟩ := tail_to_end out
  refine ⟨_, endpoint_in_remainder A hx hy rest endpt, along_edge A e i j ?_⟩
  intro r hr
  refine ⟨mem_iUnion.mpr ⟨e, r, rfl⟩, fun inTri => avoid r hr ?_⟩
  rcases cover inTri with (⟨s, hs, eq⟩ | mx) | my
  · exact A.injective e eq ▸ hs
  · rw [contact_parameter A ex hx mx]
    exact left_mem_uIcc
  · rw [contact_parameter A ex hy my]
    exact right_mem_uIcc

/-- Each of the six tails admits a path to a residual edge inside the
drawing with all three closed sides removed. -/
theorem join_remainder (ex : ExactArcs T) (ok : t.Valid) {z : Plane}
    (mem : z ∈ drawing A \ triangle A ok) :
    ∃ w ∈ remainder A t, JoinedIn (drawing A \ triangle A ok) z w := by
  obtain ⟨draw, off⟩ := mem
  obtain ⟨e, i, rfl⟩ := mem_iUnion.mp draw
  by_cases ea : e = t.a
  · subst e
    refine tail_join A ex ok ok.2.2.1 ok.2.2.2.1 (fun _ a b c => ⟨a,b,c⟩)
      (fun _ h => .inl (.inl h)) ?_ off
    rintro _ ((a | b) | c)
    · exact .inl (.inl a)
    · exact .inl (.inr (image_subset_range _ _ b))
    · exact .inr (image_subset_range _ _ c)
  by_cases eb : e = t.b
  · subst e
    refine tail_join A ex ok (reverse_cross ok.2.2.1) ok.2.2.2.2 (fun _ b a c => ⟨a,b,c⟩)
      (fun _ h => .inl (.inr h)) ?_ off
    rintro _ ((a | b) | c)
    · exact .inl (.inr (image_subset_range _ _ a))
    · exact .inl (.inl b)
    · exact .inr (image_subset_range _ _ c)
  by_cases ec : e = t.c
  · subst e
    refine tail_join A ex ok (reverse_cross ok.2.2.2.1) (reverse_cross ok.2.2.2.2)
      (fun _ c a b => ⟨a,b,c⟩) (fun _ h => .inr h) ?_ off
    rintro _ ((a | b) | c)
    · exact .inl (.inr (image_subset_range _ _ a))
    · exact .inr (image_subset_range _ _ b)
    · exact .inl (.inl c)
  exact ⟨_, remainder_mem A (t := t) ⟨ea,eb,ec⟩ i, JoinedIn.refl ⟨draw, off⟩⟩

theorem residual_pathConnected (ex : ExactArcs T) (ok : t.Valid)
    (free : Free (P.toCrossingPattern sg hs) t) : IsPathConnected (drawing A \ triangle A ok) := by
  have connected := remainder_connected A t
  have subset := remainder_avoids A ex ok free
  refine isPathConnected_iff.mpr ⟨connected.nonempty.mono subset, ?_⟩
  intro u hu v hv
  obtain ⟨w, hw, uw⟩ := join_remainder A ex ok hu
  obtain ⟨z, hz, vz⟩ := join_remainder A ex ok hv
  exact (uw.trans ((connected.joinedIn w hw z hz).mono subset)).trans vz.symm

theorem residual_connected (ex : ExactArcs T) (ok : t.Valid)
    (free : Free (P.toCrossingPattern sg hs) t) : IsConnected (drawing A \ triangle A ok) :=
  (residual_pathConnected A ex ok free).isConnected

theorem residual_component (ex : ExactArcs T) (ok : t.Valid)
    (free : Free (P.toCrossingPattern sg hs) t) {u : Plane}
    (hu : u ∈ drawing A \ triangle A ok) :
    drawing A \ triangle A ok ⊆ connectedComponentIn (triangle A ok)ᶜ u :=
  (residual_connected A ex ok free).isPreconnected.subset_connectedComponentIn hu
    (sdiff_subset_compl _ _)

theorem residual_component_eq (ex : ExactArcs T) (ok : t.Valid)
    (free : Free (P.toCrossingPattern sg hs) t) {u v : Plane}
    (hu : u ∈ drawing A \ triangle A ok) (hv : v ∈ drawing A \ triangle A ok) :
    connectedComponentIn (triangle A ok)ᶜ u = connectedComponentIn (triangle A ok)ᶜ v :=
  connectedComponentIn_eq (residual_component A ex ok free hu hv)

/-- Exactly one component of the complement of the three sides meets
the drawing. The claim does not presuppose that this component is bounded
or unbounded in the chosen plane chart. -/
theorem unique_component_meeting (ex : ExactArcs T) (ok : t.Valid)
    (free : Free (P.toCrossingPattern sg hs) t) :
    ∃! U : Set Plane, (∃ u, U = connectedComponentIn (triangle A ok)ᶜ u) ∧
      (drawing A ∩ U).Nonempty := by
  obtain ⟨u, hu⟩ := (residual_connected A ex ok free).nonempty
  refine ⟨_, ⟨⟨u, rfl⟩, ⟨u, hu.1, residual_component A ex ok free hu hu⟩⟩, ?_⟩
  rintro _ ⟨⟨v, rfl⟩, z, hz, zv⟩
  have hz' : z ∈ drawing A \ triangle A ok := ⟨hz, connectedComponentIn_subset _ _ zv⟩
  exact (connectedComponentIn_eq zv).trans (residual_component_eq A ex ok free hz' hu)

end Db666.R3

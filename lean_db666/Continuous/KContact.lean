import D2Planarization
import D2Terminal

/-!
# K §2. The unique contact with a single cut edge

The parameter is chosen using the endpoints and the open interiors.
Only the characterization by the full path range needs exactness of
the abstract arc predicates. Reversing the two edge arguments changes
the parameter space but preserves the point of contact.
-/

open Set
open scoped unitInterval

namespace Db666

open D2Incidence D2Geometry ContinuousCrossingOrder

variable {S : S2JordanSchoenfliesModel} {G : SimpleGraphFin}
variable [TopologicalSpace S.Point] {T : TopologicalS2Thrackle S G}
variable {f e : Fin G.numEdges}

namespace ContinuousCrossingOrder.ParameterizedEdges

variable (P : ParameterizedEdges T)

private theorem kContact_exists (hfe : f ≠ e) :
    ∃ t : I, Contact T f e (G.endpoints e).1 (G.endpoints e).2 (P.edgePath f t) := by
  have ends : Ends G e (G.endpoints e).1 (G.endpoints e).2 := .inl rfl
  obtain ⟨x, ct⟩ := contact_exists T hfe ends
  have hit := ((ct.unique x).mpr rfl).1
  obtain ⟨t, rfl⟩ := (P.range_eq f x).mpr (onEdge_mem hit)
  exact ⟨t, ct⟩

noncomputable def kTime (f e : Fin G.numEdges) (hfe : f ≠ e) : I :=
  (P.kContact_exists hfe).choose

theorem kTime_contact (hfe : f ≠ e) :
    Contact T f e (G.endpoints e).1 (G.endpoints e).2 (P.edgePath f (P.kTime f e hfe)) :=
  (P.kContact_exists hfe).choose_spec

theorem kTime_on (hfe : f ≠ e) :
    OnEdge T f (P.edgePath f (P.kTime f e hfe)) ∧
    OnEdge T e (P.edgePath f (P.kTime f e hfe)) :=
  ((P.kTime_contact hfe).unique _).mpr rfl

theorem kTime_symm (hfe : f ≠ e) :
    P.edgePath f (P.kTime f e hfe) = P.edgePath e (P.kTime e f hfe.symm) :=
  ((P.kTime_contact hfe.symm).unique _).mp (P.kTime_on hfe).symm

theorem kTime_iff (ex : ExactArcs T) (hfe : f ≠ e) (t : I) :
    P.edgePath f t ∈ range (P.edgePath e) ↔ t = P.kTime f e hfe := by
  rw [range_iff P ex, ← (P.injective f).eq_iff, ← (P.kTime_contact hfe).unique]
  exact (and_iff_right ((range_iff P ex f _).mp ⟨t, rfl⟩)).symm

theorem kTime_cross (hfe : f ≠ e) (hc : G.mustCross f e = true) :
    P.kTime f e hfe = P.crossingParameter f e hc := by
  have hi := S.transverse_in_interior _ _ _ (P.crossingParameter_spec f e hc)
  exact P.injective f (((P.kTime_contact hfe).unique _).mp
    ⟨.inr (.inr hi.1), .inr (.inr hi.2)⟩).symm

theorem kTime_terminal (hfe : f ≠ e) {v : Fin G.numVerts}
    (hf : Incident G f v) (he : Incident G e v) :
    P.kTime f e hfe = terminalTime G v f :=
  P.injective f (((shared_intersection T hfe hf he _).mp (P.kTime_on hfe)).trans
    (terminal_pos P hf).symm)

theorem kTime_terminal_iff (hfe : f ≠ e) {v : Fin G.numVerts} (hf : Incident G f v) :
    P.kTime f e hfe = terminalTime G v f ↔ Incident G e v := by
  refine ⟨fun eq => ?_, P.kTime_terminal hfe hf⟩
  have on := (P.kTime_on hfe).2
  rw [eq, terminal_pos P hf] at on
  exact (vertex_on_edge T e v).mp on

theorem kTime_zero_iff (hfe : f ≠ e) :
    P.kTime f e hfe = 0 ↔ Incident G e (G.endpoints f).1 := by
  rw [← (P.injective f).eq_iff, Path.source, P.kTime_symm hfe]
  exact (P.kTime_contact hfe.symm).hub

theorem kTime_one_iff (hfe : f ≠ e) :
    P.kTime f e hfe = 1 ↔ Incident G e (G.endpoints f).2 := by
  rw [← (P.injective f).eq_iff, Path.target, P.kTime_symm hfe]
  exact (P.kTime_contact hfe.symm).corner

theorem kTime_interior_iff (hfe : f ≠ e) :
    (0 < P.kTime f e hfe ∧ P.kTime f e hfe < 1) ↔ G.mustCross f e = true := by
  constructor
  · rintro ⟨lo, hi⟩
    have tr := (P.kTime_contact hfe.symm).crossing.mpr
      ⟨mt (P.kTime_zero_iff hfe).mpr lo.ne', mt (P.kTime_one_iff hfe).mpr hi.ne⟩
    cases hc : G.mustCross f e with
    | true => rfl
    | false => exact (T.adj_no_interior_intersection f e _ hfe hc
        (S.transverse_in_interior _ _ _ tr).symm).elim
  · intro hc
    rw [P.kTime_cross hfe hc]
    exact P.crossingParameter_interior f e hc

/-- Exactly one edge endpoint is shared in the noncrossing case. -/
theorem kTime_cases (hfe : f ≠ e) :
    (∃ hc : G.mustCross f e = true, P.kTime f e hfe = P.crossingParameter f e hc) ∨
    ∃! v, Incident G f v ∧ Incident G e v ∧ P.kTime f e hfe = terminalTime G v f := by
  by_cases hc : G.mustCross f e = true
  · exact .inl ⟨hc, P.kTime_cross hfe hc⟩
  have shared (v : Fin G.numVerts) (hf : Incident G f v) (he : Incident G e v) :
      ∃! w, Incident G f w ∧ Incident G e w ∧ P.kTime f e hfe = terminalTime G w f :=
    ⟨v, ⟨hf, he, P.kTime_terminal hfe hf he⟩, fun _ hw =>
      unique_shared_vertex hfe hf he hw.1 hw.2.1⟩
  right
  by_cases head : P.kTime f e hfe = 0
  · exact shared _ (.inl rfl) ((P.kTime_zero_iff hfe).mp head)
  have tail : P.kTime f e hfe = 1 := by
    by_contra ne
    exact hc ((P.kTime_interior_iff hfe).mp
      ⟨unitInterval.pos_iff_ne_zero.mpr head, unitInterval.lt_one_iff_ne_one.mpr ne⟩)
  exact shared _ (.inr rfl) ((P.kTime_one_iff hfe).mp tail)

end ContinuousCrossingOrder.ParameterizedEdges

namespace D2Geometry.PlanarDrawing

variable {P : ParameterizedEdges T} (D : PlanarDrawing P)

theorem path_continuous (f : Fin G.numEdges) : Continuous (D.path f) :=
  OnePoint.isOpenEmbedding_coe.isEmbedding.continuous_iff.mpr
    ((D.ψ.continuous.comp (P.edgePath f).continuous).congr (D.realize f))

theorem path_injective (f : Fin G.numEdges) : Function.Injective (D.path f) :=
  fun _ _ eq => P.injective f (D.path_eq.mp eq)

theorem kTime_symm (hfe : f ≠ e) :
    D.path f (P.kTime f e hfe) = D.path e (P.kTime e f hfe.symm) :=
  D.path_eq.mpr (P.kTime_symm hfe)

theorem kTime_iff (ex : ExactArcs T) (hfe : f ≠ e) (t : I) :
    D.path f t ∈ range (D.path e) ↔ t = P.kTime f e hfe := by
  rw [← P.kTime_iff ex hfe]
  exact ⟨fun ⟨s, eq⟩ => ⟨s, D.path_eq.mp eq⟩, fun ⟨s, eq⟩ => ⟨s, D.path_eq.mpr eq⟩⟩

theorem kTime_eq_iff (ex : ExactArcs T) (hfe : f ≠ e) (t s : I) :
    D.path f t = D.path e s ↔ t = P.kTime f e hfe ∧ s = P.kTime e f hfe.symm := by
  constructor
  · exact fun eq => ⟨(D.kTime_iff ex hfe t).mp ⟨s, eq.symm⟩,
      (D.kTime_iff ex hfe.symm s).mp ⟨t, eq⟩⟩
  · rintro ⟨rfl, rfl⟩
    exact D.kTime_symm hfe

theorem kTime_inter (ex : ExactArcs T) (hfe : f ≠ e) :
    range (D.path f) ∩ range (D.path e) = {D.path f (P.kTime f e hfe)} := by
  ext x
  constructor
  · rintro ⟨⟨t, rfl⟩, ht⟩
    exact congrArg (D.path f) ((D.kTime_iff ex hfe t).mp ht)
  · rintro rfl
    exact ⟨mem_range_self _, _, (D.kTime_symm hfe).symm⟩

end D2Geometry.PlanarDrawing
end Db666

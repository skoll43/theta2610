import D2MeetReading

/-!
# D2-06. Plane paths of two middle chords

The closed chord retains both facing ports and lies in the interior of
its stored edge. For independent edges, the two open-chord queries detect
exactly when the closed plane paths meet.
-/

open Set
open scoped unitInterval

namespace Db666.D2Geometry.MiddleChord

open D2Incidence D2Plane ContinuousCrossingOrder Theta2610Encoder

variable {S : S2JordanSchoenfliesModel} [TopologicalSpace S.Point]
variable {T : TopologicalS2Thrackle S theta2610SimpleGraph} {P : ParameterizedEdges T}
variable {D : PlanarDrawing P} {r : ℝ} {q d : ChordInput} (M : MiddleChord D r q)

noncomputable def path (s : I) : Plane :=
  D.path q.f (chordTime M.left.z M.right.z s)

theorem path_start : M.path 0 = M.left.point := by
  rw [path, chordTime_zero, BandPortAt.point, M.faces.edge₁]

theorem path_end : M.path 1 = M.right.point := by
  rw [path, chordTime_one, BandPortAt.point, M.faces.edge₂]

theorem path_continuous : Continuous M.path := by
  have ct : Continuous (D.path q.f) :=
    OnePoint.isOpenEmbedding_coe.isEmbedding.continuous_iff.mpr
      ((D.ψ.continuous.comp (P.edgePath q.f).continuous).congr (D.realize q.f))
  exact ct.comp (chordTime_continuous _ _)

theorem path_injective (B : D.DirectBand q.c r) : Function.Injective M.path := by
  intro s t h
  exact chordTime_injective (M.faces.order B q.off).2 (P.injective q.f (D.path_eq.mp h))

theorem path_outside (B : D.DirectBand q.c r) {t : I} (ht : t ∈ Ioo (0 : I) 1) :
    r < tubeHeight (range (D.spine q.c)) (M.path t) := by
  have ho := M.outside B (show M.run t ∈ M.openArc by
    rw [M.openArc_eq_image B]
    exact ⟨t, ht, rfl⟩)
  rw [PlanarDrawing.band, Function.comp_apply, run] at ho
  erw [D.realize q.f] at ho
  exact ho

/-- Even the two boundary ports are interior points of the stored edge. -/
theorem stored_interior (s : I) : chordTime M.left.z M.right.z s ∈ Ioo (0 : I) 1 := by
  have main {x z y : I} (h : BetweenContacts x z y) : z ∈ Ioo (0 : I) 1 := by
    rcases h with ⟨l, u⟩ | ⟨l, u⟩ <;>
      exact ⟨unitInterval.nonneg'.trans_lt l, u.trans_le unitInterval.le_one'⟩
  have h₁ := main M.faces.toward₁
  have h₂ := main M.faces.toward₂
  rcases mem_uIcc.mp (chordTime_mem M.left.z M.right.z s) with h | h
  · exact ⟨h₁.1.trans_le h.1, h.2.trans_lt h₂.2⟩
  · exact ⟨h₂.1.trans_le h.1, h.2.trans_lt h₁.2⟩

theorem run_interior (ex : ExactArcs T) (s : I) :
    S.arcInterior (T.edgeArc q.f) (M.run s) := by
  rcases (range_iff P ex q.f (M.run s)).mp ⟨_, rfl⟩ with h | h | h
  · exact False.elim ((M.stored_interior s).1.ne'
      (P.injective q.f (h.trans (P.edgePath q.f).source.symm)))
  · exact False.elim ((M.stored_interior s).2.ne
      (P.injective q.f (h.trans (P.edgePath q.f).target.symm)))
  · exact h

variable (N : MiddleChord D r d) {s t : I}

theorem path_eq_iff : M.path s = N.path t ↔ M.run s = N.run t := D.path_eq

theorem path_disjoint (ex : ExactArcs T) (ne : q.f ≠ d.f)
    (dep : theta2610SimpleGraph.mustCross q.f d.f = false) :
    Disjoint (range M.path) (range N.path) := by
  refine Set.disjoint_left.mpr ?_
  rintro _ ⟨s, rfl⟩ ⟨t, hit⟩
  have eq := (M.path_eq_iff N).mp hit.symm
  have h := N.run_interior ex t
  rw [← eq] at h
  exact T.adj_no_interior_intersection _ _ _ ne dep ⟨M.run_interior ex s, h⟩

theorem path_hit (ex : ExactArcs T) (same : q.c = d.c)
    (ind : theta2610SimpleGraph.mustCross q.f d.f = true) (hit : M.path s = N.path t) :
    M.run s = (MeetInput.ofChord q d same ind).point P := by
  have eq := (M.path_eq_iff N).mp hit
  have h := N.run_interior ex t
  rw [← eq] at h
  exact ((MeetInput.ofChord q d same ind).unique P _).mp
    ⟨.inr (.inr (M.run_interior ex s)), .inr (.inr h)⟩

private theorem hit_interior (B : D.DirectBand q.c r) (ex : ExactArcs T)
    (same : q.c = d.c) (ind : theta2610SimpleGraph.mustCross q.f d.f = true)
    (hit : M.path s = N.path t) : s ∈ Ioo (0 : I) 1 := by
  have eq := M.path_hit N ex same ind hit
  have ho : r < D.band q.c (M.run s) := eq.symm ▸ (MeetInput.ofChord q d same ind).outside B
  obtain ⟨h₀, h₁⟩ := M.not_endpoints ho
  exact ⟨unitInterval.nonneg'.lt_of_ne (fun h => h₀ (congrArg M.run h.symm)),
    unitInterval.le_one'.lt_of_ne (fun h => h₁ (congrArg M.run h))⟩

theorem path_parameters (B : D.DirectBand q.c r) (ex : ExactArcs T)
    (same : q.c = d.c) (ind : theta2610SimpleGraph.mustCross q.f d.f = true)
    (hit : M.path s = N.path t) :
    s ∈ Ioo (0 : I) 1 ∧ t ∈ Ioo (0 : I) 1 ∧
      chordTime M.left.z M.right.z s = P.crossingParameter q.f d.f ind ∧
      chordTime N.left.z N.right.z t = P.crossingParameter d.f q.f
        ((theta2610SimpleGraph.mustCross_symm d.f q.f).trans ind) := by
  have B' : D.DirectBand d.c r := same ▸ B
  have rev := (theta2610SimpleGraph.mustCross_symm d.f q.f).trans ind
  exact ⟨M.hit_interior N B ex same ind hit, N.hit_interior M B' ex same.symm rev hit.symm,
    P.injective q.f (M.path_hit N ex same ind hit),
    P.injective d.f (N.path_hit M ex same.symm rev hit.symm)⟩

theorem unique_parameters (B : D.DirectBand q.c r) (ex : ExactArcs T)
    (same : q.c = d.c) (ind : theta2610SimpleGraph.mustCross q.f d.f = true)
    {s' t' : I} (hit : M.path s = N.path t) (hit' : M.path s' = N.path t') :
    s = s' ∧ t = t' := by
  have B' : D.DirectBand d.c r := same ▸ B
  obtain ⟨_, _, x, y⟩ := M.path_parameters N B ex same ind hit
  obtain ⟨_, _, x', y'⟩ := M.path_parameters N B ex same ind hit'
  exact ⟨chordTime_injective (M.faces.order B q.off).2 (x.trans x'.symm),
    chordTime_injective (N.faces.order B' d.off).2 (y.trans y'.symm)⟩

theorem inter_iff (B : D.DirectBand q.c r) (ex : ExactArcs T)
    (same : q.c = d.c) (ind : theta2610SimpleGraph.mustCross q.f d.f = true) :
    (range M.path ∩ range N.path).Nonempty ↔
      (MeetInput.ofChord q d same ind).point P ∈ M.openArc ∧
      (MeetInput.ofChord d q same.symm
        ((theta2610SimpleGraph.mustCross_symm d.f q.f).trans ind)).point P ∈ N.openArc := by
  have B' : D.DirectBand d.c r := same ▸ B
  have rev := (theta2610SimpleGraph.mustCross_symm d.f q.f).trans ind
  let p := MeetInput.ofChord q d same ind
  let p' := MeetInput.ofChord d q same.symm rev
  have eq : p.point P = p'.point P :=
    (p'.cross_iff P _).mp ((S.transverse_symm _ _ _).mp (p.cross P))
  have out : r < D.band q.c (p.point P) := p.outside B
  have out' : r < D.band d.c (p'.point P) := p'.outside B'
  rw [M.mem_openArc_iff out, N.mem_openArc_iff out']
  constructor
  · rintro ⟨_, ⟨s, rfl⟩, ⟨t, hit⟩⟩
    exact ⟨⟨s, M.path_hit N ex same ind hit.symm⟩,
      ⟨t, N.path_hit M ex same.symm rev hit⟩⟩
  · rintro ⟨⟨s, hs⟩, ⟨t, ht⟩⟩
    exact ⟨M.path s, ⟨s, rfl⟩, ⟨t, (N.path_eq_iff M).mpr (ht.trans (eq.symm.trans hs.symm))⟩⟩

theorem endpoint_ne (B : D.DirectBand q.c r) (ex : ExactArcs T)
    (same : q.c = d.c) (ne : q.f ≠ d.f) (endpt : s = 0 ∨ s = 1) (u : I) :
    M.path s ≠ N.path u := by
  intro hit
  cases h : theta2610SimpleGraph.mustCross q.f d.f with
  | false =>
    exact Set.disjoint_left.mp (M.path_disjoint N ex ne h)
      (mem_range_self s) ⟨u, hit.symm⟩
  | true =>
    have inside := (M.path_parameters N B ex same h hit).1
    exact endpt.elim inside.1.ne' inside.2.ne

theorem four_ports (B : D.DirectBand q.c r) (ex : ExactArcs T)
    (same : q.c = d.c) (ne : q.f ≠ d.f) :
    [M.left.point, M.right.point, N.left.point, N.right.point].Nodup := by
  have B' : D.DirectBand d.c r := same ▸ B
  rw [← M.path_start, ← M.path_end, ← N.path_start, ← N.path_end]
  have first := M.endpoint_ne N B ex same ne (s := 0) (.inl rfl)
  have last := M.endpoint_ne N B ex same ne (s := 1) (.inr rfl)
  simp [(M.path_injective B).ne zero_ne_one, (N.path_injective B').ne zero_ne_one, first, last]

end Db666.D2Geometry.MiddleChord

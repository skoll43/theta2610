import D2BandReadings

/-!
# Clockwise terminal lists in a metric band

The two end lists contain exactly the incident residual edges. At the
middle vertex, the two reference chords split the clockwise rotation into
two open sectors. Their membership tests and their ranks use the actual
exit vectors. All orders in this file are angular orders at a vertex.
-/

open scoped unitInterval

namespace Db666.D2Geometry

open D2Incidence D2Plane D2Corners ContinuousCrossingOrder

theorem CycleCW.asymm {p q w : Plane} (h : CycleCW p q w) : ¬CycleCW p w q := by
  intro rev
  rw [CycleCW, det_swap p w, det_swap w q, det_swap q p] at rev
  rcases h with h | h | h <;> rcases rev with rev | rev | rev <;> linarith

private theorem cycle_idx {α : Type} [DecidableEq α] {l : List α}
    {p : Plane} {q : α → Plane} (order : l.Pairwise (fun i j => CycleCW p (q i) (q j)))
    {i j : α} (hi : i ∈ l) (hj : j ∈ l) :
    CycleCW p (q i) (q j) ↔ l.idxOf i < l.idxOf j := by
  have step {a b : α} (ha : a ∈ l) (hb : b ∈ l) (lt : l.idxOf a < l.idxOf b) :
      CycleCW p (q a) (q b) := by
    simpa only [List.getElem_idxOf] using List.pairwise_iff_getElem.mp order _ _
      (List.idxOf_lt_length_iff.mpr ha) (List.idxOf_lt_length_iff.mpr hb) lt
  refine ⟨fun cw => ?_, step hi hj⟩
  rcases lt_trichotomy (l.idxOf i) (l.idxOf j) with lt | eq | gt
  · exact lt
  · obtain rfl := (List.idxOf_inj hi).mp eq
    exact (cw.asymm cw).elim
  · exact (cw.asymm (step hj hi gt)).elim

namespace PlanarDrawing.BandStars

variable {S : S2JordanSchoenfliesModel} {G : SimpleGraphFin}
variable [TopologicalSpace S.Point] {T : TopologicalS2Thrackle S G}
variable {P : ParameterizedEdges T} {c : Cut G} {D : PlanarDrawing P}
variable {R : Rotations G} {r : ℝ}
variable (stars : D.BandStars c R r)

/-- The default value outside the residual incidences is unused. -/
noncomputable def exitTime (v : Fin G.numVerts) (e : Fin G.numEdges) : I := by
  classical
  exact if h : c.OnPath T (T.vertexPos v) ∧ c.Residual e ∧ Incident G e v then
    (stars.unique v e h.1 h.2.1 h.2.2).exists.choose else 0

noncomputable def vector (v : Fin G.numVerts) (e : Fin G.numEdges) : Plane :=
  D.exitVector v e (stars.exitTime v e)

variable {v : Fin G.numVerts} {e ref : Fin G.numEdges}

theorem exit (path : c.OnPath T (T.vertexPos v)) (res : c.Residual e)
    (inc : Incident G e v) : BandExitAt P (D.band c) r v e (stars.exitTime v e) := by
  unfold exitTime
  rw [dite_eq_left ⟨path, res, inc⟩]
  exact (stars.unique v e path res inc).exists.choose_spec

theorem vector_eq (path : c.OnPath T (T.vertexPos v)) (res : c.Residual e)
    (inc : Incident G e v) {z : I} (hz : BandExitAt P (D.band c) r v e z) :
    stars.vector v e = D.exitVector v e z :=
  congrArg (D.exitVector v e) ((stars.unique v e path res inc).unique
    (stars.exit path res inc) hz)

/-- Partial selection before the two cut chords are removed from the list. -/
private noncomputable def mixed (v : Fin G.numVerts) (e : Fin G.numEdges) : Plane := by
  classical
  exact if c.Residual e then stars.vector v e else D.chord v e

private theorem clockwise (path : c.OnPath T (T.vertexPos v)) (href : ref ∈ R.star v) :
    (cornerListCW (R.star v) ref).Pairwise
      (fun i j => CycleCW (D.chord v ref) (stars.mixed v i) (stars.mixed v j)) := by
  have ray {i} (hi : i ∈ afterRefCCW (R.star v) ref) :
      D.BandRay c r v i (stars.mixed v i) := by
    have mem : i ∈ cornerListCW (R.star v) ref := by
      rwa [← afterRefCCW_reverse, List.mem_reverse]
    have inc := (R.incident v i).mp ((mem_corner_iff (R.nodup v) href).mp mem).1
    unfold mixed
    split
    · rename_i res
      exact .inr ⟨res, inc, _, stars.exit path res inc, rfl⟩
    · exact .inl rfl
  rw [← afterRefCCW_reverse, List.pairwise_reverse]
  apply (stars.ccw v path ref href).imp_of_mem
  intro i j hi hj triple
  exact triple (.inl rfl) (ray hj) (ray hi)

/-- A list of actual terminal ports and its membership predicate. -/
structure Reading (v : Fin G.numVerts) (ref : Fin G.numEdges)
    (l : List (Fin G.numEdges)) (eligible : Fin G.numEdges → Prop) : Prop where
  mem_iff : ∀ {i}, i ∈ l ↔ eligible i
  exit : ∀ {i}, i ∈ l → BandExitAt P (D.band c) r v i (stars.exitTime v i)
  order : l.Pairwise (fun i j => CycleCW (D.chord v ref) (stars.vector v i) (stars.vector v j))

theorem Reading.lt_iff {stars : D.BandStars c R r} {l eligible}
    (read : stars.Reading v ref l eligible) {i j} (hi : i ∈ l) (hj : j ∈ l) :
    CycleCW (D.chord v ref) (stars.vector v i) (stars.vector v j) ↔ l.idxOf i < l.idxOf j :=
  cycle_idx read.order hi hj

private theorem reading {l eligible} (path : c.OnPath T (T.vertexPos v))
    (mem : ∀ {i}, i ∈ l ↔ eligible i)
    (ok : ∀ i ∈ l, c.Residual i ∧ Incident G i v)
    (cw : List.Pairwise (fun i j => CycleCW (D.chord v ref)
      (stars.mixed v i) (stars.mixed v j)) l) :
    stars.Reading v ref l eligible := by
  refine ⟨mem, fun {i} hi => stars.exit path (ok i hi).1 (ok i hi).2, ?_⟩
  apply cw.imp_of_mem
  intro i j hi hj h
  simpa only [mixed, ite_eq_left (ok i hi).1, ite_eq_left (ok j hj).1] using h

private theorem cap (path : c.OnPath T (T.vertexPos v)) (href : ref ∈ R.star v)
    (cut : ¬c.Residual ref) (rest : ∀ i, Incident G i v → i ≠ ref → c.Residual i) :
    stars.Reading v ref (cornerListCW (R.star v) ref)
      (fun i => c.Residual i ∧ Incident G i v) := by
  have mem {i} : i ∈ cornerListCW (R.star v) ref ↔ c.Residual i ∧ Incident G i v := by
    rw [mem_corner_iff (R.nodup v) href, R.incident]
    exact ⟨fun h => ⟨rest i h.1 h.2, h.1⟩, fun h => ⟨h.2, fun eq => cut (eq ▸ h.1)⟩⟩
  exact stars.reading path mem (fun _ hi => mem.mp hi) (stars.clockwise path href)

theorem cv1 : stars.Reading c.v1 c.e1 (cornerListCW (R.star c.v1) c.e1)
    (fun i => c.Residual i ∧ Incident G i c.v1) := by
  refine stars.cap ((c.vertex_on_path T _).mpr (.inr (.inl rfl)))
    ((R.incident _ _).mpr ((c.ends1.incident _).mpr (.inr rfl)))
    (fun h => h.1 rfl) ?_
  intro i inc ne
  refine ⟨ne, ?_⟩
  rintro rfl
  exact ((c.ends2.incident _).mp inc).elim c.vertices_distinct.1.symm c.vertices_distinct.2.2

theorem cv2 : stars.Reading c.v2 c.e2 (cornerListCW (R.star c.v2) c.e2)
    (fun i => c.Residual i ∧ Incident G i c.v2) := by
  refine stars.cap ((c.vertex_on_path T _).mpr (.inr (.inr rfl)))
    ((R.incident _ _).mpr ((c.ends2.incident _).mpr (.inr rfl)))
    (fun h => h.2 rfl) ?_
  intro i inc ne
  refine ⟨?_, ne⟩
  rintro rfl
  exact ((c.ends1.incident _).mp inc).elim c.vertices_distinct.2.1.symm
    c.vertices_distinct.2.2.symm

private theorem hub_sector {a b : Fin G.numEdges} (ha : a ∈ R.star c.u)
    (hb : b ∈ R.star c.u) (ne : a ≠ b)
    (res : ∀ i, c.Residual i ↔ i ≠ a ∧ i ≠ b) :
    stars.Reading c.u a (sector (R.star c.u) a b)
      (fun i => c.Residual i ∧ Incident G i c.u ∧
        CycleCW (D.chord c.u a) (stars.vector c.u i) (D.chord c.u b)) := by
  have path := (c.vertex_on_path T c.u).mpr (.inl rfl)
  have cw := stars.clockwise path ha
  have stop := (mem_corner_iff (R.nodup c.u) ha).mpr ⟨hb, ne.symm⟩
  have fixed : ¬c.Residual b := fun h => ((res b).mp h).2 rfl
  have ok (i) (hi : i ∈ sector (R.star c.u) a b) : c.Residual i ∧ Incident G i c.u := by
    have mem := (split_coverage (R.nodup c.u) ha hb ne).mp (.inl hi)
    exact ⟨(res i).mpr mem.2, (R.incident _ _).mp mem.1⟩
  have test {i} (hr : c.Residual i) (inc : Incident G i c.u) :
      i ∈ sector (R.star c.u) a b ↔
        CycleCW (D.chord c.u a) (stars.vector c.u i) (D.chord c.u b) := by
    have mem := (mem_corner_iff (R.nodup c.u) ha).mpr
      ⟨(R.incident _ _).mpr inc, ((res i).mp hr).1⟩
    rw [mem_sector_iff (R.nodup c.u) ha, ← cycle_idx cw mem stop]
    simp only [mixed, ite_eq_left hr, ite_eq_right fixed]
  refine stars.reading path ?_ ok cw.take
  intro i
  constructor
  · intro hi
    obtain ⟨hr, inc⟩ := ok i hi
    exact ⟨hr, inc, (test hr inc).mp hi⟩
  · exact fun h => (test h.1 h.2.1).mpr h.2.2

/-- Clockwise from the first cut chord to the second, excluding both. -/
theorem top_u : stars.Reading c.u c.e1 (splitCornerU (R.star c.u) c.e1 c.e2).1
    (fun i => c.Residual i ∧ Incident G i c.u ∧
      CycleCW (D.chord c.u c.e1) (stars.vector c.u i) (D.chord c.u c.e2)) :=
  stars.hub_sector ((R.incident _ _).mpr ((c.ends1.incident _).mpr (.inl rfl)))
    ((R.incident _ _).mpr ((c.ends2.incident _).mpr (.inl rfl))) c.distinct (fun _ => Iff.rfl)

/-- The return sector starts at the second cut chord. -/
theorem bot_u : stars.Reading c.u c.e2 (splitCornerU (R.star c.u) c.e1 c.e2).2
    (fun i => c.Residual i ∧ Incident G i c.u ∧
      CycleCW (D.chord c.u c.e2) (stars.vector c.u i) (D.chord c.u c.e1)) :=
  stars.hub_sector ((R.incident _ _).mpr ((c.ends2.incident _).mpr (.inl rfl)))
    ((R.incident _ _).mpr ((c.ends1.incident _).mpr (.inl rfl))) c.distinct.symm
    (fun _ => and_comm)

end PlanarDrawing.BandStars
end Db666.D2Geometry

import D2Unique
import D2VertexRay

/-!
# Terminal ports of residual edges

An incident vertex fixes one end of the edge parametrization. Its piece
has one exit, independent of the choice of piece. Vertical rescaling of
the straightening transports the outgoing ray with the same parameter.
-/

open Set Filter Topology
open scoped unitInterval

namespace Db666.D2Geometry

open D2Incidence D2Plane ContinuousCrossingOrder

theorem LocalRay.scale {g : I → Sphere} {t : I} {x : ℝ} {p : Plane}
    (ray : LocalRay g t x p) (M : ℝ) (hm : 0 < M) :
    LocalRay (verticalScale M hm ∘ g) t x (p.1, M * p.2) := by
  filter_upwards [ray] with z hz ne
  obtain ⟨s, hs, eq⟩ := hz ne
  refine ⟨s, hs, ?_⟩
  rw [Function.comp_apply, eq, verticalScale_coe, mul_left_comm M s]

noncomputable def terminalTime (G : SimpleGraphFin) (v : Fin G.numVerts) (e : Fin G.numEdges) : I :=
  if v = (G.endpoints e).1 then 0 else 1

theorem terminalTime_end (G : SimpleGraphFin) (v : Fin G.numVerts) (e : Fin G.numEdges) :
    terminalTime G v e = 0 ∨ terminalTime G v e = 1 := by
  unfold terminalTime
  split <;> simp

variable {S : S2JordanSchoenfliesModel} {G : SimpleGraphFin}
variable [TopologicalSpace S.Point] {T : TopologicalS2Thrackle S G}

theorem terminal_pos (P : ParameterizedEdges T) {v e} (h : Incident G e v) :
    P.edgePath e (terminalTime G v e) = T.vertexPos v := by
  unfold terminalTime
  split
  · rename_i head
    rw [Path.source, head]
  · rename_i tail
    rw [Path.target, h.resolve_left tail]

variable {P : ParameterizedEdges T} {c : Cut G} {A : Straight P c} {r : ℝ}

/-- Every path contact occurs in one of the chosen intervals. -/
theorem CutDisk.contact_piece (d : CutDisk P c A.φ r) (exactArcs : ExactArcs T)
    {e : Fin G.numEdges} (he : c.Residual e) {t : I} (path : c.OnPath T (P.edgePath e t)) :
    ∃ a b, Piece (height ∘ A.φ ∘ P.edgePath e) r t a b := by
  have on := (range_iff P exactArcs e _).mp ⟨t, rfl⟩
  by_cases hu : Incident G e c.u
  · obtain ⟨x, a, b, hx, j, _⟩ := d.adapted.legs e he hu
    have eq := P.injective e (((c.hub_only T he hu _).mp ⟨on, path⟩).trans hx.symm)
    exact ⟨a, b, eq.symm ▸ j⟩
  obtain ⟨x, y, a, b, l, h, pair, code, _⟩ := d.adapted.chords e he hu
  rcases path with left | right
  · have eq := P.injective e ((code.first.unique _).mp ⟨on, left⟩)
    exact ⟨a, b, eq.symm ▸ pair.first⟩
  · have eq := P.injective e ((code.second.unique _).mp ⟨on, right⟩)
    exact ⟨l, h, eq.symm ▸ pair.second⟩

theorem Piece.terminal_exit {f : I → ℝ} {t a b : I} (j : Piece f r t a b)
    (terminal : t = 0 ∨ t = 1) : ∃! z, z ∈ Icc a b ∧ f z = r := by
  have ab := j.before.trans j.after
  rcases terminal with rfl | rfl
  · refine ⟨b, ⟨right_mem_Icc.mpr ab, (j.outgoing zero_lt_one).2.2⟩, ?_⟩
    rintro z ⟨hz, level⟩
    exact ((j.ports z hz).mp level).elim (fun h => (lt_irrefl _ h.2).elim) And.left
  · refine ⟨a, ⟨left_mem_Icc.mpr ab, (j.incoming zero_lt_one).2.2⟩, ?_⟩
    rintro z ⟨hz, level⟩
    exact ((j.ports z hz).mp level).elim And.left (fun h => (lt_irrefl _ h.2).elim)

/-- Even different witnesses for the interval must give the same exit:
one of the two proposed exits lies in both intervals. -/
theorem CutDisk.terminal_port_unique (d : CutDisk P c A.φ r) (exactArcs : ExactArcs T)
    {v e} (path : c.OnPath T (T.vertexPos v)) (he : c.Residual e) (hv : Incident G e v) :
    ∃! z, ∃ a b, Piece (height ∘ A.φ ∘ P.edgePath e) r (terminalTime G v e) a b ∧
      z ∈ Icc a b ∧ height (A.φ (P.edgePath e z)) = r := by
  have terminal := terminalTime_end G v e
  rw [← terminal_pos P hv] at path
  obtain ⟨a, b, j⟩ := CutDisk.contact_piece (A := A) d exactArcs he path
  obtain ⟨z, ⟨hz, level⟩, only⟩ := j.terminal_exit terminal
  refine ⟨z, ⟨a, b, j, hz, level⟩, ?_⟩
  rintro w ⟨l, h, k, hw, hwlevel⟩
  have common : w ∈ Icc a b ∨ z ∈ Icc l h := by
    have start := j.before
    have finish := j.after
    have start' := k.before
    have finish' := k.after
    have wlo : 0 ≤ w := unitInterval.nonneg'
    have zlo : 0 ≤ z := unitInterval.nonneg'
    have whi : w ≤ 1 := unitInterval.le_one'
    have zhi : z ≤ 1 := unitInterval.le_one'
    simp only [mem_Icc] at hz hw ⊢
    grind
  exact common.elim (fun h => only _ ⟨h, hwlevel⟩)
    (fun h => (k.terminal_exit terminal).unique ⟨hw, hwlevel⟩ ⟨h, level⟩)

theorem CutDisk.terminal_port (d : CutDisk P c A.φ r) (exactArcs : ExactArcs T)
    {v e} (path : c.OnPath T (T.vertexPos v)) (he : c.Residual e) (hv : Incident G e v) :
    ∃ z a b, Piece (height ∘ A.φ ∘ P.edgePath e) r (terminalTime G v e) a b ∧
      z ∈ Icc a b ∧ height (A.φ (P.edgePath e z)) = r :=
  (CutDisk.terminal_port_unique (A := A) d exactArcs path he hv).exists

end Db666.D2Geometry

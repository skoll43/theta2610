import D2DirectBand
import D2PolygonStars
import D2PolygonTheta
import D2Reblock

/-!
# Angular order at the vertices of a metric band

At a terminal contact, the whole short piece lies on the first or last
affine block. Thus the vector to its unique exit is a positive multiple
of the original outgoing chord. Any subset of the residual chords may
be replaced by exit vectors in the local rotation tests.

These comparisons concern directions at a common vertex. The order of
points along the boundary of the band is a separate question.
-/

open Set Filter Topology
open scoped unitInterval

namespace Db666.D2Geometry

open D2Incidence D2Plane ContinuousCrossingOrder

variable {S : S2JordanSchoenfliesModel} {G : SimpleGraphFin}
variable [TopologicalSpace S.Point] {T : TopologicalS2Thrackle S G}
variable {P : ParameterizedEdges T} {c : Cut G} {h : S.Point → ℝ} {r : ℝ}

/-- The exit belongs to the piece containing the prescribed terminal. -/
def BandExitAt (P : ParameterizedEdges T) (h : S.Point → ℝ) (r : ℝ)
    (v : Fin G.numVerts) (e : Fin G.numEdges) (z : I) : Prop :=
  ∃ a b, Piece (h ∘ P.edgePath e) r (terminalTime G v e) a b ∧
    z ∈ Icc a b ∧ h (P.edgePath e z) = r

theorem BandCut.terminal_port_unique (cut : BandCut P c h r) (exactArcs : ExactArcs T)
    {v e} (path : c.OnPath T (T.vertexPos v)) (he : c.Residual e) (hv : Incident G e v) :
    ∃! z, BandExitAt P h r v e z := by
  rw [← terminal_pos P hv] at path
  obtain ⟨a, b, j⟩ := cut.piece_at exactArcs he path
  have terminal := terminalTime_end G v e
  obtain ⟨z, ⟨hz, level⟩, only⟩ := j.terminal_exit terminal
  refine ⟨z, ⟨a, b, j, hz, level⟩, ?_⟩
  rintro w ⟨l, d, k, hw, level'⟩
  obtain ⟨rfl,rfl⟩ := j.unique k
  exact only w ⟨hw,level'⟩

private theorem near_neighbour {f : I → Plane} {t w : I} (h : Neighbour f t w) :
    ∀ᶠ z in 𝓝 t, z ≠ t → Neighbour f t z := by
  rcases h with ⟨rfl, hw, p, u, line⟩ | ⟨rfl, hw, p, u, line⟩
  · filter_upwards [Iio_mem_nhds hw] with z hz ne
    exact .inl ⟨rfl, unitInterval.nonneg'.lt_of_ne ne.symm, p, u,
      fun x hx => line x ⟨hx.1, hx.2.trans hz.le⟩⟩
  · filter_upwards [Ioi_mem_nhds hw] with z hz ne
    exact .inr ⟨rfl, unitInterval.le_one'.lt_of_ne ne, p, u,
      fun x hx => line x ⟨hz.le.trans hx.1, hx.2⟩⟩

namespace PlanarDrawing

variable (D : PlanarDrawing P)

noncomputable def exitVector (v : Fin G.numVerts) (e : Fin G.numEdges) (z : I) : Plane :=
  D.path e z - D.path e (terminalTime G v e)

/-- One range of widths works for all residual incidences at all three
path vertices, independently of the witnesses for each piece. -/
theorem band_exit_vectors (exactArcs : ExactArcs T) (c : Cut G) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ v e, c.OnPath T (T.vertexPos v) → c.Residual e →
      Incident G e v → ∀ z, BandExitAt P (D.band c) r v e z →
        ∃ s : ℝ, 0 < s ∧ D.exitVector v e z = s • D.chord v e := by
  refine eventually_all.mpr fun v => eventually_all.mpr fun e =>
    eventually_imp_distrib_left.mpr fun path => eventually_imp_distrib_left.mpr fun he =>
      eventually_imp_distrib_left.mpr fun hv => ?_
  have finite : {t | (D.band c ∘ P.edgePath e) t = 0}.Finite :=
    (contact_times_finite P exactArcs he).subset fun _ eq => (D.band_axis exactArcs c _).mp eq
  have zero : D.band c (P.edgePath e (terminalTime G v e)) = 0 := by
    rw [terminal_pos P hv]
    exact (D.band_axis exactArcs c _).mpr path
  have line := D.terminal_neighbour v e
  have close := small_piece_subset ((D.band_continuous c).comp (P.edgePath e).continuous)
    (fun _ => (D.bandLevel exactArcs c).nonneg _) finite (terminalTime G v e)
    (near_neighbour line)
  filter_upwards [close, self_mem_nhdsWithin] with r localize hr z exit
  obtain ⟨a, b, piece, mem, level⟩ := exit
  have ne : z ≠ terminalTime G v e := by
    rintro rfl
    exact (show 0 < r from hr).ne (zero.symm.trans level)
  exact line.parallel (localize a b piece mem ne)

/-- Keep the reference chord or use the actual exit on a residual edge. -/
def BandRay (c : Cut G) (r : ℝ) (v : Fin G.numVerts) (e : Fin G.numEdges)
    (p : Plane) : Prop :=
  p = D.chord v e ∨ (c.Residual e ∧ Incident G e v ∧
    ∃ z, BandExitAt P (D.band c) r v e z ∧ p = D.exitVector v e z)

structure BandStars (c : Cut G) (R : Rotations G) (r : ℝ) : Prop where
  cut : BandCut P c (D.band c) r
  unique : ∀ v e, c.OnPath T (T.vertexPos v) → c.Residual e → Incident G e v →
    ∃! z, BandExitAt P (D.band c) r v e z
  scale : ∀ v e, c.OnPath T (T.vertexPos v) → c.Residual e → Incident G e v →
    ∀ z, BandExitAt P (D.band c) r v e z →
      ∃ s : ℝ, 0 < s ∧ D.exitVector v e z = s • D.chord v e
  ccw : ∀ v, c.OnPath T (T.vertexPos v) → ∀ ref ∈ R.star v,
    (afterRefCCW (R.star v) ref).Pairwise (fun i j => ∀ {p q w : Plane},
      D.BandRay c r v ref p → D.BandRay c r v j q → D.BandRay c r v i w → CycleCW p q w)

theorem band_stars (exactArcs : ExactArcs T) (c : Cut G) {R : Rotations G}
    (rot : D.Realizes R) : ∀ᶠ r in 𝓝[>] (0 : ℝ), D.BandStars c R r := by
  filter_upwards [D.small_band exactArcs c, D.band_exit_vectors exactArcs c]
    with r cut scale
  refine ⟨cut, fun _ _ path he hv => cut.terminal_port_unique exactArcs path he hv,
    scale, ?_⟩
  intro v path ref href
  have factor {e p} (ray : D.BandRay c r v e p) :
      ∃ s : ℝ, 0 < s ∧ p = s • D.chord v e := by
    rcases ray with rfl | ⟨he, hv, z, exit, rfl⟩
    · exact ⟨1, zero_lt_one, (one_smul ℝ _).symm⟩
    · exact scale v e path he hv z exit
  apply (rot v ref href).imp
  intro i j cycle p q w ray₁ ray₂ ray₃
  obtain ⟨a, ha, rfl⟩ := factor ray₁
  obtain ⟨b, hb, rfl⟩ := factor ray₂
  obtain ⟨d, hd, rfl⟩ := factor ray₃
  exact cycle.scale ha hb hd

/-- Apply the triple comparisons to a simultaneous selection of rays. -/
theorem BandStars.order {D : PlanarDrawing P} {R : Rotations G} (stars : D.BandStars c R r)
    {v ref} (path : c.OnPath T (T.vertexPos v)) (href : ref ∈ R.star v)
    (q : Fin G.numEdges → Plane) (rays : ∀ e ∈ R.star v, D.BandRay c r v e (q e)) :
    (afterRefCCW (R.star v) ref).Pairwise (fun i j => CycleCW (q ref) (q j) (q i)) := by
  have member {i} (hi : i ∈ afterRefCCW (R.star v) ref) : i ∈ R.star v := by
    apply ((D2Corners.mem_corner_iff (R.nodup v) href).mp _).1
    rwa [← afterRefCCW_reverse, List.mem_reverse]
  apply (stars.ccw v path ref href).imp_of_mem
  intro i j hi hj triple
  exact triple (rays _ href) (rays _ (member hj)) (rays _ (member hi))

/-- Replace exactly the requested residual incidences, retaining all
unselected chords. The same selection works for every reference. -/
theorem BandStars.select {D : PlanarDrawing P} {R : Rotations G} (stars : D.BandStars c R r)
    {v} (path : c.OnPath T (T.vertexPos v)) (pick : Fin G.numEdges → Prop)
    (valid : ∀ e, pick e → c.Residual e ∧ Incident G e v) :
    ∃ (z : Fin G.numEdges → I) (q : Fin G.numEdges → Plane),
      (∀ e, pick e → BandExitAt P (D.band c) r v e (z e) ∧ q e = D.exitVector v e (z e)) ∧
      (∀ e, ¬pick e → q e = D.chord v e) ∧
      ∀ ref ∈ R.star v, (afterRefCCW (R.star v) ref).Pairwise
        (fun i j => CycleCW (q ref) (q j) (q i)) := by
  classical
  have chooseRay (e : Fin G.numEdges) : ∃ (z : I) (u : Plane),
      (pick e → BandExitAt P (D.band c) r v e z ∧ u = D.exitVector v e z) ∧
      (¬pick e → u = D.chord v e) := by
    by_cases useExit : pick e
    · obtain ⟨he, hv⟩ := valid e useExit
      obtain ⟨z, hz⟩ := (stars.unique v e path he hv).exists
      exact ⟨z, D.exitVector v e z, fun _ => ⟨hz, rfl⟩, fun no => (no useExit).elim⟩
    · exact ⟨0, D.chord v e, fun yes => (useExit yes).elim, fun _ => rfl⟩
  choose z q hq using chooseRay
  refine ⟨z, q, fun e => (hq e).1, fun e => (hq e).2, fun _ href =>
    stars.order path href q ?_⟩
  intro e _
  by_cases useExit : pick e
  · obtain ⟨he, hv⟩ := valid e useExit
    exact .inr ⟨he, hv, z e, (hq e).1 useExit⟩
  · exact .inl ((hq e).2 useExit)

theorem band_poles {T : TopologicalS2Thrackle S theta2610SimpleGraph}
    {P : ParameterizedEdges T} (D : PlanarDrawing P) (exactArcs : ExactArcs T)
    (c : Cut theta2610SimpleGraph) (poles : D.Poles) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), D.BandStars c (thetaRotations T) r :=
  D.band_stars exactArcs c (D.poles_iff.mp poles)

end PlanarDrawing
end Db666.D2Geometry

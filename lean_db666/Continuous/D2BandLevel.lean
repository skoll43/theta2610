import D2Adapted
import D2Eight

/-!
# Small levels around the cut path

The level function is defined on the original sphere. The shape of its
sublevel sets is independent of the edge calculation. At a port, the
adjacent open piece approaches the port from the strict sublevel, which
places the port on the frontier of the closed exterior.
-/

open Set Filter Topology
open scoped unitInterval

namespace Db666.D2Geometry

open D2Incidence D2Plane ContinuousCrossingOrder

section Frontier

variable {X : Type} [TopologicalSpace X] {g : I → X} {h : X → ℝ}
variable {r : ℝ} {x y a b l d : I}

theorem Piece.lt {f : I → ℝ} (j : Piece f r x a b) : a < b := by
  rcases lt_or_ge x 1 with hx | hx
  · exact j.before.trans_lt (j.outgoing hx).1
  · exact (j.incoming (zero_lt_one.trans_le hx)).2.1.trans_le j.after

theorem Piece.port_frontier (j : Piece (h ∘ g) r x a b) (hg : Continuous g)
    {z : I} (hz : z ∈ Icc a b) (level : h (g z) = r) :
    g z ∈ frontier {p | r ≤ h p} := by
  have low : MapsTo g (Ioo a b) {p | r ≤ h p}ᶜ := fun _ hu => (j.strict hu).not_ge
  rw [frontier_eq_closure_inter_closure]
  refine ⟨subset_closure level.ge, low.closure hg ?_⟩
  rwa [closure_Ioo j.lt.ne]

/-- A gap bounded by two pieces gives a proper chord for any continuous
level function, even before identifying the exterior with a disk. -/
theorem Gap.proper_between [T2Space X] (gap : Gap (h ∘ g) r b l)
    (left : Piece (h ∘ g) r x a b) (right : Piece (h ∘ g) r y l d)
    (hg : Continuous g) (inj : Function.Injective g) (hc : Continuous h) :
    ProperChord g {p | r ≤ h p} b l := by
  apply proper_chord hg inj (isClosed_le continuous_const hc) gap.lt
  · exact left.port_frontier hg (right_mem_Icc.mpr left.lt.le) gap.exit
  · exact right.port_frontier hg (left_mem_Icc.mpr right.lt.le) gap.entry
  · have high : {p | r < h p} ⊆ interior {p | r ≤ h p} :=
      interior_maximal (fun p hp => (show r < h p from hp).le) (isOpen_lt continuous_const hc)
    exact fun z hz => high (gap.outside z hz)

end Frontier

variable {S : S2JordanSchoenfliesModel} {G : SimpleGraphFin}
variable [TopologicalSpace S.Point] {T : TopologicalS2Thrackle S G}

structure BandLevel (P : ParameterizedEdges T) (c : Cut G) where
  level : S.Point → ℝ
  continuous : Continuous level
  nonneg : ∀ p, 0 ≤ level p
  axis : ∀ p, level p = 0 ↔ c.OnPath T p
  germs : ∀ e, c.Residual e → ∀ t, c.OnPath T (P.edgePath e t) →
    LocalRise (level ∘ P.edgePath e) t

structure BandCut (P : ParameterizedEdges T) (c : Cut G)
    (h : S.Point → ℝ) (r : ℝ) : Prop where
  width : 0 < r ∧ r < 1
  path_in : {p | c.OnPath T p} ⊆ interior {p | h p ≤ r}
  outside : ∀ p, c.External T p → r < h p
  legs : ∀ e, c.Residual e → Incident G e c.u → Leg P c h r e
  chords : ∀ e, c.Residual e → ¬ Incident G e c.u → Body P c h r e

variable {P : ParameterizedEdges T} {c : Cut G}

namespace BandLevel

variable (A : BandLevel P c)

theorem avoid : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ p, c.External T p → r < A.level p := by
  obtain ⟨xs, hxs⟩ := c.external_finite T
  have finite : {p | c.External T p}.Finite :=
    xs.finite_toSet.subset fun p h => (hxs p).mp h
  apply (eventually_all_finite finite).mpr
  intro p hp
  have pos : 0 < A.level p := (A.nonneg p).lt_of_ne fun eq =>
    c.external_disjoint T hp ((A.axis p).mp eq.symm)
  filter_upwards [Ioo_mem_nhdsGT pos] with r hr using hr.2

theorem leg (exactArcs : ExactArcs T) {e : Fin G.numEdges}
    (he : c.Residual e) (hu : Incident G e c.u) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), Leg P c A.level r e := by
  obtain ⟨t, ht, terminal⟩ :
      ∃ t : I, P.edgePath e t = T.vertexPos c.u ∧ (t = 0 ∨ t = 1) := by
    rcases hu with hu | hu
    · exact ⟨0, by rw [Path.source, hu], .inl rfl⟩
    · exact ⟨1, by rw [Path.target, hu], .inr rfl⟩
  have zero (z : I) : (A.level ∘ P.edgePath e) z = 0 ↔ z = t := by
    have on := (range_iff P exactArcs e _).mp ⟨z, rfl⟩
    exact (A.axis _).trans ((and_iff_right on).symm.trans
      ((c.hub_only T he hu _).trans (by rw [← ht, (P.injective e).eq_iff])))
  have germ := A.germs e he t ((A.axis _).mp ((zero t).mpr rfl))
  filter_upwards [one_piece (A.continuous.comp (P.edgePath e).continuous)
    (fun _ => A.nonneg _) zero germ terminal] with r pieces
  obtain ⟨a, b, part⟩ := pieces
  exact ⟨t, a, b, ht, part⟩

theorem body [T2Space S.Point] (exactArcs : ExactArcs T) {e : Fin G.numEdges}
    (he : c.Residual e) (hu : ¬ Incident G e c.u) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), Body P c A.level r e := by
  obtain ⟨p, q, only, same, first, second⟩ := c.encounters T he
  obtain ⟨x, rfl⟩ := (range_iff P exactArcs e p).mpr (((first.unique p).mpr rfl).1)
  obtain ⟨y, rfl⟩ := (range_iff P exactArcs e q).mpr (((second.unique q).mpr rfl).1)
  have zero (z : I) : (A.level ∘ P.edgePath e) z = 0 ↔ z = x ∨ z = y := by
    have on := (range_iff P exactArcs e _).mp ⟨z, rfl⟩
    exact (A.axis _).trans ((and_iff_right on).symm.trans
      ((only _).trans (or_congr (P.injective e).eq_iff (P.injective e).eq_iff)))
  have ne : x ≠ y := fun eq => hu (same.mp (congrArg (P.edgePath e) eq))
  have rx := A.germs e he x ((A.axis _).mp ((zero x).mpr (.inl rfl)))
  have ry := A.germs e he y ((A.axis _).mp ((zero y).mpr (.inr rfl)))
  have hg := (P.edgePath e).continuous
  filter_upwards [two_pieces (A.continuous.comp hg) (fun _ => A.nonneg _)
    zero rx ry ne] with r pieces
  obtain ⟨a, b, l, d, parts⟩ := pieces
  refine ⟨x, y, a, b, l, d, parts, code_chord P c e hu first second
    parts.first.before parts.first.after parts.second.before parts.second.after
    (parts.gap.imp Gap.lt Gap.lt), ?_⟩
  exact parts.gap.imp
    (fun g => g.proper_between parts.first parts.second hg (P.injective e) A.continuous)
    (fun g => g.proper_between parts.second parts.first hg (P.injective e) A.continuous)

theorem small [T2Space S.Point] (A : BandLevel P c) (exactArcs : ExactArcs T) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), BandCut P c A.level r := by
  have all : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ e, c.Residual e →
      (Incident G e c.u → Leg P c A.level r e) ∧
      (¬ Incident G e c.u → Body P c A.level r e) := by
    apply eventually_all.mpr
    intro e
    by_cases he : c.Residual e
    · by_cases hu : Incident G e c.u
      · exact (A.leg exactArcs he hu).mono fun _ l _ => ⟨fun _ => l, fun n => (n hu).elim⟩
      · exact (A.body exactArcs he hu).mono fun _ b _ => ⟨fun i => (hu i).elim, fun _ => b⟩
    · exact Eventually.of_forall fun _ res => (he res).elim
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 from zero_lt_one),
    A.avoid, all] with r hr outside each
  refine ⟨hr, ?_, outside, fun e he => (each e he).1, fun e he => (each e he).2⟩
  have low : {p | A.level p < r} ⊆ interior {p | A.level p ≤ r} :=
    interior_maximal (fun p hp => (show A.level p < r from hp).le)
      (isOpen_lt A.continuous continuous_const)
  exact fun p hp => low (((A.axis p).mpr hp).trans_lt hr.1)

end BandLevel

variable {h : S.Point → ℝ} {r : ℝ}

theorem BandCut.count [T2Space S.Point] (cut : BandCut P c h r)
    (e : Fin G.numEdges) (he : c.Residual e) :
    let K := range (P.edgePath e) ∩ {p | h p ≤ r}
    (Incident G e c.u → (connectedComponentIn K '' K).ncard = 1) ∧
    (¬ Incident G e c.u → (connectedComponentIn K '' K).ncard = 2) := by
  constructor
  · intro hu
    obtain ⟨_, _, _, _, j, cover, _⟩ := cut.legs e he hu
    exact j.component_count cover (P.edgePath e).continuous
  · intro hu
    obtain ⟨_, _, _, _, _, _, pair, _⟩ := cut.chords e he hu
    exact pair.component_count (P.edgePath e).continuous (P.injective e)

theorem BandCut.adapted (cut : BandCut P c h r) (disks : DiskPair h r) :
    Adapted P c h r :=
  ⟨cut.width, disks, cut.path_in, cut.outside, cut.legs, cut.chords⟩

end Db666.D2Geometry

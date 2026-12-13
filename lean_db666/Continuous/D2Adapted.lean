import D2Slices
import D2Mode
import D2Radial

/-!
# D2-01. Simultaneous excision

Work in a sphere chart taking the cut path to the horizontal unit segment.
We require local increase of the height along each departing branch, a
consequence of the radial local model. This file proves that **all** small
positive widths work simultaneously. There is no width in the input data.
-/

open Set Filter Topology
open scoped unitInterval

namespace Db666.D2Geometry

open D2Incidence D2Plane ContinuousCrossingOrder

variable {S : S2JordanSchoenfliesModel} {G : SimpleGraphFin}
variable [TopologicalSpace S.Point] {T : TopologicalS2Thrackle S G}

/-- The extra geometric input. Only the zero set and short germs at
contacts are prescribed. No condition on distant parts of residual edges. -/
structure Chart (P : ParameterizedEdges T) (c : Cut G) where
  coords : S.Point ≃ₜ Sphere
  axis : ∀ p, height (coords p) = 0 ↔ c.OnPath T p
  germs : ∀ e, c.Residual e → ∀ t, c.OnPath T (P.edgePath e t) →
    LocalRise (height ∘ coords ∘ P.edgePath e) t

variable {P : ParameterizedEdges T} {c : Cut G}

/-- A single straightening with radial germs suffices. -/
def radialChart (φ : S.Point ≃ₜ Sphere)
    (axis : ∀ p, (∃ x ∈ Icc (-1 : ℝ) 1, φ p = ((x, (0 : ℝ)) : Plane)) ↔ c.OnPath T p)
    (arms : ∀ e, c.Residual e → ∀ t, c.OnPath T (P.edgePath e t) →
      Radial (φ ∘ P.edgePath e) t) : Chart P c :=
  ⟨φ, fun p => (height_eq_zero _).trans (axis p),
    fun e he t ht => radial_rise (arms e he t ht)⟩

noncomputable def Chart.level (A : Chart P c) : S.Point → ℝ := height ∘ A.coords

theorem Chart.continuous (A : Chart P c) : Continuous A.level :=
  height_continuous.comp A.coords.continuous

/-- The forbidden set can be empty. The finite conjunction is then vacuous. -/
theorem Chart.avoid (A : Chart P c) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ p, c.External T p → r < A.level p := by
  obtain ⟨xs, hxs⟩ := c.external_finite T
  have finite : {p | c.External T p}.Finite :=
    xs.finite_toSet.subset fun p h => (hxs p).mp h
  apply (eventually_all_finite finite).mpr
  intro p hp
  have pos : 0 < A.level p := (height_nonneg _).lt_of_ne fun e =>
    c.external_disjoint T hp ((A.axis p).mp e.symm)
  filter_upwards [Ioo_mem_nhdsGT pos] with r hr using hr.2

/-- One interval abutting a terminal point, with exactly one port. -/
def Leg (P : ParameterizedEdges T) (c : Cut G) (h : S.Point → ℝ) (r : ℝ)
    (e : Fin G.numEdges) : Prop :=
  ∃ t a b, P.edgePath e t = T.vertexPos c.u ∧ Piece (h ∘ P.edgePath e) r t a b ∧
    (∀ z, h (P.edgePath e z) ≤ r ↔ z ∈ Icc a b) ∧
    ((t = 0 ∧ a = 0 ∧ 0 < b ∧ b < 1 ∧ ∀ z, h (P.edgePath e z) = r ↔ z = b) ∨
     (t = 1 ∧ b = 1 ∧ 0 < a ∧ a < 1 ∧ ∀ z, h (P.edgePath e z) = r ↔ z = a))

/-- Both labelled intervals, the proper embedded chord and a finite
encoding which works also after registering other crossing parameters. -/
def Body (P : ParameterizedEdges T) (c : Cut G) (h : S.Point → ℝ) (r : ℝ)
    (e : Fin G.numEdges) : Prop :=
  ∃ x y a b l d, Two (h ∘ P.edgePath e) r x y a b l d ∧ Coded P c e a x b l y d ∧
    (ProperChord (P.edgePath e) {p | r ≤ h p} b l ∨
     ProperChord (P.edgePath e) {p | r ≤ h p} d a)

theorem Chart.leg (A : Chart P c) (exactArcs : ExactArcs T)
    {e : Fin G.numEdges} (he : c.Residual e) (hu : Incident G e c.u) :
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
    (fun _ => height_nonneg _) zero germ terminal] with r h
  obtain ⟨a, b, part⟩ := h
  exact ⟨t, a, b, ht, part⟩

theorem Chart.body (A : Chart P c) (exactArcs : ExactArcs T)
    {e : Fin G.numEdges} (he : c.Residual e) (hu : ¬ Incident G e c.u) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), Body P c A.level r e := by
  let _ := A.coords.symm.t2Space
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
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 from zero_lt_one),
    two_pieces (A.continuous.comp hg) (fun _ => height_nonneg _) zero rx ry ne] with r hr h
  obtain ⟨a, b, l, d, parts⟩ := h
  have disks : DiskPair A.level r := disk_pair A.coords r hr.1 hr.2
  refine ⟨x, y, a, b, l, d, parts, code_chord P c e hu first second
    parts.first.before parts.first.after parts.second.before parts.second.after
    (parts.gap.imp Gap.lt Gap.lt), ?_⟩
  exact parts.gap.imp (fun g => g.proper hg (P.injective e) A.continuous disks)
    (fun g => g.proper hg (P.injective e) A.continuous disks)

/-- A single sublevel realizes the cut, including the simultaneous
exclusion of all external vertices and residual crossings. -/
structure Adapted (P : ParameterizedEdges T) (c : Cut G) (h : S.Point → ℝ) (r : ℝ) : Prop where
  width : 0 < r ∧ r < 1
  disks : DiskPair h r
  path_in : {p | c.OnPath T p} ⊆ interior {p | h p ≤ r}
  outside : ∀ p, c.External T p → r < h p
  legs : ∀ e, c.Residual e → Incident G e c.u → Leg P c h r e
  chords : ∀ e, c.Residual e → ¬ Incident G e c.u → Body P c h r e

theorem Chart.adapted (A : Chart P c) (exactArcs : ExactArcs T) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), Adapted P c A.level r := by
  have legs : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ e, c.Residual e →
      Incident G e c.u → Leg P c A.level r e := by
    apply eventually_all.mpr
    intro e
    by_cases he : c.Residual e ∧ Incident G e c.u
    · exact (A.leg exactArcs he.1 he.2).mono fun _ h _ _ => h
    · exact Eventually.of_forall fun _ h i => (he ⟨h, i⟩).elim
  have bodies : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ e, c.Residual e →
      ¬ Incident G e c.u → Body P c A.level r e := by
    apply eventually_all.mpr
    intro e
    by_cases he : c.Residual e ∧ ¬ Incident G e c.u
    · exact (A.body exactArcs he.1 he.2).mono fun _ h _ _ => h
    · exact Eventually.of_forall fun _ h i => (he ⟨h, i⟩).elim
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 from zero_lt_one),
    A.avoid, legs, bodies] with r hr avoid leg body
  have disks : DiskPair A.level r := disk_pair A.coords r hr.1 hr.2
  refine ⟨hr, disks, ?_, avoid, leg, body⟩
  rw [disks.interior_in]
  exact fun p hp => ((A.axis p).mpr hp).trans_lt hr.1

theorem Chart.common_width (A : Chart P c) (exactArcs : ExactArcs T) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ r, 0 < r → r ≤ δ → Adapted P c A.level r := by
  obtain ⟨δ, hd, hall⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp (A.adapted exactArcs)
  exact ⟨δ, hd, fun _ hr hr' => hall ⟨hr, hr'⟩⟩

end Db666.D2Geometry

import D2BandLevel

/-!
# Localization of the pieces of a small band

Each available side of a contact has a point of positive level as close
as desired. Below that level a connected parameter interval containing
the contact cannot pass this point. The two encounters of each residual
edge then give a common range of widths for all the prescribed windows.
-/

open Set Filter Topology
open scoped unitInterval

namespace Db666.D2Geometry

open D2Incidence ContinuousCrossingOrder

private theorem side_barrier {α : Type} [LinearOrder α] [DenselyOrdered α]
    [TopologicalSpace α] [OrderTopology α] {f : α → ℝ} {t : α} {U : Set α}
    (hu : U ∈ 𝓝 t) (pos : ∀ᶠ z in 𝓝 t, z ≠ t → 0 < f z) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ z, t ≤ z → (∀ w ∈ Icc t z, f w ≤ r) → z ∈ U := by
  by_cases more : ∃ b, t < b
  · obtain ⟨b, tb, window⟩ := exists_Ico_subset_of_mem_nhds (inter_mem hu pos) more
    obtain ⟨w, tw, wb⟩ := exists_between tb
    have high : 0 < f w := (window ⟨tw.le, wb⟩).2 tw.ne'
    filter_upwards [Ioo_mem_nhdsGT high] with r hr z tz low
    have zw : z < w := lt_of_not_ge fun wz => hr.2.not_ge (low w ⟨tw.le, wz⟩)
    exact (window ⟨tz, zw.trans wb⟩).1
  · refine Eventually.of_forall fun _ z tz _ => ?_
    have eq := tz.eq_or_lt.resolve_right fun tz' => more ⟨z, tz'⟩
    exact eq ▸ mem_of_mem_nhds hu

theorem small_piece_subset {f : I → ℝ} (hf : Continuous f) (hn : ∀ z, 0 ≤ f z)
    (zero : {z | f z = 0}.Finite) (t : I) {U : Set I} (hu : U ∈ 𝓝 t) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ a b, Piece f r t a b → Icc a b ⊆ U := by
  have pos : ∀ᶠ z in 𝓝 t, z ≠ t → 0 < f z := by
    rcases (hn t).eq_or_lt with _ | high
    · have near : ({z | f z = 0} \ {t})ᶜ ∈ 𝓝 t :=
        zero.sdiff.isClosed.compl_mem_nhds (fun h => h.2 rfl)
      filter_upwards [near] with z hz ne
      exact (hn z).lt_of_ne fun eq => hz ⟨eq.symm, ne⟩
    · filter_upwards [(isOpen_lt (continuous_const (y := 0)) hf).mem_nhds high]
        with z hz _ using hz
  have right := side_barrier hu pos
  have left := side_barrier (α := Iᵒᵈ) (f := f) (t := t) (U := U) hu pos
  filter_upwards [left, right] with r lo hi a b piece z hz
  rcases le_total z t with zt | tz
  · exact lo z zt fun w hw => piece.inside w ⟨hz.1.trans hw.2, le_trans hw.1 piece.after⟩
  · exact hi z tz fun w hw => piece.inside w ⟨piece.before.trans hw.1, hw.2.trans hz.2⟩

variable {S : S2JordanSchoenfliesModel} {G : SimpleGraphFin}
variable [TopologicalSpace S.Point] {T : TopologicalS2Thrackle S G}
variable {P : ParameterizedEdges T} {c : Cut G}

theorem contact_times_finite (P : ParameterizedEdges T) (exactArcs : ExactArcs T)
    {e : Fin G.numEdges} (he : c.Residual e) :
    {t | c.OnPath T (P.edgePath e t)}.Finite := by
  obtain ⟨x, y, only, _⟩ := c.encounters T he
  have pair : ({x, y} : Set S.Point).Finite := (finite_singleton y).insert x
  apply (pair.preimage (P.injective e).injOn).subset
  intro z path
  exact (only _).mp ⟨(range_iff P exactArcs e _).mp ⟨z, rfl⟩, path⟩

theorem BandLevel.localized (A : BandLevel P c) (exactArcs : ExactArcs T)
    (U : Fin G.numEdges → I → Set I)
    (hu : ∀ e, c.Residual e → ∀ t, c.OnPath T (P.edgePath e t) → U e t ∈ 𝓝 t) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ e, c.Residual e →
      ∀ t, c.OnPath T (P.edgePath e t) → ∀ a b,
        Piece (A.level ∘ P.edgePath e) r t a b → Icc a b ⊆ U e t := by
  apply eventually_all.mpr
  intro e
  by_cases he : c.Residual e
  · have contacts := contact_times_finite P exactArcs he
    have zero : {t | (A.level ∘ P.edgePath e) t = 0}.Finite :=
      contacts.subset fun _ eq => (A.axis _).mp eq
    suffices simultaneous : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ t, c.OnPath T (P.edgePath e t) →
        ∀ a b, Piece (A.level ∘ P.edgePath e) r t a b → Icc a b ⊆ U e t from
      simultaneous.mono fun _ h _ => h
    apply (eventually_all_finite contacts).mpr
    intro t path
    exact small_piece_subset (A.continuous.comp (P.edgePath e).continuous)
      (fun _ => A.nonneg _) zero t (hu e he t path)
  · exact Eventually.of_forall fun _ res => (he res).elim

end Db666.D2Geometry

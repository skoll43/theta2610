import D2Slices
import D2Perimeter

/-!
# D2-01. Port locations as the rectangle shrinks

Local rise forces every sublevel interval containing the contact into an
arbitrarily short parameter neighbourhood. At an interior point of a cut
edge, continuity then locates its ports on the corresponding open banks.
-/

open Set Filter Topology
open scoped unitInterval

namespace Db666.D2Geometry

open D2Plane

private theorem arm_near {α : Type} [TopologicalSpace α] [LinearOrder α] [OrderTopology α]
    {f : α → ℝ} {t : α} (rise : Rising f t) (hz : f t = 0)
    {U : Set α} (near : U ∈ 𝓝 t) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ b, t ≤ b → (∀ z ∈ Icc t b, f z ≤ r) → b ∈ U := by
  by_cases h : ∃ b, t < b
  · obtain ⟨v, htv, hU⟩ := exists_Ico_subset_of_mem_nhds near h
    obtain ⟨w, ⟨htw, hwv⟩, inc⟩ := rise v htv
    have hp : 0 < f w := hz ▸ inc (left_mem_Icc.mpr htw.le) (right_mem_Icc.mpr htw.le) htw
    filter_upwards [Ioo_mem_nhdsGT hp] with r hr b htb inside
    have hbw : b < w := lt_of_not_ge fun hwb => hr.2.not_ge (inside w ⟨htw.le, hwb⟩)
    exact hU ⟨htb, hbw.trans_le hwv⟩
  · refine Eventually.of_forall fun _ b htb _ => ?_
    have : t = b := htb.eq_or_lt.resolve_right (fun e => h ⟨b, e⟩)
    exact this ▸ mem_of_mem_nhds near

theorem piece_near {f : I → ℝ} {t : I} (rise : LocalRise f t) (hz : f t = 0)
    {U : Set I} (near : U ∈ 𝓝 t) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ a b, Piece f r t a b → a ∈ U ∧ b ∈ U := by
  have left := arm_near (α := Iᵒᵈ) (f := f) (t := t) (U := U) rise.2 hz near
  have right := arm_near rise.1 hz near
  filter_upwards [left, right] with r hl hr a b j
  exact ⟨hl a j.before (fun z h => j.inside z ⟨h.2, le_trans (show OrderDual.ofDual z ≤ t
    from h.1) j.after⟩), hr b j.after (fun z h => j.inside z ⟨j.before.trans h.1, h.2⟩)⟩

/-- The open rank interval excludes both junctions with adjacent stretches.
The disjunction retains the height sign of the actual point. -/
def BankPort (x r q : ℝ) (p : Sphere) : Prop :=
  if x < 0 then
    q ∈ Ioo (-1 + r) (-r) ∧
      ((p = ((q, r) : Plane) ∧ p ∈ stretch r 0) ∨
       (p = ((q, -r) : Plane) ∧ p ∈ stretch r 6))
  else
    q ∈ Ioo r (1 - r) ∧
      ((p = ((q, r) : Plane) ∧ p ∈ stretch r 2) ∨
       (p = ((q, -r) : Plane) ∧ p ∈ stretch r 4))

private theorem horizontal_port {g : I → Sphere} {t : I} {x lo hi : ℝ}
    (hg : ContinuousAt g t) (ht : g t = ((x, (0 : ℝ)) : Plane))
    (hx : x ∈ Ioo lo hi) (bounds : -1 ≤ lo ∧ hi ≤ 1)
    (rise : LocalRise (height ∘ g) t) {V : Set ℝ} (near : V ∈ 𝓝 x) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ a b, Piece (height ∘ g) r t a b →
      ∀ z ∈ Icc a b, height (g z) = r → ∃ q ∈ V, q ∈ Ioo (lo + r) (hi - r) ∧
        (g z = ((q, r) : Plane) ∨ g z = ((q, -r) : Plane)) := by
  obtain ⟨l, hll, hlx⟩ := exists_between hx.1
  obtain ⟨u, hxu, huh⟩ := exists_between hx.2
  have hz : (height ∘ g) t = 0 := (height_eq_zero _).mpr
    ⟨x, ⟨bounds.1.trans hx.1.le, hx.2.le.trans bounds.2⟩, ht⟩
  let box := ((↑) : Plane → Sphere) '' (Prod.fst ⁻¹' (V ∩ Ioo l u))
  have hb : box ∈ 𝓝 (g t) := by
    rw [ht]
    apply OnePoint.isOpenEmbedding_coe.image_mem_nhds.mpr
    exact continuous_fst.continuousAt.preimage_mem_nhds (inter_mem near (Ioo_mem_nhds hlx hxu))
  filter_upwards [piece_near rise hz (hg.preimage_mem_nhds hb),
    Ioo_mem_nhdsGT (sub_pos.mpr hll), Ioo_mem_nhdsGT (sub_pos.mpr huh),
    Ioo_mem_nhdsGT (show (0 : ℝ) < 1 from zero_lt_one)] with r hnear hl hu hr a b j z hz' he
  have hv : g z ∈ box := by
    obtain ⟨ha, hb⟩ := hnear a b j
    rcases (j.ports z hz').mp he with ⟨rfl, _⟩ | ⟨rfl, _⟩
    · exact ha
    · exact hb
  obtain ⟨⟨q, y⟩, hq, hpt⟩ := hv
  change q ∈ V ∩ Ioo l u at hq
  have hq1 : lo + r < q := by linarith [hq.2.1, hl.2]
  have hq2 : q < hi - r := by linarith [hq.2.2, hu.2]
  refine ⟨q, hq.1, ⟨hq1, hq2⟩, ?_⟩
  have hqabs : |q| ≤ 1 :=
    abs_le.mpr ⟨(bounds.1.trans hll.le).trans hq.2.1.le, (hq.2.2.le.trans huh.le).trans bounds.2⟩
  rw [← hpt, height_coe] at he
  change min 1 (max (|q| - 1) |y|) = r at he
  rw [max_eq_right ((sub_nonpos.mpr hqabs).trans (abs_nonneg y)), min_eq_iff] at he
  have hy : |y| = r := (he.resolve_left (fun h => hr.2.ne' h.1)).1
  rcases (abs_eq hr.1.le).mp hy with rfl | h
  · exact .inl hpt.symm
  · exact .inr (hpt.symm.trans (congrArg OnePoint.some (Prod.ext rfl h)))

/-- For any prescribed horizontal neighbourhood of an interior contact,
all sufficiently thin rectangles have all ports there, on the open bank
of the correct edge. This holds for every choice of the sublevel piece. -/
theorem piece_port {g : I → Sphere} {t : I} {x : ℝ}
    (hg : ContinuousAt g t) (ht : g t = ((x, (0 : ℝ)) : Plane))
    (hx : x ∈ Ioo (-1) 0 ∪ Ioo 0 1)
    (rise : LocalRise (height ∘ g) t) {V : Set ℝ} (near : V ∈ 𝓝 x) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ a b, Piece (height ∘ g) r t a b →
      ∀ z ∈ Icc a b, height (g z) = r → ∃ q ∈ V, BankPort x r q (g z) := by
  rcases hx with hx | hx
  · filter_upwards [horizontal_port hg ht hx ⟨le_rfl, zero_le_one⟩ rise near]
      with r h a b j z hz he
    obtain ⟨q, hq, hq', hp⟩ := h a b j z hz he
    refine ⟨q, hq, ?_⟩
    rw [zero_sub] at hq'
    rw [BankPort, ite_eq_left hx.2]
    refine ⟨hq', ?_⟩
    rcases hp with pos | neg
    · exact .inl ⟨pos, (q, r), ⟨Ioo_subset_Icc_self hq', rfl⟩, pos.symm⟩
    · exact .inr ⟨neg, (q, -r), ⟨Ioo_subset_Icc_self hq', rfl⟩, neg.symm⟩
  · filter_upwards [horizontal_port hg ht hx ⟨by linarith, le_rfl⟩ rise near]
      with r h a b j z hz he
    obtain ⟨q, hq, hq', hp⟩ := h a b j z hz he
    refine ⟨q, hq, ?_⟩
    rw [zero_add] at hq'
    rw [BankPort, ite_eq_right hx.1.not_gt]
    refine ⟨hq', ?_⟩
    rcases hp with pos | neg
    · exact .inl ⟨pos, (q, r), ⟨Ioo_subset_Icc_self hq', rfl⟩, pos.symm⟩
    · exact .inr ⟨neg, (q, -r), ⟨Ioo_subset_Icc_self hq', rfl⟩, neg.symm⟩

end Db666.D2Geometry

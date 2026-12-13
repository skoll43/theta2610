import R3Extensions

/-!
# Flattening a quadrant at a vertex

The positive coordinate rays become the horizontal line. The open
quadrant goes below that line, while the complementary open sector goes
above it. A local fixing condition on each ray therefore becomes one
condition on a single straight line.
-/

open Set Filter Topology

namespace Db666.R3

open D2Plane

noncomputable def wedge : Plane ≃ₜ Plane where
  toFun z := (z.1 - z.2, |z.1 - z.2| - (z.1 + z.2))
  invFun z := ((|z.1| - z.2 + z.1)/2, (|z.1| - z.2 - z.1)/2)
  left_inv z := by
    apply Prod.ext <;> dsimp <;> ring
  right_inv z := by
    have e : (|z.1| - z.2 + z.1)/2 - (|z.1| - z.2 - z.1)/2 = z.1 := by ring
    refine Prod.ext e ?_
    dsimp
    rw [e]
    ring
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

theorem wedge_zero : wedge 0 = 0 := by
  change ((0:ℝ) - 0, |(0:ℝ) - 0| - (0 + 0)) = (0,0)
  simp

theorem wedge_symm_zero : wedge.symm 0 = 0 :=
  wedge.injective ((wedge.apply_symm_apply _).trans wedge_zero.symm)

theorem wedge_pos (z : Plane) : 0 < (wedge z).2 ↔ z.1 < 0 ∨ z.2 < 0 := by
  change 0 < |z.1 - z.2| - (z.1 + z.2) ↔ _
  rw [sub_pos,lt_abs]
  constructor
  · rintro (l|r)
    · right
      linarith
    · left
      linarith
  · rintro (l|r)
    · right
      linarith
    · left
      linarith

theorem wedge_base (z : Plane) :
    (wedge z).2 = 0 ↔ (0 ≤ z.1 ∧ z.2 = 0) ∨ (z.1 = 0 ∧ 0 ≤ z.2) := by
  change |z.1 - z.2| - (z.1 + z.2) = 0 ↔ _
  rcases le_total z.1 z.2 with h | h
  · rw [abs_of_nonpos (sub_nonpos.mpr h)]
    grind
  · rw [abs_of_nonneg (sub_nonneg.mpr h)]
    grind

theorem wedge_germ (K : Plane ≃ₜ Plane) (zero : K 0 = 0)
    (hor : ∀ᶠ s : ℝ in 𝓝[≥] 0, K (s,0) = (s,0))
    (vert : ∀ᶠ s : ℝ in 𝓝[≥] 0, K (0,s) = (0,s)) :
    ∀ᶠ z in 𝓝 (0 : Plane), z.2 = 0 → wedge (K (wedge.symm z)) = z := by
  have localFix : ∀ᶠ u in 𝓝 (0 : Plane), (wedge u).2 = 0 → K u = u := by
    have hf : Tendsto Prod.fst (𝓝 (0 : Plane)) (𝓝 (0:ℝ)) := continuous_fst.tendsto _
    have vf : Tendsto Prod.snd (𝓝 (0 : Plane)) (𝓝 (0:ℝ)) := continuous_snd.tendsto _
    filter_upwards [hf.eventually (eventually_nhdsWithin_iff.mp hor),
      vf.eventually (eventually_nhdsWithin_iff.mp vert)] with u h v onLine
    rcases u with ⟨x,y⟩
    rcases (wedge_base _).mp onLine with ⟨hx,hy⟩ | ⟨hx,hy⟩
    · change y = 0 at hy
      subst y
      rcases (show 0 ≤ x from hx).eq_or_lt with rfl | pos
      · exact zero
      · exact h pos.le
    · change x = 0 at hx
      subst x
      exact v hy
  have back : Tendsto wedge.symm (𝓝 (0 : Plane)) (𝓝 (0 : Plane)) := by
    simpa only [wedge_symm_zero] using wedge.symm.continuous.tendsto 0
  filter_upwards [back.eventually localFix] with z hz onLine
  rw [hz (by rwa [wedge.apply_symm_apply]), wedge.apply_symm_apply]

/-- Both the point and its conjugate can be kept in the prescribed
neighborhood, on the upper side of the flattened base. -/
theorem wedge_pair (K : Plane ≃ₜ Plane) (zero : K 0 = 0)
    (hh : ∀ᶠ s : ℝ in 𝓝[<] 0, (K (s,0)).1 < 0 ∨ (K (s,0)).2 < 0)
    {U : Set Plane} (openAt : U ∈ 𝓝 (0 : Plane)) :
    ∃ z ∈ U, wedge (K (wedge.symm z)) ∈ U ∧ 0 < z.2 ∧
      0 < (wedge (K (wedge.symm z))).2 := by
  have ray : Tendsto (fun s : ℝ => ((s,0) : Plane)) (𝓝[<] 0) (𝓝 (0 : Plane)) :=
    ((continuous_id.prodMk continuous_const).tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
  have base : Tendsto wedge (𝓝 (0 : Plane)) (𝓝 (0 : Plane)) := by
    simpa only [wedge_zero] using wedge.continuous.tendsto 0
  have map : Tendsto K (𝓝 (0 : Plane)) (𝓝 (0 : Plane)) := by
    simpa only [zero] using K.continuous.tendsto 0
  obtain ⟨s,hs,neg,first,second⟩ := (hh.and (eventually_mem_nhdsWithin.and
    (((base.comp ray).eventually openAt).and ((base.comp (map.comp ray)).eventually openAt)))).exists
  refine ⟨wedge (s,0), first, ?_⟩
  rw [wedge.symm_apply_apply]
  exact ⟨second, (wedge_pos _).mpr (.inl neg), (wedge_pos _).mpr hs⟩

theorem wedge_witness (K : Plane ≃ₜ Plane) (zero : K 0 = 0)
    (hh : ∀ᶠ s : ℝ in 𝓝[<] 0, (K (s,0)).1 < 0 ∨ (K (s,0)).2 < 0) :
    ∃ᶠ z in 𝓝 (0 : Plane), 0 < z.2 ∧ 0 < (wedge (K (wedge.symm z))).2 := by
  apply frequently_iff.mpr
  intro U hU
  obtain ⟨z,hz,_,pos⟩ := wedge_pair K zero hh hU
  exact ⟨z,hz,pos⟩

end Db666.R3

import KThetaTurn
import KChart

/-!
# K2. Returning through the interior of the tube

Between two interior points of a chord, take the complementary route
along the chord and join its ports by two radii in the tube chart.
This route completes a theta with any exterior excursion avoiding the
chord between those points.
-/

open Set Filter Topology
open scoped unitInterval

namespace Db666.D2Geometry

open D2Plane ContinuousCrossingOrder

theorem StartsToward.subchord {f : I → Plane} {a b : I} {p : Plane}
    (ray : StartsToward f a b p) {s : I} (hs : s ∈ uIcc a b) (ne : s ≠ a) :
    StartsToward (f ∘ chordTime a s) 0 1 p := by
  have tend : Tendsto (chordTime a s) (𝓝 0) (𝓝 a) := by
    simpa using (chordTime_continuous a s).tendsto 0
  filter_upwards [tend.eventually ray] with t ht _ nz
  rw [Function.comp_apply, Function.comp_apply, chordTime_zero]
  exact ht (uIcc_subset_uIcc_left hs (chordTime_mem a s t))
    (fun eq => nz (chordTime_injective ne.symm (eq.trans (chordTime_zero a s).symm)))

namespace KLoop

variable {x y z d : Plane}

private theorem trans_start (a : Path x y) (b : Path y z) (ray : StartsToward a 0 1 d) :
    StartsToward (a.trans b) 0 1 d := by
  let u : I → I := fun t => projIcc 0 1 zero_le_one (2 * (t : ℝ))
  have cont : Continuous u := continuous_projIcc.comp (continuous_subtype_val.const_mul 2)
  have start : u 0 = 0 := projIcc_of_le_left zero_le_one (by norm_num)
  have tend : Tendsto u (𝓝 0) (𝓝 0) := by simpa only [start] using cont.tendsto 0
  have near : ∀ᶠ t : I in 𝓝 0, (t : ℝ) < 1/2 :=
    (continuous_subtype_val.tendsto (0 : I)).eventually_lt_const (by norm_num)
  filter_upwards [tend.eventually ray, near] with t ray' half _ ne
  have pos : 0 < (t : ℝ) := unitInterval.pos_iff_ne_zero.mpr ne
  have mem : 2 * (t : ℝ) ∈ I := ⟨by positivity, by linarith⟩
  have nonzero : u t ≠ 0 := by
    rw [show u t = ⟨_, mem⟩ from projIcc_of_mem zero_le_one mem]
    exact unitInterval.pos_iff_ne_zero.mp (show (0 : ℝ) < 2 * t by positivity)
  have h := ray' (mem_uIcc.mpr (.inl ⟨unitInterval.nonneg', unitInterval.le_one'⟩)) nonzero
  rw [show u t = ⟨_, mem⟩ from projIcc_of_mem zero_le_one mem, a.source] at h
  rw [(a.trans b).source, Path.trans_apply, dite_eq_left half.le]
  exact h

private theorem reverse_start (a : Path x y) (ray : StartsToward a.symm 0 1 d) :
    StartsToward a 1 0 d := by
  have tend : Tendsto unitInterval.symm (𝓝 1) (𝓝 0) := by
    simpa using unitInterval.continuous_symm.tendsto 1
  filter_upwards [tend.eventually ray] with t ht _ ne
  have nz : unitInterval.symm t ≠ 0 :=
    fun eq => ne (unitInterval.symm_involutive.injective (eq.trans unitInterval.symm_one.symm))
  simpa only [Path.symm_apply, Function.comp_apply, unitInterval.symm_zero,
    unitInterval.symm_symm] using
    ht (mem_uIcc.mpr (.inl ⟨unitInterval.nonneg', unitInterval.le_one'⟩)) nz

private theorem trans_after (a : Path x y) (b : Path y z) {R : Plane → Prop}
    (ha : ∀ t : I, 0 < t → R (a t)) (hb : ∀ t : I, 0 < t → R (b t)) :
    ∀ t : I, 0 < t → R ((a.trans b) t) := by
  intro t ht
  rw [Path.trans_apply]
  split
  · exact ha _ (show (0 : ℝ) < 2 * t from mul_pos zero_lt_two ht)
  · rename_i late
    exact hb _ (show (0 : ℝ) < 2 * t - 1 by linarith)

private theorem through (a : Path x z) (b : Path y z) {R : Plane → Prop}
    (ha : ∀ t : I, 0 < t → R (a t)) (hb : ∀ t : I, 0 < t → R (b t)) :
    ∀ t ∈ Ioo (0 : I) 1, R ((a.trans b.symm) t) := by
  intro t ht
  rw [Path.trans_apply]
  split
  · exact ha _ (show (0 : ℝ) < 2 * t from mul_pos zero_lt_two ht.1)
  · rw [Path.symm_apply, Function.comp_apply]
    apply hb
    apply unitInterval.pos_iff_ne_zero.mpr
    intro eq
    have val := congrArg Subtype.val eq
    rw [unitInterval.coe_symm_eq] at val
    dsimp at val
    linarith [show (t : ℝ) < 1 from ht.2]

private theorem ends_only {u v : I → Plane}
    (a : u 0 = v 0) (b : u 1 = v 1)
    (uniq₀ : ∀ t, u t = u 0 → t = 0) (uniq₁ : ∀ t, u t = u 1 → t = 1)
    (apart : ∀ t ∈ Ioo (0 : I) 1, v t ∉ range u) : ThetaPair u v := by
  refine ⟨a, b, fun s t same => ?_⟩
  by_cases first : t = 0
  · exact .inl ⟨uniq₀ s (same.trans ((congrArg v first).trans a.symm)), first⟩
  by_cases last : t = 1
  · exact .inr ⟨uniq₁ s (same.trans ((congrArg v last).trans b.symm)), last⟩
  exact (apart t ⟨unitInterval.pos_iff_ne_zero.mpr first, unitInterval.lt_one_iff_ne_one.mpr last⟩
    ⟨s, same⟩).elim

private theorem complete {u v w : I → Plane}
    (cu : Continuous u) (cv : Continuous v) (cw : Continuous w)
    (inj : Function.Injective u) (a : u 0 = v 0) (b : u 1 = v 1)
    (c : u 0 = w 0) (d : u 1 = w 1)
    (apart : ∀ t ∈ Ioo (0 : I) 1, v t ∉ range u)
    (off : ∀ t ∈ Ioo (0 : I) 1, w t ∉ range u ∧ w t ∉ range v) :
    ThetaPaths u v w := by
  have uv := ends_only a b (fun _ h => inj h) (fun _ h => inj h) apart
  have uw := ends_only c d (fun _ h => inj h) (fun _ h => inj h) (fun t ht => (off t ht).1)
  refine ⟨cu, cv, cw, uv, ends_only (a.symm.trans c) (b.symm.trans d) ?_ ?_
    (fun t ht => (off t ht).2), c.symm, d.symm, ?_⟩
  · intro t eq
    exact ((uv.2.2 0 t (a.trans eq.symm)).resolve_right (fun h => zero_ne_one h.1)).2
  · intro t eq
    exact ((uv.2.2 1 t (b.trans eq.symm)).resolve_left (fun h => one_ne_zero h.1)).2
  · intro s t eq
    exact (uw.2.2 t s eq.symm).imp And.symm And.symm

variable {S : S2JordanSchoenfliesModel} {G : SimpleGraphFin} [TopologicalSpace S.Point]
variable {T : TopologicalS2Thrackle S G} {P : ParameterizedEdges T}
variable {D : PlanarDrawing P} {e : Fin G.numEdges} {r : ℝ}

private noncomputable def radial (A : KChart D e r) (x : Plane) : Path x (A.H 0) :=
  ⟨⟨fun t => A.H ((1 - (t : ℝ)) • A.H.symm x), by fun_prop⟩, by simp, by simp⟩

private theorem radial_inside (A : KChart D e r) {x : Plane}
    (level : tubeHeight (range (D.path e)) x = r) (t : I) (ht : 0 < t) :
    tubeHeight (range (D.path e)) (radial A x t) < r := by
  have lt : ‖A.H.symm (radial A x t)‖ < r := by
    change ‖A.H.symm (A.H ((1 - (t : ℝ)) • A.H.symm x))‖ < r
    rw [A.H.symm_apply_apply, norm_smul, (A.boundary x).mpr level, Real.norm_eq_abs,
      abs_of_nonneg (sub_nonneg.mpr t.2.2)]
    exact mul_lt_of_lt_one_left A.pos (sub_lt_self _ (show (0 : ℝ) < t from ht))
  exact ((A.inBand _).mp lt.le).lt_of_ne (mt (A.boundary _).mpr lt.ne)

private noncomputable def portion {f : I → Plane} (cf : Continuous f) (i j : I) :
    Path (f i) (f j) :=
  ⟨⟨f ∘ chordTime i j, cf.comp (chordTime_continuous ..)⟩, by simp, by simp⟩

end KLoop

open KLoop

variable {S : S2JordanSchoenfliesModel} {G : SimpleGraphFin} [TopologicalSpace S.Point]
variable {T : TopologicalS2Thrackle S G} {P : ParameterizedEdges T}
variable {D : PlanarDrawing P} {e : Fin G.numEdges} {r : ℝ}

/-- Complete the exterior excursion g by the middle and complementary
routes of f. Every positive shortening of the complementary route retains
the indicated outward directions at the two crossings. -/
theorem KChart.loop (A : KChart D e r) {f g : I → Plane} {i j : I}
    (cf : Continuous f) (inj : Function.Injective f)
    (extF : ∀ t, r ≤ tubeHeight (range (D.path e)) (f t))
    (f₀ : tubeHeight (range (D.path e)) (f 0) = r)
    (f₁ : tubeHeight (range (D.path e)) (f 1) = r)
    (hi : 0 < i) (ij : i < j) (hj : j < 1)
    (cg : Continuous g) (g₀ : g 0 = f i) (g₁ : g 1 = f j)
    (extG : ∀ t, r ≤ tubeHeight (range (D.path e)) (g t))
    (avoid : ∀ t ∈ Ioo (0 : I) 1, g t ∉ range f) :
    ∃ h : I → Plane, ThetaPaths (f ∘ chordTime i j) g h ∧
      (∀ {p : Plane} {s : I}, s ∈ Ioo 0 1 → StartsToward f i 0 p →
        StartsToward (h ∘ chordTime 0 s) 0 1 p) ∧
      (∀ {q : Plane} {s : I}, s ∈ Ioo 0 1 → StartsToward f j 1 q →
        StartsToward (h ∘ chordTime 1 s) 0 1 q) := by
  let a := (portion cf i 0).trans (radial A (f 0))
  let b := (portion cf j 1).trans (radial A (f 1))
  let h := a.trans b.symm
  refine ⟨h, ?_, ?_, ?_⟩
  · let R := fun p : Plane => p ∉ range (f ∘ chordTime i j) ∧ p ∉ range g
    have inside (p : Plane) (hp : tubeHeight (range (D.path e)) p < r) : R p := by
      constructor
      · rintro ⟨t, rfl⟩
        exact hp.not_ge (extF _)
      · rintro ⟨t, rfl⟩
        exact hp.not_ge (extG t)
    have outside {u : I} (out : u < i ∨ j < u) : R (f u) := by
      have notMem : u ∉ Icc i j := fun hu =>
        out.elim (fun lt => lt.not_ge hu.1) (fun lt => lt.not_ge hu.2)
      constructor
      · rintro ⟨t, eq⟩
        apply notMem
        have mem := chordTime_mem i j t
        rw [uIcc_of_le ij.le, inj eq] at mem
        exact mem
      · rintro ⟨t, eq⟩
        by_cases zero : t = 0
        · rw [zero, g₀] at eq
          exact notMem ((inj eq) ▸ left_mem_Icc.mpr ij.le)
        by_cases one : t = 1
        · rw [one, g₁] at eq
          exact notMem ((inj eq) ▸ right_mem_Icc.mpr ij.le)
        exact avoid t ⟨unitInterval.pos_iff_ne_zero.mpr zero, unitInterval.lt_one_iff_ne_one.mpr one⟩
          ⟨u, eq.symm⟩
    have left : ∀ t, 0 < t → R (a t) := by
      apply trans_after
      · intro t ht
        have early := (chordTime_anti i 0).mpr hi ht
        rw [chordTime_zero] at early
        exact outside (.inl early)
      · exact fun t ht => inside _ (radial_inside A f₀ t ht)
    have right : ∀ t, 0 < t → R (b t) := by
      apply trans_after
      · intro t ht
        have late := (chordTime_mono j 1).mpr hj ht
        rw [chordTime_zero] at late
        exact outside (.inr late)
      · exact fun t ht => inside _ (radial_inside A f₁ t ht)
    refine KLoop.complete (cf.comp (chordTime_continuous ..)) cg h.continuous
      (inj.comp (chordTime_injective ij.ne)) (by simp [g₀]) (by simp [g₁])
      (by simp) (by simp) ?_ (through a b left right)
    rintro t ht ⟨s, eq⟩
    exact avoid t ht ⟨_, eq⟩
  · intro p s hs ray
    have first : StartsToward (portion cf i 0) 0 1 p :=
      ray.subchord right_mem_uIcc hi.ne
    have start := trans_start a b.symm (trans_start _ _ first)
    exact start.subchord (mem_uIcc.mpr (.inl (Ioo_subset_Icc_self hs))) hs.1.ne'
  · intro q s hs ray
    have first : StartsToward (portion cf j 1) 0 1 q :=
      ray.subchord right_mem_uIcc hj.ne'
    have start : StartsToward h.symm 0 1 q := by
      rw [show h = a.trans b.symm from rfl, Path.trans_symm, Path.symm_symm]
      exact trans_start b a.symm (trans_start _ _ first)
    exact (reverse_start h start).subchord
      (mem_uIcc.mpr (.inr (Ioo_subset_Icc_self hs))) hs.2.ne

end Db666.D2Geometry

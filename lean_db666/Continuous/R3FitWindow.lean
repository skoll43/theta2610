import R3WindowSite
import R3Extensions

/-!
# Turning a framed window into a neighborhood and a fit

The radius-four sublevel in the square chart is the exact closed
window. Its first and last visits therefore agree with the given
interval ends. Compactness supplies a larger radius that still excludes
the other edges and every original endpoint.
-/

open Set Filter Topology
open scoped unitInterval

namespace Db666.R3.Window

open D2Geometry D2Plane SphereReduction Theta2610Encoder Template

variable {U : Drawing} {A : Chart U} {t : Triple} {ht : t.Valid} {J : Plane ≃ₜ Plane}

private theorem larger_radius (S : Square A ht)
    (out : ∀ e : Edge, t.Outside e → ∀ s : I, 4 < ‖S.F (A.path e s)‖)
    (ends : ∀ e : Edge, ∀ s : I, s = 0 ∨ s = 1 → 4 < ‖S.F (A.path e s)‖) :
    ∃ R : ℝ, 4 < R ∧
      (∀ e : Edge, t.Outside e → ∀ s : I, R < ‖S.F (A.path e s)‖) ∧
      ∀ e : Edge, ∀ s : I, s = 0 ∨ s = 1 → R < ‖S.F (A.path e s)‖ := by
  have ext : ∀ᶠ R : ℝ in 𝓝[>] 4, ∀ e : Edge, t.Outside e →
      ∀ s : I, R < ‖S.F (A.path e s)‖ := by
    refine eventually_all.mpr fun e => eventually_imp_distrib_left.mpr fun he => ?_
    obtain ⟨x,_,least⟩ := isCompact_univ.exists_isMinOn univ_nonempty
      (S.F.continuous.comp (A.continuous e)).norm.continuousOn
    filter_upwards [Ioo_mem_nhdsGT (out e he x)] with R hR s
    exact hR.2.trans_le (least (mem_univ s))
  have pts : ∀ᶠ R : ℝ in 𝓝[>] 4, ∀ e : Edge, ∀ s : I, s = 0 ∨ s = 1 →
      R < ‖S.F (A.path e s)‖ := by
    refine eventually_all.mpr fun e => ?_
    filter_upwards [Ioo_mem_nhdsGT (ends e 0 (.inl rfl)),
      Ioo_mem_nhdsGT (ends e 1 (.inr rfl))] with R a b s hs
    rcases hs with rfl | rfl
    · exact a.2
    · exact b.2
  exact ((eventually_mem_nhdsWithin : ∀ᶠ R : ℝ in 𝓝[>] 4, R ∈ Ioi (4:ℝ)).and
    (ext.and pts)).exists

theorem fit_neighborhood (W : Window A t J) (S : Square A ht)
    (frame : ∀ z : Plane, ‖S.F (J z)‖ ≤ 4 ↔ ‖z‖ ≤ 4)
    (out : ∀ e : Edge, t.Outside e → Disjoint (range (A.path e)) (J '' Metric.closedBall 0 4))
    (ends : ∀ e : Edge, ∀ s : I, s = 0 ∨ s = 1 →
      A.path e s ∉ J '' Metric.closedBall 0 4) :
    ∃ N : Neighborhood A ht, N.square = S ∧ ∃ H : Fit N.cuts N.R, H.J = J ∧ H.b = true := by
  have image (x : Plane) : ‖S.F x‖ ≤ 4 ↔ x ∈ J '' Metric.closedBall 0 4 := by
    obtain ⟨z,rfl⟩ := J.surjective x
    rw [frame, J.injective.mem_set_image, mem_closedBall_zero_iff]
  have far (e : Edge) (he : t.Outside e) (s : I) : 4 < ‖S.F (A.path e s)‖ :=
    lt_of_not_ge fun low => disjoint_left.mp (out e he) (mem_range_self s) ((image _).mp low)
  have pts (e : Edge) (s : I) (hs : s = 0 ∨ s = 1) : 4 < ‖S.F (A.path e s)‖ :=
    lt_of_not_ge fun low => ends e s hs ((image _).mp low)
  obtain ⟨R,gt,ext,ep⟩ := larger_radius S far pts
  obtain ⟨T⟩ := S.sixEnds (by norm_num) pts
  have inside (i : Strand) (s : I) :
      ‖S.F (A.path (label t i) s)‖ ≤ 4 ↔ s ∈ Icc (W.lo i) (W.hi i) :=
    (image _).trans (W.inside i s)
  have lo (i : Strand) : T.lo i = W.lo i := by
    apply le_antisymm _ (((inside i _).mp (T.left_level i).le).1)
    exact le_of_not_gt fun lt => (T.first i _ lt).not_ge
      ((inside i _).mpr (left_mem_Icc.mpr (W.ordered i).le))
  have hi (i : Strand) : T.hi i = W.hi i := by
    apply le_antisymm (((inside i _).mp (T.right_level i).le).2)
    exact le_of_not_gt fun lt => (T.last i _ lt).not_ge
      ((inside i _).mpr (right_mem_Icc.mpr (W.ordered i).le))
  have mid (i : Strand) (s : I) (hs : s ∈ Icc (T.lo i) (T.hi i)) :
      ‖S.F (A.path (label t i) s)‖ < R := by
    rw [lo,hi] at hs
    exact ((inside i s).mpr hs).trans_lt gt
  have central (i : Strand) :
      J '' range (strand true i) = A.path (label t i) '' Icc (T.lo i) (T.hi i) := by
    rw [lo,hi,W.central]
  let N : Neighborhood A ht := ⟨S,4,R,gt,T,ext,ep,mid⟩
  let H : Fit T R := ⟨J,true,central,
    fun x hx => ((frame x).mpr (mem_ball_zero_iff.mp hx).le).trans_lt gt,
    fun i d u hu inWindow => (T.outside i d u hu).not_ge ((image _).mpr inWindow)⟩
  exact ⟨N,rfl,H,rfl,rfl⟩

end Db666.R3.Window

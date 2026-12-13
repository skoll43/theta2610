import R3Replacement

/-!
# The replacement paths determined by one square site

An input chart and six exterior arms suffice to specify the new
arcs. Their parametrizations use the original clocks, including
when a clock runs backwards along its strand.
-/

open Set Filter Topology
open scoped unitInterval

namespace Db666.R3

open D2Geometry D2Plane SphereReduction Theta2610Encoder Template Template.Exterior

variable {U : Drawing} {A : Chart U} {t : Triple}

structure Site (t : Triple) (A : Chart U) where
  J : Plane ≃ₜ Plane
  E : Exterior J
  b : Bool
  tick : Strand → I ≃ₜ I
  direction : ∀ i, StrictMono (tick i) ∨ StrictAnti (tick i)
  before : ∀ i s, A.path (label t i) (tick i s) = E.path b i s
  avoids : ∀ e, t.Outside e → Disjoint (range (A.path e)) (J '' Metric.ball 0 4)

namespace Site

variable (W : Site t A) {e f : Edge}

include W in
theorem label_injective : Function.Injective (label t) := by
  intro i j eq
  by_contra ne
  obtain ⟨s,hs⟩ := (W.tick j).surjective (W.tick i 0)
  have hit : W.E.path W.b i 0 = W.E.path W.b j s := by
    rw [← W.before, ← W.before, eq, hs]
  exact (clock_interior W.b i j).1.ne ((W.E.meet_iff W.b ne _ _).mp hit).1

noncomputable def path (e : Edge) : I → Plane := by
  classical
  exact if hi : ∃ i, e = label t i then
    W.E.path (!W.b) hi.choose ∘ (W.tick hi.choose).symm
  else A.path e

theorem fixed (e : Edge) (out : t.Outside e) : A.path e = W.path e := by
  have off : ¬ ∃ i, e = label t i := by
    rintro ⟨i,eq⟩
    cases i
    · exact out.1 eq
    · exact out.2.1 eq
    · exact out.2.2 eq
  rw [path, dite_eq_right off]

theorem path_label (i : Strand) :
    W.path (label t i) = W.E.path (!W.b) i ∘ (W.tick i).symm := by
  have found : ∃ j, label t i = label t j := ⟨i,rfl⟩
  rw [path, dite_eq_left found, ← W.label_injective found.choose_spec]

theorem after (i : Strand) (s : I) :
    W.path (label t i) (W.tick i s) = W.E.path (!W.b) i s := by
  rw [W.path_label, Function.comp_apply, Homeomorph.symm_apply_apply]

theorem path_slot (i : Strand) (s : I) :
    W.path (label t i) (W.tick i (slot s)) = W.J (strand (!W.b) i s) := by
  rw [W.after, Exterior.path_slot]

theorem continuous (e : Edge) : Continuous (W.path e) := by
  rcases label_cases t e with out|⟨i,rfl⟩
  · rw [← W.fixed e out]
    exact A.continuous e
  rw [W.path_label]
  exact (W.E.path (!W.b) i).continuous.comp (W.tick i).symm.continuous

theorem injective (e : Edge) : Function.Injective (W.path e) := by
  rcases label_cases t e with out|⟨i,rfl⟩
  · rw [← W.fixed e out]
    exact A.injective e
  rw [W.path_label]
  exact (W.E.path_injective (!W.b) i).comp (W.tick i).symm.injective

noncomputable def arc (e : Edge) : Concrete.SimpleArc where
  path := ((↑) : Plane → Sphere) ∘ W.path e
  continuous := OnePoint.continuous_coe.comp (W.continuous e)
  injective := OnePoint.coe_injective.comp (W.injective e)

theorem inside_iff {i j : Strand} (ne : i ≠ j) (s u : I) :
    W.path (label t i) s = W.path (label t j) u ↔
      s = W.tick i (clock (!W.b) i j) ∧ u = W.tick j (clock (!W.b) i j) := by
  rw [W.path_label, W.path_label, Function.comp_apply, Function.comp_apply,
    W.E.meet_iff _ ne, Homeomorph.symm_apply_eq, Homeomorph.symm_apply_eq]

theorem outside_iff (out : t.Outside e ∨ t.Outside f) (s u : I) :
    W.path e s = W.path f u ↔ A.path e s = A.path f u := by
  have one {x y : Edge} (hy : t.Outside y) (a b : I) :
      W.path x a = W.path y b ↔ A.path x a = A.path y b := by
    rw [← W.fixed y hy]
    rcases label_cases t x with hx|⟨i,rfl⟩
    · rw [← W.fixed x hx]
    obtain ⟨v,rfl⟩ := (W.tick i).surjective a
    rw [W.after, W.before]
    exact (W.E.exterior_meeting _ (W.avoids y hy) W.b i v b).1.symm
  rcases out with he | hf
  · exact eq_comm.trans ((one he u s).trans eq_comm)
  · exact one hf s u

theorem tick_interior (i : Strand) {x : I} (hx : x ∈ Ioo (0 : I) 1) :
    W.tick i x ∈ Ioo (0 : I) 1 := by
  rcases W.direction i with inc | dec
  · exact ⟨unitInterval.nonneg'.trans_lt (inc hx.1), (inc hx.2).trans_le unitInterval.le_one'⟩
  · exact ⟨unitInterval.nonneg'.trans_lt (dec hx.2), (dec hx.1).trans_le unitInterval.le_one'⟩

private theorem near_center (b : Bool) (i : Strand) {x : I} (hx : |abscissa x| < 3) :
    strand b i x ∈ Metric.ball (0 : Plane) (7/2) := by
  rw [mem_ball_zero_iff, strand, Prod.norm_def, max_lt_iff, Real.norm_eq_abs, Real.norm_eq_abs]
  have small : |abscissa x| < 7/2 := by linarith
  refine ⟨small, ?_⟩
  cases i
  · exact small
  · simpa only [Template.height, abs_neg] using small
  · have nonneg : 0 ≤ roof (abscissa x) := le_min zero_le_one (le_max_left ..)
    have bound : roof (abscissa x) ≤ 1 := min_le_left ..
    cases b <;> simp only [Template.height, phase, Bool.false_eq_true, ↓reduceIte, neg_mul, one_mul,
      abs_neg, abs_of_nonneg nonneg] <;> linarith

/-- Both copies of any displaced point lie strictly inside a common
square, leaving a collar around its boundary and both edge endpoints. -/
theorem changed {s : I} (ne : A.path e s ≠ W.path e s) :
    s ∈ Ioo (0 : I) 1 ∧ A.path e s ∈ W.J '' Metric.ball 0 (7/2) ∧
      W.path e s ∈ W.J '' Metric.ball 0 (7/2) := by
  rcases label_cases t e with out|⟨i,rfl⟩
  · exact (ne (congrFun (W.fixed _ out) s)).elim
  obtain ⟨x,rfl⟩ := (W.tick i).surjective s
  rw [W.before, W.after] at ne ⊢
  rcases slot_cases x with ⟨q,u,_,rfl⟩ | ⟨u,rfl⟩
  · rw [path_side, path_side] at ne
    exact (ne rfl).elim
  rw [Exterior.path_slot, Exterior.path_slot] at ne ⊢
  have small : |abscissa u| < 3 := lt_of_not_ge fun h =>
    ne (congrArg W.J (Template.fixed W.b i h))
  have mid : u ∈ Ioo (0 : I) 1 := by
    refine ⟨unitInterval.pos_iff_ne_zero.mpr ?_, unitInterval.lt_one_iff_ne_one.mpr ?_⟩
    all_goals rintro rfl; norm_num [abscissa] at small
  exact ⟨W.tick_interior i ⟨unitInterval.nonneg'.trans_lt (slot_strict mid.1),
    (slot_strict mid.2).trans_le unitInterval.le_one'⟩, ⟨_,near_center _ _ small,rfl⟩,
    ⟨_,near_center _ _ small,rfl⟩⟩

theorem start (e : Edge) : W.path e 0 = A.path e 0 := by
  by_contra ne
  exact lt_irrefl _ (W.changed (Ne.symm ne)).1.1

theorem finish (e : Edge) : W.path e 1 = A.path e 1 := by
  by_contra ne
  exact lt_irrefl _ (W.changed (Ne.symm ne)).1.2

theorem fixed_point {s : I} (out : A.path e s ∉ W.J '' Metric.ball 0 (7/2)) :
    A.path e s = W.path e s := by
  by_contra ne
  exact out (W.changed ne).2.1

theorem fixed_point' {s : I} (out : W.path e s ∉ W.J '' Metric.ball 0 (7/2)) :
    A.path e s = W.path e s := by
  by_contra ne
  exact out (W.changed ne).2.2

theorem germ {s : I} (out : A.path e s ∉ W.J '' Metric.ball 0 4) :
    A.path e =ᶠ[𝓝 s] W.path e := by
  have closed : IsClosed (W.J '' Metric.closedBall 0 (7/2)) :=
    W.J.isClosedMap _ Metric.isClosed_closedBall
  have far : A.path e s ∉ W.J '' Metric.closedBall 0 (7/2) :=
    fun h => out (image_mono (Metric.closedBall_subset_ball (by norm_num)) h)
  filter_upwards [(A.continuous e).continuousAt.eventually (closed.isOpen_compl.mem_nhds far)]
    with u hu
  exact W.fixed_point fun h => hu (image_mono Metric.ball_subset_closedBall h)

end Site

end Db666.R3

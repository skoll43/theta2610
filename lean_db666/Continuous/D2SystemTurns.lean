import D2TurnStable
import D2ArcSystem

/-!
# The turns of a finite system of marked arcs

An arm starts at one mark and stops halfway to a consecutive mark. At a
given root these half-gaps meet only at time zero. A single uniform bound
controls all ordered triples, including triples with arms on the same edge.
-/

open Set Filter Topology
open scoped unitInterval

namespace Db666.D2Geometry.ArcSystem

open D2Plane

noncomputable section

variable {E : Type} (A : ArcSystem E)

/-- The initial mark is `gap.a` for `false` and `gap.b` for `true`. -/
structure Arm where
  gap : A.Gap
  side : Bool

namespace Arm

variable {A} (i : A.Arm)

instance [Finite E] : Finite A.Arm := by
  apply Finite.of_injective (fun j : A.Arm => (j.gap, j.side))
  rintro ⟨g, b⟩ ⟨h, c⟩ eq
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
  rfl

def start : I := if i.side then i.gap.b else i.gap.a

def stop : I := if i.side then i.gap.a else i.gap.b

theorem start_mem : i.start ∈ A.mesh i.gap.e := by
  unfold start
  split
  · exact i.gap.seq.2.1
  · exact i.gap.seq.1

theorem start_ne_stop : i.start ≠ i.stop := by
  unfold start stop
  split
  · exact i.gap.lt.ne'
  · exact i.gap.lt.ne

private theorem between (t : I) :
    AffineMap.lineMap (i.start : ℝ) (i.stop : ℝ) ((t : ℝ) / 2) ∈
      uIcc (i.start : ℝ) (i.stop : ℝ) := by
  rw [← segment_eq_uIcc]
  exact lineMap_mem_segment ℝ _ _ ⟨div_nonneg (unitInterval.nonneg t) (by norm_num),
    by linarith [unitInterval.le_one t]⟩

/-- Traverse the first half of the interval oriented from start to stop. -/
def time (t : I) : I :=
  ⟨AffineMap.lineMap (i.start : ℝ) (i.stop : ℝ) ((t : ℝ) / 2),
    uIcc_subset_Icc i.start.2 i.stop.2 (i.between t)⟩

theorem time_zero : i.time 0 = i.start := by
  apply Subtype.ext
  change AffineMap.lineMap (i.start : ℝ) (i.stop : ℝ) ((0 : ℝ) / 2) = _
  rw [zero_div, AffineMap.lineMap_apply_zero]

theorem time_continuous : Continuous i.time :=
  (AffineMap.lineMap_continuous.comp (continuous_subtype_val.div_const 2)).subtype_mk _

theorem time_injective : Function.Injective i.time := by
  intro s t eq
  apply Subtype.ext
  have h : (s : ℝ) / 2 = (t : ℝ) / 2 :=
    AffineMap.lineMap_injective ℝ (Subtype.coe_ne_coe.mpr i.start_ne_stop)
      (congrArg Subtype.val eq)
  linarith

theorem time_mem (t : I) : i.time t ∈ uIcc i.start i.stop :=
  mem_uIcc.mpr (mem_uIcc.mp (i.between t))

theorem time_gap (t : I) : i.time t ∈ Icc i.gap.a i.gap.b := by
  have h := i.time_mem t
  unfold start stop at h
  split at h
  · rwa [uIcc_comm, uIcc_of_le i.gap.lt.le] at h
  · rwa [uIcc_of_le i.gap.lt.le] at h

theorem time_open {t : I} (ne : t ≠ 0) : i.time t ∈ Ioo i.gap.a i.gap.b := by
  have pos : 0 < (t : ℝ) := unitInterval.pos_iff_ne_zero.mpr ne
  have h := lineMap_mem_openSegment ℝ (i.start : ℝ) (i.stop : ℝ)
    (show (t : ℝ) / 2 ∈ Ioo (0 : ℝ) 1 from
      ⟨half_pos pos, by linarith [unitInterval.le_one t]⟩)
  have o : openSegment ℝ (i.start : ℝ) (i.stop : ℝ) =
      Ioo (i.gap.a : ℝ) (i.gap.b : ℝ) := by
    unfold start stop
    split
    · rw [openSegment_symm, openSegment_eq_Ioo (show (i.gap.a : ℝ) < i.gap.b from i.gap.lt)]
    · exact openSegment_eq_Ioo i.gap.lt
  rw [o] at h
  exact h

def path (f : E → I → Plane) (t : I) : Plane := f i.gap.e (i.time t)

theorem path_zero (f : E → I → Plane) : i.path f 0 = f i.gap.e i.start := by
  rw [path, i.time_zero]

theorem continuous {f : E → I → Plane} (cf : ∀ e, Continuous (f e)) :
    Continuous (i.path f) :=
  (cf i.gap.e).comp i.time_continuous

theorem toward {f : E → I → Plane} {d : Plane}
    (h : StartsToward (f i.gap.e) i.start i.stop d) :
    StartsToward (i.path f) 0 1 d := by
  have tend : Tendsto i.time (𝓝 0) (𝓝 i.start) := by
    simpa only [i.time_zero] using i.time_continuous.tendsto 0
  filter_upwards [tend.eventually h] with t ht _ ne
  rw [i.path_zero]
  exact ht (i.time_mem t) (fun eq => ne (i.time_injective (eq.trans i.time_zero.symm)))

private theorem gap_ne {j : A.Arm} (ne : i ≠ j) (root : i.path A.f 0 = j.path A.f 0) :
    i.gap ≠ j.gap := by
  rw [i.path_zero, j.path_zero] at root
  obtain ⟨g, b⟩ := i
  obtain ⟨h, c⟩ := j
  intro eq
  change g = h at eq
  subst h
  have same := A.inj g.e root
  cases b <;> cases c
  · exact ne rfl
  · exact g.lt.ne same
  · exact g.lt.ne' same
  · exact ne rfl

theorem fork (j : A.Arm) (ne : i ≠ j) (root : i.path A.f 0 = j.path A.f 0) :
    Fork (i.path A.f) (j.path A.f) := by
  have diff := i.gap_ne ne root
  refine ⟨root, ?_⟩
  intro t u eq
  constructor
  · by_contra ht
    apply i.gap.excludes (i.time_open ht)
    change i.path A.f t ∈ i.gap.forbidden
    rw [eq]
    exact i.gap.other diff (j.time_gap u)
  · by_contra hu
    apply j.gap.excludes (j.time_open hu)
    change j.path A.f u ∈ j.gap.forbidden
    rw [← eq]
    exact j.gap.other diff.symm (i.time_gap t)

theorem tripod (j k : A.Arm) (ij : i ≠ j) (jk : j ≠ k) (ki : k ≠ i)
    (hij : i.path A.f 0 = j.path A.f 0) (hjk : j.path A.f 0 = k.path A.f 0) :
    Tripod (i.path A.f) (j.path A.f) (k.path A.f) :=
  ⟨i.continuous A.cont, j.continuous A.cont, k.continuous A.cont,
    i.fork j ij hij, j.fork k jk hjk, k.fork i ki (hij.trans hjk).symm⟩

private theorem transfer_fork (j : A.Arm) {f : E → I → Plane}
    (same : ∀ e d t u, f e t = f d u ↔ A.f e t = A.f d u)
    (a : Fork (i.path A.f) (j.path A.f)) : Fork (i.path f) (j.path f) :=
  ⟨(same _ _ _ _).mpr a.1, fun t u eq => a.2 t u ((same _ _ _ _).mp eq)⟩

theorem transfer_tripod (j k : A.Arm) {f : E → I → Plane}
    (cf : ∀ e, Continuous (f e))
    (same : ∀ e d t u, f e t = f d u ↔ A.f e t = A.f d u)
    (a : Tripod (i.path A.f) (j.path A.f) (k.path A.f)) :
    Tripod (i.path f) (j.path f) (k.path f) :=
  ⟨i.continuous cf, j.continuous cf, k.continuous cf, i.transfer_fork j same a.fg,
    j.transfer_fork k same a.gh, k.transfer_fork i same a.hf⟩

end Arm

def SameTurns (f : E → I → Plane) : Prop :=
  ∀ i j k : A.Arm, ∀ a : Tripod (i.path A.f) (j.path A.f) (k.path A.f),
    ∃ b : Tripod (i.path f) (j.path f) (k.path f), b.turn = a.turn

theorem stable_turns [Finite E] :
    ∃ ε : ℝ, 0 < ε ∧ ∀ f : E → I → Plane, (∀ e, Continuous (f e)) →
      (∀ e d t u, f e t = f d u ↔ A.f e t = A.f d u) →
      (∀ e t, dist (f e t) (A.f e t) < ε) → A.SameTurns f := by
  have all : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ i j k : A.Arm,
      ∀ a : Tripod (i.path A.f) (j.path A.f) (k.path A.f),
      ∀ f : E → I → Plane, ∀ b : Tripod (i.path f) (j.path f) (k.path f),
        (∀ e t, dist (f e t) (A.f e t) < ε) → b.turn = a.turn := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j =>
      eventually_all.mpr fun k => eventually_all.mpr fun a => ?_
    obtain ⟨δ, pos, stable⟩ := a.turn_stable
    filter_upwards [eventually_nhdsWithin_of_eventually_nhds (eventually_lt_nhds pos)]
      with ε lt f b close
    exact stable b (fun t => (close i.gap.e (i.time t)).trans lt)
      (fun t => (close j.gap.e (j.time t)).trans lt)
      (fun t => (close k.gap.e (k.time t)).trans lt)
  obtain ⟨ε, bound, pos⟩ := (all.and eventually_mem_nhdsWithin).exists
  refine ⟨ε, pos, ?_⟩
  intro f cf same close i j k a
  exact ⟨i.transfer_tripod j k cf same a, bound i j k a f _ close⟩

end

end Db666.D2Geometry.ArcSystem

import D2SystemTurns
import D2TripodGerm
import D2LocalFan

/-!
# From alternating arms to a polygonal fan

The hypotheses on the original system refer only to the turns of tripods
and positions of the marks. The one-sided velocities are extracted from
the new polygonal paths, including at their subdivision points.
-/

open Set Filter Topology
open scoped unitInterval

namespace Db666.D2Geometry.ArcSystem

open D2Plane

variable {E : Type}

/-- The four arms occur clockwise, and each passage through the marked
point pairs opposite arms, first the outgoing and then the incoming one. -/
def Alternates (A : ArcSystem E) (p : Plane) : Prop :=
  ∃ a : Fin 4 → A.Arm,
    (∀ i j k, i < j → j < k →
      ∃ tr : Tripod ((a i).path A.f) ((a j).path A.f) ((a k).path A.f), 0 < tr.turn) ∧
    ∀ e t, A.f e t = p → ∃ i j : Fin 4, j = i + 2 ∧
      (a i).gap.e = e ∧ (a i).start = t ∧ t < (a i).stop ∧
      (a j).gap.e = e ∧ (a j).start = t ∧ (a j).stop < t

variable {A : ArcSystem E} {F : E → I → Plane}

namespace Arm

/-- Velocity per unit of elapsed parameter, in the direction of the arm. -/
def Velocity (i : A.Arm) (F : E → I → Plane) (d : Plane) : Prop :=
  ∀ᶠ z in 𝓝 i.start, z ∈ uIcc i.start i.stop →
    F i.gap.e z = F i.gap.e i.start + |(z : ℝ) - i.start| • d

theorem velocity (i : A.Arm) (poly : ∀ e, Nonempty (Polyline (F e)))
    (inj : ∀ e, Function.Injective (F e)) : ∃ d, d ≠ 0 ∧ i.Velocity F d := by
  obtain ⟨P⟩ := poly i.gap.e
  rcases lt_or_gt_of_ne i.start_ne_stop with h | h
  · obtain ⟨w, hw, d, hd⟩ := P.right h
    have line (z : I) (hz : z ∈ Icc i.start w) :
        F i.gap.e z = F i.gap.e i.start + ((z : ℝ) - i.start) • d :=
      hd z hz
    refine ⟨d, ?_, ?_⟩
    · intro eq
      have atw := line w ⟨hw.1.le, le_rfl⟩
      rw [eq, smul_zero, add_zero] at atw
      exact hw.1.ne' (inj _ atw)
    · filter_upwards [Iio_mem_nhds hw.1] with z hz mem
      rw [uIcc_of_le h.le] at mem
      rw [abs_of_nonneg (sub_nonneg.mpr (show (i.start : ℝ) ≤ z from mem.1))]
      exact line z ⟨mem.1, le_of_lt hz⟩
  · obtain ⟨w, hw, d, hd⟩ := P.left h
    have line (z : I) (hz : z ∈ Icc w i.start) :
        F i.gap.e z = F i.gap.e i.start + ((i.start : ℝ) - z) • d :=
      hd z hz
    refine ⟨d, ?_, ?_⟩
    · intro eq
      have atw := line w ⟨le_rfl, hw.2.le⟩
      rw [eq, smul_zero, add_zero] at atw
      exact hw.2.ne (inj _ atw)
    · filter_upwards [Ioi_mem_nhds hw.2] with z hz mem
      rw [uIcc_comm, uIcc_of_le h.le] at mem
      rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (show (z : ℝ) ≤ i.start from mem.2))]
      exact line z ⟨le_of_lt hz, mem.2⟩

theorem Velocity.toward {i : A.Arm} {d : Plane} (h : i.Velocity F d) :
    StartsToward (i.path F) 0 1 d := by
  apply i.toward
  filter_upwards [h] with z hz mem ne
  refine ⟨|(z : ℝ) - i.start|, abs_pos.mpr (sub_ne_zero.mpr (Subtype.coe_ne_coe.mpr ne)), ?_⟩
  rw [hz mem, add_sub_cancel_left]

end Arm

theorem Alternates.localFan {p : Plane} (h : A.Alternates p)
    (poly : ∀ e, Nonempty (Polyline (F e))) (inj : ∀ e, Function.Injective (F e))
    (same : A.SameTurns F) (fix : ∀ e t, F e t = p ↔ A.f e t = p) :
    LocalFan F p := by
  obtain ⟨a, order, visits⟩ := h
  choose v ne vel using fun i => (a i).velocity poly inj
  refine ⟨v, ne, ?_, ?_⟩
  · intro i j k ij jk
    obtain ⟨tr, pos⟩ := order i j k ij jk
    obtain ⟨tr', eq⟩ := same _ _ _ tr
    apply (tr'.germ_turn (vel i).toward (vel j).toward (vel k).toward).mp
    rwa [eq]
  · intro e t hit
    obtain ⟨i, j, opp, ei, ti, lt, ej, tj, gt⟩ := visits e t ((fix e t).mp hit)
    refine ⟨i, j, opp, ?_⟩
    have right := vel i
    have left := vel j
    rw [Arm.Velocity, ei, ti, hit, uIcc_of_le lt.le] at right
    rw [Arm.Velocity, ej, tj, hit, uIcc_comm, uIcc_of_le gt.le] at left
    filter_upwards [right, left, Ioo_mem_nhds gt lt] with z hz hz' inside
    split
    · rename_i up
      have eq := hz ⟨up, inside.2.le⟩
      rwa [abs_of_nonneg (sub_nonneg.mpr (show (t : ℝ) ≤ z from up))] at eq
    · rename_i down
      have le := le_of_not_ge down
      have eq := hz' ⟨inside.1.le, le⟩
      rwa [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (show (z : ℝ) ≤ t from le))] at eq

end Db666.D2Geometry.ArcSystem

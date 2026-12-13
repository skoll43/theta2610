import R3Strip
import R3Fill

/-!
# An interpolation region in the upper half-plane

The small cap moves by H. Its lower edge is fixed and the other two
edges stay inside the larger cap. The outer boundary, including the
parts of the horizontal axis that connect the caps, stays fixed.
-/

open Set Filter Topology

namespace Db666.R3.Strip

open D2Plane

def core (r : ℝ) : Set Plane := {x | 0 ≤ x.2 ∧ cap x ≤ r}
def far (R : ℝ) : Set Plane := {x | x.2 ≤ 0 ∨ R ≤ cap x}
def band (r R : ℝ) : Set Plane := {x | gauge r R x ≤ 0}
noncomputable def moved (H : Plane ≃ₜ Plane) (r R : ℝ) (z : Plane) : ℝ :=
  max (-z.2) (max (cap z - R) (r - cap (H.symm z)))

structure Control (H : Plane ≃ₜ Plane) (r R : ℝ) : Prop where
  pos : 0 < r
  small : r < R / 2
  move : ∀ z, cap z ≤ r → cap (H z) < R / 2
  base : ∀ z, cap z ≤ r → z.2 = 0 → H z = z
  side : ∀ z, cap z ≤ r → (0 < (H z).2 ↔ 0 < z.2)
  axis : ∀ z, cap z ≤ r → ((H z).2 = 0 ↔ z.2 = 0)

variable {H : Plane ≃ₜ Plane} {r R : ℝ} {x y : Plane}

theorem cap_ct : Continuous cap := continuous_fst.abs.add continuous_snd.abs

theorem cap_bound (x : Plane) : ‖x‖ ≤ cap x := by
  rw [cap, Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs]
  exact max_le (le_add_of_nonneg_right (abs_nonneg _)) (le_add_of_nonneg_left (abs_nonneg _))

theorem closed_core (r : ℝ) : IsClosed (core r) :=
  (isClosed_le continuous_const continuous_snd).inter (isClosed_le cap_ct continuous_const)

theorem closed_far (R : ℝ) : IsClosed (far R) :=
  (isClosed_le continuous_snd continuous_const).union (isClosed_le continuous_const cap_ct)

theorem gauge_ct (r R : ℝ) : Continuous (gauge r R) :=
  continuous_snd.neg.max ((cap_ct.sub continuous_const).max (continuous_const.sub cap_ct))

theorem moved_ct (H : Plane ≃ₜ Plane) (r R : ℝ) : Continuous (moved H r R) :=
  continuous_snd.neg.max ((cap_ct.sub continuous_const).max
    (continuous_const.sub (cap_ct.comp H.symm.continuous)))

theorem band_iff : x ∈ band r R ↔ 0 ≤ x.2 ∧ cap x ≤ R ∧ r ≤ cap x := by
  simp [band,gauge,max_le_iff]

theorem moved_le : moved H r R x ≤ 0 ↔ 0 ≤ x.2 ∧ cap x ≤ R ∧ r ≤ cap (H.symm x) := by
  simp [moved,max_le_iff]

theorem rim_source : gauge r R x = 0 ↔ x ∈ band r R ∧ (x ∈ core r ∨ x ∈ far R) := by
  rw [band_iff, gauge, max_eq_iff]
  simp only [core,far,mem_ofPred]
  rcases le_total (cap x - R) (r - cap x) with a|a
  · rw [max_eq_right a]
    grind
  · rw [max_eq_left a]
    grind

theorem rim_target : moved H r R x = 0 ↔ moved H r R x ≤ 0 ∧
    (cap (H.symm x) ≤ r ∨ x ∈ far R) := by
  rw [moved_le,moved,max_eq_iff]
  simp only [far,mem_ofPred]
  rcases le_total (cap x - R) (r - cap (H.symm x)) with a|a
  · rw [max_eq_right a]
    grind
  · rw [max_eq_left a]
    grind

namespace Control

variable (c : Control H r R)
include c

theorem large : 0 < R := by linarith [c.pos,c.small]

theorem lt : r < R := by linarith [c.pos,c.small]

theorem nonneg (z : Plane) (hz : cap z ≤ r) : 0 ≤ (H z).2 ↔ 0 ≤ z.2 := by
  rw [le_iff_eq_or_lt, le_iff_eq_or_lt, c.side z hz, eq_comm, c.axis z hz, eq_comm]

theorem fixed (a : x ∈ core r) (b : x ∈ far R) : H x = x := by
  exact c.base _ a.2 (le_antisymm (b.resolve_right (not_le.mpr (a.2.trans_lt c.lt))) a.1)

theorem meet (a : x ∈ core r) (b : H x ∈ far R) : H x = x := by
  have neq := (c.move _ a.2).trans (half_lt_self c.large)
  have eq := le_antisymm (b.resolve_right neq.not_ge) ((c.nonneg x a.2).mpr a.1)
  exact c.base _ a.2 ((c.axis x a.2).mp eq)

theorem far_iff (b : y ∈ far R) : moved H r R y ≤ 0 ↔ y ∈ band r R := by
  rw [moved_le, band_iff]
  refine and_congr_right fun hy => and_congr_right fun _ => ?_
  constructor
  · intro h
    by_contra! lt
    have eq := H.symm_apply_eq.mpr (c.fixed ⟨hy,lt.le⟩ b).symm
    rw [eq] at h
    exact lt.not_ge h
  · intro h
    by_contra! lt
    have nn : 0 ≤ (H.symm y).2 := (c.nonneg _ lt.le).mp (by rwa [Homeomorph.apply_symm_apply])
    have eq := c.meet ⟨nn,lt.le⟩ (by rwa [Homeomorph.apply_symm_apply])
    rw [Homeomorph.apply_symm_apply] at eq
    rw [← eq] at lt
    exact lt.not_ge h

theorem on_core (a : x ∈ core r) : moved H r R (H x) ≤ 0 ↔ x ∈ band r R := by
  rw [moved_le,Homeomorph.symm_apply_apply,band_iff]
  have d := c.move x a.2
  exact ⟨fun h => ⟨a.1,a.2.trans c.lt.le,h.2.2⟩, fun h =>
    ⟨(c.nonneg x a.2).mpr a.1,(d.trans (half_lt_self c.large)).le,h.2.2⟩⟩

theorem exists_neg : (∃ z, gauge r R z < 0) ∧ ∃ z, moved H r R z < 0 := by
  let p : Plane := (0,R/2)
  have hp : 0 < p.2 := half_pos c.large
  have e : cap p = R/2 := by simp [cap,p,abs_of_pos (half_pos c.large)]
  have hi : cap p < R := e.trans_lt (half_lt_self c.large)
  have lo : r < cap (H.symm p) := by
    by_contra! le
    have d := c.move _ le
    rw [Homeomorph.apply_symm_apply,e] at d
    exact lt_irrefl _ d
  exact ⟨⟨p,max_lt (neg_neg_of_pos hp) (max_lt (sub_neg.mpr hi)
    (sub_neg.mpr (c.small.trans_eq e.symm)))⟩,
    ⟨p,max_lt (neg_neg_of_pos hp) (max_lt (sub_neg.mpr hi) (sub_neg.mpr lo))⟩⟩

end Control
end Db666.R3.Strip

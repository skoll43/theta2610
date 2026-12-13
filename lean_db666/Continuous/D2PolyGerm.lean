import D2Polyline
import D2Stars

/-!
# Local branches and endpoint directions of a polygonal edge

On either side of a contact the elapsed parameter gives a strictly
increasing scale. At an endpoint, any other sample on the same affine
interval determines the outgoing direction by positive rescaling.
-/

open Set Filter Topology
open scoped unitInterval

namespace Db666.D2Geometry

open D2Plane

variable {f : I → Plane}

theorem Polyline.branches (D : Polyline f) {g : I → Sphere} (hg : ∀ z, g z = (f z : Sphere))
    {t : I} {x : ℝ} (hx : f t = (x, 0)) :
    GraphBranch g t x (fun _ => 0) ∧ GraphBranch (α := Iᵒᵈ) g t x (fun _ => 0) := by
  constructor
  · rintro ⟨b, hb⟩
    obtain ⟨u, hu, d, line⟩ := D.right hb
    refine ⟨u, hu.1, d.1, d.2, fun z => (z : ℝ) - t,
      continuous_subtype_val.continuousAt.sub continuousAt_const, sub_self _, ?_, ?_⟩
    · intro a _ b _ h
      exact sub_lt_sub_right (show (a : ℝ) < b from h) _
    · intro z hz
      rw [hg, line z hz, hx]
  · rintro ⟨b, hb⟩
    obtain ⟨u, hu, d, line⟩ := D.left (t := t) (b := b) hb
    refine ⟨u, hu.2, d.1, d.2, fun z => (t : ℝ) - (OrderDual.ofDual z : I).val,
      ?_, sub_self _, ?_, ?_⟩
    · exact (show ContinuousAt (fun z : I => (t : ℝ) - z) t from
        continuousAt_const.sub continuous_subtype_val.continuousAt)
    · intro a _ b _ h
      exact sub_lt_sub_left (show (OrderDual.ofDual b : I).val < (OrderDual.ofDual a : I).val
        from h) _
    · intro z hz
      refine (hg (OrderDual.ofDual z)).trans (congrArg OnePoint.some ?_)
      simpa only [hx] using line (OrderDual.ofDual z) ⟨hz.2, hz.1⟩

def Neighbour (f : I → Plane) (t w : I) : Prop :=
  (t = 0 ∧ 0 < w ∧ LinearOn f 0 w) ∨ (t = 1 ∧ w < 1 ∧ LinearOn f w 1)

theorem Polyline.neighbour (D : Polyline f) {t : I} (ht : t = 0 ∨ t = 1) :
    ∃ w, Neighbour f t w := by
  rcases ht with rfl | rfl
  · obtain ⟨b, hb, start, pos⟩ := D.startBlock
    exact ⟨b.2, .inl ⟨rfl, pos, start ▸ D.linear b hb⟩⟩
  · obtain ⟨b, hb, stop, pos⟩ := D.endBlock
    exact ⟨b.1, .inr ⟨rfl, pos, stop ▸ D.linear b hb⟩⟩

private theorem interpolate {a b z t w : I} {x : ℝ} (line : LinearOn f a b)
    (ht : t ∈ Icc a b) (hw : w ∈ Icc a b) (hz : z ∈ Icc a b)
    (ne : (w : ℝ) - t ≠ 0) (hx : f t = (x, 0)) :
    f z = (x + (((z : ℝ) - t) / ((w : ℝ) - t)) * (f w - f t).1,
      (((z : ℝ) - t) / ((w : ℝ) - t)) * (f w - f t).2) := by
  obtain ⟨p, v, eq⟩ := line
  have coord (y d : ℝ) : y + (z : ℝ) * d = (y + (t : ℝ) * d) +
      (((z : ℝ) - t) / ((w : ℝ) - t)) * ((y + (w : ℝ) * d) - (y + (t : ℝ) * d)) := by
    rw [add_sub_add_left_eq_sub, ← sub_mul, ← mul_assoc, div_mul_cancel₀ _ ne]
    ring
  have h : f z = ((f t).1 + (((z : ℝ) - t) / ((w : ℝ) - t)) * (f w - f t).1,
      (f t).2 + (((z : ℝ) - t) / ((w : ℝ) - t)) * (f w - f t).2) := by
    rw [eq z hz, eq t ht, eq w hw]
    exact Prod.ext (coord _ _) (coord _ _)
  simpa only [hx, zero_add] using h

theorem Neighbour.ray {t w : I} (h : Neighbour f t w) {g : I → Sphere}
    (hg : ∀ z, g z = (f z : Sphere)) {x : ℝ} (hx : f t = (x, 0)) :
    LocalRay g t x (f w - f t) := by
  rcases h with ⟨rfl, hw, line⟩ | ⟨rfl, hw, line⟩
  · filter_upwards [Iio_mem_nhds hw] with z hz ne
    have hz' : ((0 : I) : ℝ) < z := unitInterval.nonneg'.lt_of_ne ne.symm
    have hw' := sub_pos.mpr (show ((0 : I) : ℝ) < w from hw)
    refine ⟨_, div_pos (sub_pos.mpr hz') hw', ?_⟩
    rw [hg, interpolate line (left_mem_Icc.mpr hw.le) (right_mem_Icc.mpr hw.le)
      ⟨unitInterval.nonneg', hz.le⟩ hw'.ne' hx]
  · filter_upwards [Ioi_mem_nhds hw] with z hz ne
    have hz' : (z : ℝ) < ((1 : I) : ℝ) := unitInterval.le_one'.lt_of_ne ne
    have hw' := sub_neg.mpr (show (w : ℝ) < ((1 : I) : ℝ) from hw)
    refine ⟨_, div_pos_of_neg_of_neg (sub_neg.mpr hz') hw', ?_⟩
    rw [hg, interpolate line (right_mem_Icc.mpr hw.le) (left_mem_Icc.mpr hw.le)
      ⟨hz.le, unitInterval.le_one'⟩ hw'.ne hx]

end Db666.D2Geometry

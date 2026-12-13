import D2Alternates
import Db666Verify.D2Orientation

/-!
# D2-01. Recovering crossing signs from oriented frames

At each crossing, the two outgoing rays are expressed in one common frame.
A positive change of coordinates preserves the determinant sign. When the
cut ray is horizontal in the new coordinates, the side of the outgoing
residual ray determines the opposite, incoming bank in `Switch`.
-/

open Set Filter Topology
open scoped unitInterval

namespace Db666.D2Geometry

open D2Plane

noncomputable section

def det (p q : Plane) : ℝ := p.1 * q.2 - p.2 * q.1

theorem det_swap (p q : Plane) : det p q = -det q p := by
  unfold det
  ring

structure Frames (G : SimpleGraphFin) where
  ray : Fin G.numEdges → Fin G.numEdges → Plane
  transverse : ∀ f e, G.mustCross f e = true → det (ray f e) (ray e f) ≠ 0

variable {G : SimpleGraphFin}

def Frames.sign (F : Frames G) (f e : Fin G.numEdges) : Bool :=
  decide (0 < det (F.ray f e) (F.ray e f))

theorem Frames.antisymm (F : Frames G) (f e : Fin G.numEdges)
    (h : G.mustCross f e = true) : F.sign f e = !(F.sign e f) := by
  rw [sign, sign, det_swap (F.ray e f)]
  rcases lt_or_gt_of_ne (F.transverse f e h) with neg | pos
  · simp [neg, neg.not_gt]
  · simp [pos, pos.not_gt]

/-- A linear coordinate change with strictly positive determinant. -/
structure PositiveFrame where
  row1 : Plane
  row2 : Plane
  positive : 0 < det row1 row2

def PositiveFrame.map (L : PositiveFrame) (p : Plane) : Plane :=
  (L.row1.1 * p.1 + L.row1.2 * p.2, L.row2.1 * p.1 + L.row2.2 * p.2)

theorem PositiveFrame.det_map (L : PositiveFrame) (p q : Plane) :
    det (L.map p) (L.map q) = det L.row1 L.row2 * det p q := by
  simp only [det, map]
  ring

theorem PositiveFrame.det_map_pos_iff (L : PositiveFrame) (p q : Plane) :
    0 < det (L.map p) (L.map q) ↔ 0 < det p q := by
  rw [L.det_map, mul_pos_iff_of_pos_left L.positive]

private theorem horizontal_sign {u v : ℝ} {forward s b : Bool}
    (nonzero : u * v ≠ 0) (direction : 0 < u ↔ forward = true)
    (side : 0 < v ↔ (!s) = true) (pos : 0 < u * v ↔ (!b) = true) :
    s = D2Orientation.along forward b := by
  unfold D2Orientation.along
  rcases lt_or_gt_of_ne (left_ne_zero_of_mul nonzero) with hu | hu
  · rw [ite_eq_right (fun h => hu.not_gt (direction.mpr h))]
    have hs : ¬0 < v ↔ s = true := by rw [side]; simp
    apply Bool.eq_iff_iff.mpr
    rw [← hs, ← pos]
    rcases lt_or_gt_of_ne (right_ne_zero_of_mul nonzero) with hv | hv
    · exact iff_of_true hv.not_gt (mul_pos_of_neg_of_neg hu hv)
    · exact iff_of_false (not_not.mpr hv) (mul_neg_of_neg_of_pos hu hv).not_gt
  · rw [ite_eq_left (direction.mp hu)]
    apply Bool.not_inj
    apply Bool.eq_iff_iff.mpr
    rw [← side, ← pos, mul_pos_iff_of_pos_left hu]

/-- The outgoing branch may use any positive scale in the straight chart.
Only its direction, the cut orientation and the local switch enter the proof. -/
theorem Frames.switch (F : Frames G) {f e : Fin G.numEdges} (hc : G.mustCross e f = true)
    {g : I → Sphere} {t : I} {x : ℝ} {forward : Bool} (mid : 0 < t ∧ t < 1)
    (L : PositiveFrame) (horizontal : (L.map (F.ray e f)).2 = 0)
    (direction : 0 < (L.map (F.ray e f)).1 ↔ forward = true)
    (outgoing : ∀ᶠ z in 𝓝 t, t < z → ∃ a : ℝ, 0 < a ∧
      g z = ((x + a * (L.map (F.ray f e)).1, a * (L.map (F.ray f e)).2) : Plane))
    {s : Bool} (sw : Switch g t s) : s = D2Orientation.along forward (F.sign f e) := by
  unfold Switch at sw
  obtain ⟨w, htw, h⟩ := exists_Ico_subset_of_mem_nhds (inter_mem outgoing sw) ⟨1, mid.2⟩
  obtain ⟨z, htz, hzw⟩ := exists_between htw
  obtain ⟨ray, switchAt⟩ := h (show z ∈ Ico t w from ⟨htz.le, hzw⟩)
  obtain ⟨a, ha, eq⟩ := ray htz
  have side := switchAt htz.ne'
  rw [ite_eq_right htz.not_gt, eq, upper_coe_iff, mul_pos_iff_of_pos_left ha] at side
  have nz : det (L.map (F.ray e f)) (L.map (F.ray f e)) ≠ 0 := by
    rw [L.det_map]
    exact mul_ne_zero L.positive.ne' (F.transverse e f hc)
  have pos : 0 < det (L.map (F.ray e f)) (L.map (F.ray f e)) ↔
      (!(F.sign f e)) = true := by
    rw [← F.antisymm e f hc, L.det_map_pos_iff, sign, decide_eq_true_eq]
  simp only [det, horizontal, zero_mul, sub_zero] at nz pos
  exact horizontal_sign nz direction side pos

end

end Db666.D2Geometry

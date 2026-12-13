import D2Perimeter

/-!
Each bank or hub sector is a horizontal closed interval. Each end cap
joins two such intervals along a vertical side, meeting both at corners.
-/

namespace Db666.D2Plane

open Set

private def piece (s : Set Plane) : Prop := IsConnected s ∧ IsCompact s

private theorem bank (a b y : ℝ) (h : a ≤ b) :
    piece {p | p.1 ∈ Icc a b ∧ p.2 = y} := by
  change piece (Icc a b ×ˢ ({y} : Set ℝ))
  exact ⟨(isConnected_Icc h).prod isConnected_singleton,
    isCompact_Icc.prod isCompact_singleton⟩

private theorem cap (a b x r y z : ℝ) (hx : x ∈ Icc a b)
    (hy : y ∈ Icc (-r) r) (hz : z ∈ Icc (-r) r) :
    piece ({p | p.1 ∈ Icc a b ∧ p.2 = y} ∪ {p | p.1 = x ∧ p.2 ∈ Icc (-r) r} ∪
      {p | p.1 ∈ Icc a b ∧ p.2 = z}) := by
  have side : piece {p | p.1 = x ∧ p.2 ∈ Icc (-r) r} := by
    change piece (({x} : Set ℝ) ×ˢ Icc (-r) r)
    exact ⟨isConnected_singleton.prod (isConnected_Icc (hy.1.trans hy.2)),
      isCompact_singleton.prod isCompact_Icc⟩
  have first := bank a b y (hx.1.trans hx.2)
  have last := bank a b z (hx.1.trans hx.2)
  refine ⟨IsConnected.union ?_ (IsConnected.union ?_ first.1 side.1) last.1,
    (first.2.union side.2).union last.2⟩
  · exact ⟨(x, z), Or.inr ⟨rfl, hz⟩, hx, rfl⟩
  · exact ⟨(x, y), ⟨hx, rfl⟩, rfl, hy⟩

private theorem plane_piece (r : ℝ) (hr : 0 < r) (hr' : r < 1 / 2) (i : Fin 8) :
    piece (planeStretch r i) := by
  have h : -r ≤ r := by linarith
  have left : -1 + r ≤ -r := by linarith
  have right : r ≤ 1 - r := by linarith
  have ht := right_mem_Icc.mpr h
  have hb := left_mem_Icc.mpr h
  have indices : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by
    omega
  rcases indices with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact bank _ _ r left
  · exact bank _ _ r h
  · exact bank _ _ r right
  · exact cap (1 - r) (1 + r) (1 + r) r r (-r) (right_mem_Icc.mpr (by linarith)) ht hb
  · exact bank _ _ (-r) right
  · exact bank _ _ (-r) h
  · exact bank _ _ (-r) left
  · exact cap (-1 - r) (-1 + r) (-1 - r) r (-r) r (left_mem_Icc.mpr (by linarith)) hb ht

theorem stretch_connected (r : ℝ) (hr : 0 < r) (hr' : r < 1 / 2) (i : Fin 8) :
    IsConnected (stretch r i) :=
  (plane_piece r hr hr' i).1.image _ OnePoint.continuous_coe.continuousOn

theorem stretch_compact (r : ℝ) (hr : 0 < r) (hr' : r < 1 / 2) (i : Fin 8) :
    IsCompact (stretch r i) :=
  (plane_piece r hr hr' i).2.image OnePoint.continuous_coe

end Db666.D2Plane

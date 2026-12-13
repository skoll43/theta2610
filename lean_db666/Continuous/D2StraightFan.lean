import D2LocalFan
import D2FanMap

/-!
# Straightening a local fan in a finite family of curves

Only the behavior on the four rays is needed near the marked point.
Compactness lets us choose a common radius so that every parameter
mapping into the closed ball has a neighborhood on those rays.
-/

open Set Filter Topology
open scoped unitInterval

namespace Db666.D2Geometry

open D2Plane

namespace LocalFan

private def OnRays (v : Fin 4 → Plane) (p : Plane) (f : I → Plane) (u : I) : Prop :=
  ∃ (t : I) (i j : Fin 4), ∀ᶠ z in 𝓝 u, f z = p +
    (if t ≤ z then ((z : ℝ) - t) • v i else ((t : ℝ) - z) • v j)

private theorem near_rays {f : I → Plane} (cf : Continuous f) {v : Fin 4 → Plane} {p : Plane}
    (center : ∀ t, f t = p → ∃ i j : Fin 4, j = i + 2 ∧
      ∀ᶠ z in 𝓝 t, f z = p +
        (if t ≤ z then ((z : ℝ) - t) • v i else ((t : ℝ) - z) • v j)) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ u, dist (f u) p ≤ δ → OnRays v p f u := by
  let U := {u | OnRays v p f u}
  have off : p ∉ f '' (interior U)ᶜ := by
    rintro ⟨t, ht, eq⟩
    apply ht
    apply mem_interior_iff_mem_nhds.mpr
    obtain ⟨i, j, _, h⟩ := center t eq
    filter_upwards [eventually_eventually_nhds.mpr h] with u hu
    exact ⟨t, i, j, hu⟩
  have closed : IsClosed (f '' (interior U)ᶜ) :=
    (isOpen_interior.isClosed_compl.isCompact.image cf).isClosed
  obtain ⟨η, pos, sub⟩ := Metric.mem_nhds_iff.mp (closed.isOpen_compl.mem_nhds off)
  filter_upwards [Ioo_mem_nhdsGT pos] with δ hδ u hu
  by_contra n
  exact sub (Metric.mem_ball.mpr (hu.trans_lt hδ.2)) ⟨u, fun h => n (interior_subset h), rfl⟩

private theorem continuous_branches {v : Fin 4 → Plane} {H : Plane → Plane}
    (ray : ∀ i, ContinuousOn (fun s : ℝ => H (s • v i)) (Ici 0)) (i j : Fin 4) (t : I) :
    Continuous (fun z : I =>
      H (if t ≤ z then ((z : ℝ) - t) • v i else ((t : ℝ) - z) • v j)) := by
  have ch (k : Fin 4) : Continuous (fun s : ℝ => H (max 0 s • v k)) :=
    (ray k).comp_continuous (show Continuous (fun s : ℝ => max 0 s) by fun_prop)
      fun s => le_max_left (0 : ℝ) s
  have left := (ch i).comp (show Continuous (fun z : I => (z : ℝ) - t) by fun_prop)
  have right := (ch j).comp (show Continuous (fun z : I => (t : ℝ) - z) by fun_prop)
  have whole := Continuous.if_le left right (continuous_const (y := t)) continuous_id
    (by intro z hz; change t = z at hz; subst z; simp)
  apply whole.congr
  intro z
  dsimp
  split
  · rename_i le
    rw [max_eq_right (sub_nonneg.mpr (show (t : ℝ) ≤ z from le))]
  · rename_i n
    rw [max_eq_right (sub_nonneg.mpr (show (z : ℝ) ≤ t from le_of_not_ge n))]

private theorem opposite {w : Fin 4 → Plane} (w2 : w 2 = -w 0) (w3 : w 3 = -w 1)
    (i : Fin 4) : w (i + 2) = -w i := by
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 by omega) with rfl | rfl | rfl | rfl
  · exact w2
  · exact w3
  · change w 0 = -w 2
    rw [w2, neg_neg]
  · change w 1 = -w 3
    rw [w3, neg_neg]

theorem straighten {E : Type} [Finite E] {F : E → I → Plane} {p : Plane}
    (h : LocalFan F p) (cf : ∀ e, Continuous (F e)) {ε : ℝ} (pos : 0 < ε) :
    ∃ G : E → I → Plane, (∀ e, Continuous (G e)) ∧
      (∀ e d t u, G e t = G d u ↔ F e t = F d u) ∧
      (∀ e t, dist (G e t) (F e t) < ε) ∧
      (∀ e t, ε ≤ dist (F e t) p → G e t = F e t) ∧
      (∀ e t, F e t = p → G e t = p ∧ ∃ a b : Plane, ∀ᶠ z in 𝓝 t,
        G e z = (a.1 + (z : ℝ) * b.1, a.2 + (z : ℝ) * b.2)) := by
  obtain ⟨v, ne, order, center⟩ := h
  have near : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ e t, dist (F e t) p ≤ δ → OnRays v p (F e) t :=
    eventually_all.mpr fun e => near_rays (cf e) (center e)
  have small : ∀ᶠ δ in 𝓝[>] (0 : ℝ), δ ∈ Ioo 0 (ε / 2) := Ioo_mem_nhdsGT (half_pos pos)
  obtain ⟨δ, hδ, land⟩ := (small.and near).exists
  obtain ⟨H, zero, fixed, inside, injective, ray, w, w2, w3, aff⟩ :=
    fan_map v ne order hδ.1
  let G := fun e t => p + H (F e t - p)
  have stays (e t) (far : δ ≤ dist (F e t) p) : G e t = F e t := by
    rw [dist_eq_norm] at far
    dsimp [G]
    rw [fixed _ far, add_sub_cancel]
  have domain (e t) : δ ≤ ‖F e t - p‖ ∨ ∃ i, ∃ s : ℝ, 0 ≤ s ∧ F e t - p = s • v i := by
    rw [← dist_eq_norm]
    rcases le_total δ (dist (F e t) p) with outside | within
    · exact .inl outside
    right
    obtain ⟨u, i, j, germ⟩ := land e t within
    rw [germ.self_of_nhds, add_sub_cancel_left]
    split
    · rename_i le
      exact ⟨i, _, sub_nonneg.mpr (show (u : ℝ) ≤ t from le), rfl⟩
    · rename_i n
      exact ⟨j, _, sub_nonneg.mpr (show (t : ℝ) ≤ u from le_of_not_ge n), rfl⟩
  refine ⟨G, ?_, ?_, ?_, ?_, ?_⟩
  · intro e
    apply continuous_iff_continuousAt.mpr
    intro t
    rcases lt_or_ge δ (dist (F e t) p) with far | within
    · apply (cf e).continuousAt.congr
      have c := ((cf e).dist (continuous_const (y := p))).tendsto t
      filter_upwards [c.eventually_const_lt far] with z hz using (stays e z hz.le).symm
    · obtain ⟨u, i, j, germ⟩ := land e t within
      apply ((continuous_const (y := p)).add (continuous_branches ray i j u)).continuousAt.congr
      filter_upwards [germ] with z hz
      dsimp [G]
      rw [hz, add_sub_cancel_left]
  · intro e d t u
    dsimp [G]
    rw [add_right_inj, injective.eq_iff (domain e t) (domain d u), sub_left_inj]
  · intro e t
    rcases le_or_gt δ (dist (F e t) p) with high | low
    · rwa [stays e t high, dist_self]
    refine (dist_triangle_right _ _ p).trans_lt ?_
    have u : dist (G e t) p < δ := by
      rw [dist_eq_norm] at low ⊢
      dsimp [G]
      rw [add_sub_cancel_left]
      exact inside _ low
    linarith [hδ.2]
  · exact fun e t far => stays e t ((by linarith [hδ.2] : δ ≤ ε).trans far)
  · intro e t eq
    refine ⟨by simp [G, eq, zero], ?_⟩
    obtain ⟨i, j, rfl, germ⟩ := center e t eq
    refine ⟨p - (t : ℝ) • w i, w i, ?_⟩
    have fw := (show Continuous (fun z : I => (z : ℝ) - t) by fun_prop).tendsto t
    have bw := (show Continuous (fun z : I => (t : ℝ) - z) by fun_prop).tendsto t
    simp only [sub_self] at fw bw
    filter_upwards [germ, fw.eventually (aff i), bw.eventually (aff (i + 2))] with z hz hi hj
    have line : G e z = p + ((z : ℝ) - t) • w i := by
      dsimp [G]
      rw [hz, add_sub_cancel_left]
      split
      · rename_i le
        rw [hi (sub_nonneg.mpr (show (t : ℝ) ≤ z from le))]
      · rename_i n
        rw [hj (sub_nonneg.mpr (show (z : ℝ) ≤ t from le_of_not_ge n)),
          opposite w2 w3 i, smul_neg, ← neg_smul, neg_sub]
    rw [line]
    apply Prod.ext <;> simp <;> ring

end LocalFan

end Db666.D2Geometry

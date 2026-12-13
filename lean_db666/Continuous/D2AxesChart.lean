import D2ConcreteSphere

/-!
# A closed square at a concrete crossing

Pass from the simultaneous chart on the sphere to a sufficiently small
closed square whose image lies in the plane of the chosen drawing.
-/

open Set Filter Topology

namespace Db666.D2Geometry.Concrete

open D2Plane ContinuousCrossingOrder

theorem Axes.symm {a b : SimpleArc} {p : Sphere} (h : Axes a b p) : Axes b a p := by
  obtain ⟨φ, center, δ, pos, axes⟩ := h
  refine ⟨φ.trans (Homeomorph.prodComm ℝ ℝ).onePointCongr, ?_, δ, pos, ?_⟩
  · rw [Homeomorph.trans_apply, center]
    rfl
  · intro x y hx hy
    exact (axes y x hy hx).symm

private theorem restrict_chart (H : Sphere ≃ₜ Sphere) {p : Plane}
    (center : H ((0 : Plane) : Sphere) = (p : Sphere)) {δ : ℝ} (pos : 0 < δ) :
    ∃ r : ℝ, 0 < r ∧ r < δ ∧ ∃ J : Plane → Plane,
      ContinuousOn J (Metric.closedBall 0 1) ∧ InjOn J (Metric.closedBall 0 1) ∧
      ∀ x ∈ Metric.closedBall (0 : Plane) 1, (J x : Sphere) = H (r • x : Plane) := by
  have finite : ∀ᶠ x : Plane in 𝓝 0, H x ≠ OnePoint.infty :=
    (H.continuous.comp OnePoint.continuous_coe).continuousAt.eventually
      (eventually_ne_nhds (by rw [Function.comp_apply, center]; exact OnePoint.coe_ne_infty p))
  obtain ⟨ε, he, sub⟩ := Metric.mem_nhds_iff.mp finite
  let r := min ε δ / 2
  have hr : 0 < r := half_pos (lt_min he pos)
  have small : r < min ε δ := half_lt_self (lt_min he pos)
  let J (x : Plane) := (H (r • x : Plane)).elim (0 : Plane) id
  have eq (x : Plane) (hx : x ∈ Metric.closedBall (0 : Plane) 1) :
      (J x : Sphere) = H (r • x : Plane) := by
    have hx' : ‖x‖ ≤ 1 := by simpa using hx
    have inside : r • x ∈ Metric.ball (0 : Plane) ε := by
      rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg hr.le]
      exact (mul_le_of_le_one_right hr.le hx').trans_lt (lt_min_iff.mp small).1
    obtain ⟨y, hy⟩ := OnePoint.ne_infty_iff_exists.mp (sub inside)
    unfold J
    rw [← hy, OnePoint.elim_some]
    rfl
  refine ⟨r, hr, (lt_min_iff.mp small).2, J, ?_, ?_, eq⟩
  · apply OnePoint.isOpenEmbedding_coe.isEmbedding.continuousOn_iff.mpr
    have c : Continuous (fun x : Plane => H (r • x : Plane)) :=
      H.continuous.comp (OnePoint.continuous_coe.comp (continuous_const_smul r))
    exact c.continuousOn.congr (fun x hx => eq x hx)
  · intro x hx y hy same
    have same' := (eq x hx).symm.trans ((congrArg OnePoint.some same).trans (eq y hy))
    exact (smul_right_inj hr.ne').mp (OnePoint.coe_injective (H.injective same'))

variable {G : SimpleGraphFin} {T : TopologicalS2Thrackle model G}

/-- The horizontal diameter lies on the first path, the vertical diameter
on the second. The origin is sent to their selected crossing. -/
theorem axes_chart (A : PlaneFamily (parameters T)) (e d : Fin G.numEdges)
    (hc : G.mustCross e d = true) :
    ∃ J : Plane → Plane, ContinuousOn J (Metric.closedBall 0 1) ∧
      InjOn J (Metric.closedBall 0 1) ∧
      J 0 = A.path e ((parameters T).crossingParameter e d hc) ∧
      (∀ x : ℝ, |x| ≤ 1 → J (x, 0) ∈ range (A.path e)) ∧
      (∀ y : ℝ, |y| ≤ 1 → J (0, y) ∈ range (A.path d)) := by
  let t := (parameters T).crossingParameter e d hc
  have cross : Crosses (T.edgeArc e) (T.edgeArc d) ((parameters T).edgePath e t) :=
    (parameters T).crossingParameter_spec e d hc
  obtain ⟨φ, center, δ, pos, axes⟩ := cross.2.2.elim id Axes.symm
  have at_zero : (φ.symm.trans A.ψ) ((0 : Plane) : Sphere) = (A.path e t : Sphere) := by
    rw [Homeomorph.trans_apply, ← center, Homeomorph.symm_apply_apply]
    exact A.realize e t
  obtain ⟨r, hr, small, J, cont, inj, eq⟩ := restrict_chart _ at_zero pos
  have bound (x : ℝ) (hx : |x| ≤ 1) : |r * x| < δ := by
    rw [abs_mul, abs_of_pos hr]
    exact (mul_le_of_le_one_right hr.le hx).trans_lt small
  have mem (f : Fin G.numEdges) (x : Plane) (hx : x ∈ Metric.closedBall (0 : Plane) 1)
      (onArc : φ.symm (r • x : Plane) ∈ range (T.edgeArc f).path) : J x ∈ range (A.path f) := by
    obtain ⟨u, hu⟩ := onArc
    refine ⟨u, OnePoint.coe_injective ?_⟩
    rw [← A.realize, eq x hx, Homeomorph.trans_apply]
    exact congrArg A.ψ hu
  refine ⟨J, cont, inj, OnePoint.coe_injective ?_, ?_, ?_⟩
  · rw [eq 0 (by simp), smul_zero]
    exact at_zero
  · intro x hx
    apply mem e _ (by simpa [Prod.norm_def, Real.norm_eq_abs] using hx)
    rw [Prod.smul_mk, smul_zero, smul_eq_mul]
    exact (axes _ 0 (bound x hx) (by simpa using pos)).1.mpr rfl
  · intro y hy
    apply mem d _ (by simpa [Prod.norm_def, Real.norm_eq_abs] using hy)
    rw [Prod.smul_mk, smul_zero, smul_eq_mul]
    exact (axes 0 _ (by simpa using pos) (bound y hy)).2.mpr rfl

end Db666.D2Geometry.Concrete

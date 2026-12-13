import R3Site

/-!
# Crossing charts away from a Reidemeister III square

Transport an axes chart to a new sphere coordinate system and restrict
its square to a region on which the two arc images agree. The support
of the change lies in a closed square strictly inside the patch. Thus
even contacts lying on the patch boundary retain their original charts.
-/

open Set Filter Topology
open scoped unitInterval

namespace Db666.R3

open D2Geometry D2Plane SphereReduction Theta2610Encoder

theorem transport_axes {a b c d : Concrete.SimpleArc} {p : Sphere}
    (h : Concrete.Axes a b p) (ψ : Sphere ≃ₜ Sphere)
    (near : ∀ᶠ z in 𝓝 (ψ p), (z ∈ range c.path ↔ ψ.symm z ∈ range a.path) ∧
      (z ∈ range d.path ↔ ψ.symm z ∈ range b.path)) :
    Concrete.Axes c d (ψ p) := by
  obtain ⟨φ, atZero, r, pos, axes⟩ := h
  let F := ψ.symm.trans φ
  have center : F (ψ p) = ((0 : Plane) : Sphere) := by
    rw [Homeomorph.trans_apply,Homeomorph.symm_apply_apply,atZero]
  have limit : Tendsto (fun z : Plane => F.symm z) (𝓝 0) (𝓝 (ψ p)) := by
    rw [← F.symm_apply_apply (ψ p),center]
    exact (F.symm.continuous.comp OnePoint.continuous_coe).tendsto _
  obtain ⟨δ, hδ, fits⟩ := Metric.mem_nhds_iff.mp (limit.eventually near)
  refine ⟨F,center,min r δ,lt_min pos hδ, ?_⟩
  intro x y hx hy
  obtain ⟨x₁,x₂⟩ := lt_min_iff.mp hx
  obtain ⟨y₁,y₂⟩ := lt_min_iff.mp hy
  have small : ((x,y) : Plane) ∈ Metric.ball 0 δ := by
    rw [mem_ball_zero_iff,Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs]
    exact max_lt x₂ y₂
  have back : ψ.symm (F.symm ((x,y) : Plane)) = φ.symm ((x,y) : Plane) :=
    ψ.symm_apply_apply _
  obtain ⟨a₁,a₂⟩ := fits small
  change F.symm ((x,y) : Plane) ∈ range c.path ↔ ψ.symm (F.symm ((x,y) : Plane)) ∈ range a.path at a₁
  change F.symm ((x,y) : Plane) ∈ range d.path ↔ ψ.symm (F.symm ((x,y) : Plane)) ∈ range b.path at a₂
  rw [back] at a₁ a₂
  exact ⟨a₁.trans (axes x y x₁ y₁).1,a₂.trans (axes x y x₁ y₁).2⟩

namespace Site

variable {U : Drawing} {A : Chart U} {t : Triple} (W : Site t A) {e f : Edge}

private noncomputable def support (W : Site t A) : Set Sphere :=
  ((↑) : Plane → Sphere) '' (W.J '' Metric.closedBall 0 (7/2))

private theorem closed_support : IsClosed W.support :=
  (((isCompact_closedBall (0 : Plane) (7/2)).image W.J.continuous).image
    OnePoint.continuous_coe).isClosed

private theorem avoids_support {x : Plane} (out : x ∉ W.J '' Metric.ball 0 4) :
    (x : Sphere) ∉ W.support := by
  rintro ⟨_,⟨z,hz,rfl⟩,eq⟩
  exact out ⟨z,Metric.closedBall_subset_ball (by norm_num : (7:ℝ)/2 < 4) hz,
    OnePoint.coe_injective eq⟩

private theorem arc_away (g : Edge)
    {z : Sphere} (away : z ∉ W.support) :
    z ∈ range (W.arc g).path ↔ A.ψ.symm z ∈ range (U.edgeArc g).path := by
  have off (x : Plane) (eq : (x : Sphere) = z) : x ∉ W.J '' Metric.ball 0 (7/2) := by
    rintro ⟨y,hy,rfl⟩
    exact away ⟨_,⟨y,Metric.ball_subset_closedBall hy,rfl⟩,eq⟩
  constructor
  · rintro ⟨v,eq⟩
    refine ⟨v,A.ψ.injective ?_⟩
    change A.ψ ((Concrete.parameters U).edgePath g v) = _
    rw [A.realize g v, A.ψ.apply_symm_apply,W.fixed_point' (off (W.path g v) eq)]
    exact eq
  · rintro ⟨v,eq⟩
    have hv : (A.path g v : Sphere) = z :=
      (A.realize g v).symm.trans ((congrArg A.ψ eq).trans (A.ψ.apply_symm_apply z))
    exact ⟨v,(congrArg OnePoint.some (W.fixed_point (off (A.path g v) hv)).symm).trans hv⟩

private theorem same_axes (hc : Cross e f) {s u : I} (meet : A.path e s = A.path f u)
    (same : ∀ᶠ z in 𝓝 (A.path e s : Sphere), ∀ g : Edge,
      z ∈ range (W.arc g).path ↔ A.ψ.symm z ∈ range (U.edgeArc g).path) :
    Concrete.Axes (W.arc e) (W.arc f) (A.path e s : Sphere) := by
  have cross : Concrete.Crosses (U.edgeArc e) (U.edgeArc f)
      ((Concrete.parameters U).edgePath e s) := by
    rw [← Patch.time_from_meet A hc meet]
    exact (Concrete.parameters U).crossingParameter_spec e f hc
  have axes := cross.2.2.elim id Concrete.Axes.symm
  rw [← A.realize e s] at same ⊢
  exact transport_axes axes A.ψ (same.mono fun _ h => ⟨h e,h f⟩)

theorem exterior_axes (hc : Cross e f) {s u : I} (eq : W.path e s = W.path f u)
    (out : W.path e s ∉ W.J '' Metric.ball 0 4) :
    Concrete.Axes (W.arc e) (W.arc f) (W.path e s : Sphere) := by
  have far : W.path e s ∉ W.J '' Metric.ball 0 (7/2) :=
    fun h => out (image_mono (Metric.ball_subset_ball (by norm_num : (7:ℝ)/2 ≤ 4)) h)
  have old := W.fixed_point' far
  have meet := old.trans (eq.trans (W.fixed_point' (show W.path f u ∉ W.J '' Metric.ball 0 (7/2)
    from eq ▸ far)).symm)
  rw [← old]
  apply W.same_axes hc meet
  rw [old]
  filter_upwards [W.closed_support.isOpen_compl.mem_nhds (W.avoids_support out)] with z hz g
  exact W.arc_away g hz

theorem outside_axes (out : t.Outside e ∨ t.Outside f) (hc : Cross e f) {s u : I}
    (eq : W.path e s = W.path f u) :
    Concrete.Axes (W.arc e) (W.arc f) (W.path e s : Sphere) := by
  apply W.exterior_axes hc eq
  rcases out with l | r
  · rw [← W.fixed e l]
    exact disjoint_left.mp (W.avoids e l) (mem_range_self s)
  · rw [eq,← W.fixed f r]
    exact disjoint_left.mp (W.avoids f r) (mem_range_self u)

end Site
end Db666.R3

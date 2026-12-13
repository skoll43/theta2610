import R3Site

/-!
# Transverse charts for the new crossings

At an interior crossing the two template velocities give independent
coordinate directions. In the central strip the two template strands
are exactly the coordinate lines. The external arms miss this square.
-/

open Set Filter Topology
open scoped unitInterval

namespace Db666.R3.Site

open D2Geometry D2Plane SphereReduction Theta2610Encoder Template Template.Exterior

noncomputable section

private def frame (p v w : Plane) (ne : det v w ≠ 0) : Plane ≃ₜ Plane where
  toFun q := p + q.1 • v + q.2 • w
  invFun q := (det (q - p) w / det v w, det v (q - p) / det v w)
  left_inv q := by
    unfold det at ne
    apply Prod.ext <;> simp only [det, Prod.fst_sub, Prod.snd_sub, Prod.fst_add,
      Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;>
      rw [div_eq_iff ne] <;> ring
  right_inv q := by
    apply Prod.ext <;> simp only [Prod.fst_add,
      Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;>
      field_simp <;> unfold det <;> simp only [Prod.fst_sub, Prod.snd_sub] <;> ring
  continuous_toFun := by fun_prop
  continuous_invFun := by unfold det; fun_prop

private theorem frame_zero (p v w : Plane) (ne : det v w ≠ 0) :
    frame p v w ne 0 = p := by
  change p + (0 : ℝ) • v + (0 : ℝ) • w = p
  simp

private theorem strand_line {b : Bool} {i : Strand} {t : I} {q : Plane}
    (ht : |abscissa t| ≤ 2) (hq : |q.1| ≤ 2) :
    q ∈ range (strand b i) ↔ ∃ a : ℝ, q = strand b i t + a • velocity i := by
  constructor
  · rintro ⟨u,rfl⟩
    exact ⟨_,central_affine b i ht hq⟩
  · rintro ⟨a,eq⟩
    obtain ⟨lo, hi⟩ := abs_le.mp hq
    let u : I := ⟨(q.1 + 4)/8, by constructor <;> linarith⟩
    have x : abscissa u = q.1 := by unfold abscissa u; dsimp; ring
    have diff : (u : ℝ) - t = a := by
      have first := congrArg Prod.fst eq
      change q.1 = 8 * (t : ℝ) - 4 + a * 8 at first
      change (q.1 + 4)/8 - (t : ℝ) = a
      linarith
    exact ⟨u, (central_affine b i ht (x.symm ▸ hq)).trans
      (by rw [diff]; exact eq.symm)⟩

private theorem horizontal (p v w : Plane) (ne : det v w ≠ 0) (x y : ℝ) :
    (∃ a : ℝ, frame p v w ne (x,y) = p + a • v) ↔ y = 0 := by
  have eq (a : ℝ) : frame p v w ne (a,0) = p + a • v := by
    change p + a • v + (0 : ℝ) • w = _
    simp
  exact ⟨fun ⟨a,h⟩ => congrArg Prod.snd ((frame p v w ne).injective (h.trans (eq a).symm)),
    fun hy => ⟨x, hy.symm ▸ eq x⟩⟩

private theorem vertical (p v w : Plane) (ne : det v w ≠ 0) (x y : ℝ) :
    (∃ a : ℝ, frame p v w ne (x,y) = p + a • w) ↔ x = 0 := by
  have eq (a : ℝ) : frame p v w ne (0,a) = p + a • w := by
    change p + (0 : ℝ) • v + a • w = _
    simp
  exact ⟨fun ⟨a,h⟩ => congrArg Prod.fst ((frame p v w ne).injective (h.trans (eq a).symm)),
    fun hx => ⟨y, hx.symm ▸ eq y⟩⟩

private theorem small_frame {p v w : Plane} (ne : det v w ≠ 0)
    (ball : ‖p‖ < 4) (strip : |p.1| < 2) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x y : ℝ, |x| < δ → |y| < δ →
      frame p v w ne (x,y) ∈ Metric.closedBall (0 : Plane) 4 ∧
      |(frame p v w ne (x,y)).1| ≤ 2 := by
  let F := frame p v w ne
  have zero : F 0 = p := frame_zero ..
  have a : ‖F 0‖ < 4 := by rw [zero]; exact ball
  have b : |(F 0).1| < 2 := by rw [zero]; exact strip
  have near : ∀ᶠ z : Plane in 𝓝 0, ‖F z‖ < 4 ∧ |(F z).1| < 2 :=
    (F.continuous.norm.continuousAt.eventually (gt_mem_nhds a)).and
      (F.continuous.fst.abs.continuousAt.eventually (gt_mem_nhds b))
  obtain ⟨δ, pos, sub⟩ := Metric.mem_nhds_iff.mp near
  refine ⟨δ, pos, fun x y hx hy => ?_⟩
  obtain ⟨a,b⟩ := sub (show (x,y) ∈ Metric.ball (0 : Plane) δ by
    simpa only [mem_ball_zero_iff, Prod.norm_def, Real.norm_eq_abs, max_lt_iff] using And.intro hx hy)
  exact ⟨mem_closedBall_zero_iff.mpr a.le,b.le⟩

variable {U : Drawing} {A : Chart U} {t : Triple} (W : Site t A)

theorem arc_in_square (i : Strand) {q : Plane} (hq : q ∈ Metric.closedBall (0 : Plane) 4) :
    (W.J q : Sphere) ∈ range (W.arc (label t i)).path ↔ q ∈ range (strand (!W.b) i) := by
  constructor
  · rintro ⟨s, eq⟩
    have hit : W.path (label t i) s = W.J q := OnePoint.coe_injective eq
    obtain ⟨u,rfl⟩ := (W.tick i).surjective s
    rcases slot_cases u with ⟨d,w,hw,rfl⟩ | ⟨w,rfl⟩
    · rw [W.after, path_side] at hit
      exact (W.E.outside i d w hw ⟨q,hq,hit.symm⟩).elim
    rw [W.path_slot] at hit
    exact ⟨w, W.J.injective hit⟩
  · rintro ⟨u,rfl⟩
    exact ⟨_,congrArg OnePoint.some (W.path_slot i u)⟩

theorem inside_axes {i j : Strand} (ne : i ≠ j) {s u : I}
    (eq : W.path (label t i) s = W.path (label t j) u) :
    Concrete.Axes (W.arc (label t i)) (W.arc (label t j)) (W.path (label t i) s : Sphere) := by
  let z := time (!W.b) i j
  let p := strand (!W.b) i z
  have hit : W.path (label t i) s = W.J p := by
    rw [((W.inside_iff ne s u).mp eq).1, W.after, path_clock]
  have common : strand (!W.b) j z = p :=
    ((crossing_iff (!W.b) ne z z).mpr ⟨rfl,rfl⟩).symm
  have strip : |abscissa z| < 2 := by
    rw [show z = time (!W.b) i j from rfl, abscissa_time]
    linarith [meetX_bound (!W.b) i j]
  have ball : ‖p‖ < 4 := strand_interior _ _ (time_interior ..)
  let F := frame p (velocity i) (velocity j) (transverse ne)
  let H := (F.trans W.J).onePointCongr
  obtain ⟨δ,pos,small⟩ := small_frame (transverse ne) ball strip
  refine ⟨H.symm, ?_, δ, pos, ?_⟩
  · apply H.injective
    rw [Homeomorph.apply_symm_apply, hit]
    change (W.J p : Sphere) = (W.J (frame p _ _ _ 0) : Sphere)
    rw [frame_zero]
  intro x y hx hy
  obtain ⟨sq, narrow⟩ := small x y hx hy
  change ((W.J (F (x,y)) : Sphere) ∈ range (W.arc (label t i)).path ↔ y = 0) ∧
    ((W.J (F (x,y)) : Sphere) ∈ range (W.arc (label t j)).path ↔ x = 0)
  rw [W.arc_in_square i sq, W.arc_in_square j sq, strand_line strip.le narrow,
    strand_line strip.le narrow, common]
  exact ⟨horizontal p _ _ (transverse ne) x y, vertical p _ _ (transverse ne) x y⟩

end
end Db666.R3.Site

import D2RadialMeet
import D2Assembly
import D2FiniteImage

/-!
A finite system of continuous arcs can be made straight on the two ends
of each gap by an arbitrarily small change. The construction fixes the
marked points, preserves all coincidences and leaves each already affine
germ unchanged, including its parametrization.
-/

open Set Filter Topology
open scoped unitInterval

namespace Db666.D2Geometry.ArcSystem

open D2Plane

variable {E : Type} {A : ArcSystem E} {ε : ℝ}

private def AffineNear (f : I → Plane) (t : I) : Prop :=
  ∃ p v : Plane, ∀ᶠ z in 𝓝 t, f z = (p.1 + (z : ℝ) * v.1, p.2 + (z : ℝ) * v.2)

private theorem endpoint_control {f : I → Plane} (cf : Continuous f) (x : I)
    (pos : 0 < ε) :
    ∃ U ∈ 𝓝 x, (∀ z ∈ U, dist (f z) (f x) < ε) ∧
      (AffineNear f x → ∃ p v : Plane, ∀ z ∈ U,
        f z = (p.1 + (z : ℝ) * v.1, p.2 + (z : ℝ) * v.2)) := by
  have close := (cf.tendsto x) (Metric.ball_mem_nhds _ pos)
  by_cases h : AffineNear f x
  · obtain ⟨p, v, eq⟩ := h
    exact ⟨_, inter_mem close eq, fun _ h => Metric.mem_ball.mp h.1,
      fun _ => ⟨p, v, fun _ h => h.2⟩⟩
  exact ⟨_, close, fun _ h => Metric.mem_ball.mp h, fun h' => (h h').elim⟩

private theorem same_segment {f g : I → Plane} {a b : I} (lt : a < b)
    (hf : LinearOn f a b) (hg : LinearOn g a b) (ha : f a = g a) (hb : f b = g b) :
    EqOn f g (Icc a b) := by
  intro z hz
  rw [hf.blend_eq lt hz, hg.blend_eq lt hz, ha, hb]

private theorem Gap.control (i : A.Gap) (pos : 0 < ε) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ d : A.RadialCut i r,
      (∀ t ∈ Icc i.a i.b, dist (d.path t) (A.f i.e t) < ε) ∧
      (AffineNear (A.f i.e) i.a → EqOn d.path (A.f i.e) (Icc i.a d.l)) ∧
      (AffineNear (A.f i.e) i.b → EqOn d.path (A.f i.e) (Icc d.rgt i.b)) := by
  obtain ⟨U, hu, nearA, lineA⟩ := endpoint_control (A.cont i.e) i.a (half_pos pos)
  obtain ⟨V, hv, nearB, lineB⟩ := endpoint_control (A.cont i.e) i.b (half_pos pos)
  obtain ⟨x, ax, subA⟩ := exists_Ico_subset_of_mem_nhds hu ⟨_, i.lt⟩
  obtain ⟨y, yb, subB⟩ := exists_Ioc_subset_of_mem_nhds hv ⟨_, i.lt⟩
  have small := i.radial_near (Iio_mem_nhds ax) (Ioi_mem_nhds yb)
  filter_upwards [Ioo_mem_nhdsGT (half_pos pos), small] with r hr h d
  have head : Icc i.a d.l ⊆ U := (Icc_subset_Ico_right (h d).1).trans subA
  have tail : Icc d.rgt i.b ⊆ V := (Icc_subset_Ioc_left (h d).2).trans subB
  refine ⟨?_, ?_, ?_⟩
  · intro t ht
    rcases lt_or_ge t d.l with hl | hl
    · refine (dist_triangle_right _ _ (A.f i.e i.a)).trans_lt ?_
      exact (add_lt_add ((d.head_dist hr.1 ⟨ht.1, hl⟩).trans hr.2)
        (nearA _ (head ⟨ht.1, hl.le⟩))).trans_eq (add_halves ε)
    rcases le_or_gt t d.rgt with hi | hi
    · rwa [d.middle ⟨hl, hi⟩, dist_self]
    · refine (dist_triangle_right _ _ (A.f i.e i.b)).trans_lt ?_
      exact (add_lt_add ((d.tail_dist hr.1 ⟨hi, ht.2⟩).trans hr.2)
        (nearB _ (tail ⟨hi.le, ht.2⟩))).trans_eq (add_halves ε)
  · intro ha
    obtain ⟨p, v, eq⟩ := lineA ha
    exact same_segment d.al d.affine_left ⟨p, v, fun _ ht => eq _ (head ht)⟩ d.start
      (d.middle (left_mem_Icc.mpr d.lr.le))
  · intro hb
    obtain ⟨p, v, eq⟩ := lineB hb
    exact same_segment d.rb d.affine_right ⟨p, v, fun _ ht => eq _ (tail ht)⟩
      (d.middle (right_mem_Icc.mpr d.lr.le)) d.finish

theorem rays [Finite E] (A : ArcSystem E) {ε : ℝ} (pos : 0 < ε) :
    ∃ B : A.Replacement, (∀ i : B.system.Gap, Nonempty (B.system.Trim i)) ∧
      (∀ e t, dist (B.glue e t) (A.f e t) < ε) ∧
      ∀ e, ∀ t ∈ A.mesh e,
        (∃ p v : Plane, ∀ᶠ z in 𝓝 t,
          A.f e z = (p.1 + (z : ℝ) * v.1, p.2 + (z : ℝ) * v.2)) →
        B.glue e =ᶠ[𝓝 t] A.f e := by
  have control := eventually_all.mpr fun i : A.Gap => i.control pos
  obtain ⟨r, ⟨hr, sep, cuts⟩, all⟩ :=
    ((eventually_mem_nhdsWithin.and A.radial_cuts).and control).exists
  change 0 < r at hr
  let d (i : A.Gap) := Classical.choice (cuts i)
  let B : A.Replacement := {
    g := fun i => (d i).path
    first := fun i => (d i).start
    last := fun i => (d i).finish
    cont := fun i => (d i).cont
    same := fun i j => radial_meet hr sep i j (d i) (d j) (by rintro rfl; rfl) }
  refine ⟨B, ?_, ?_, ?_⟩
  · intro j
    let i : A.Gap := ⟨j.e, j.a, j.b, j.seq⟩
    let c := d i
    refine ⟨⟨c.l, c.rgt, c.al, c.lr, c.rb, ?_, ?_⟩⟩
    · obtain ⟨p, v, eq⟩ := c.affine_left
      exact ⟨p, v, fun z hz => (B.glue_at i ⟨hz.1, hz.2.trans (c.lr.trans c.rb).le⟩).trans
        (eq z hz)⟩
    · obtain ⟨p, v, eq⟩ := c.affine_right
      exact ⟨p, v, fun z hz => (B.glue_at i ⟨(c.al.trans c.lr).le.trans hz.1, hz.2⟩).trans
        (eq z hz)⟩
  · intro e t
    obtain ⟨i, rfl, ht⟩ := A.cover e t
    rw [B.glue_at i ht]
    exact (all i (d i)).1 t ht
  · intro e t mark germ
    apply B.local_glue e t (fun z w => w = A.f e z)
    rintro i ⟨rfl, hit⟩
    rcases i.node_end hit mark with rfl | rfl
    · filter_upwards [Iio_mem_nhds (d i).al] with z hz hz'
      exact (all i (d i)).2.1 germ ⟨hz'.1, le_of_lt hz⟩
    · filter_upwards [Ioi_mem_nhds (d i).rb] with z hz hz'
      exact (all i (d i)).2.2 germ ⟨le_of_lt hz, hz'.2⟩

end Db666.D2Geometry.ArcSystem

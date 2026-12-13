import D2Polyline

/-!
# Simple polygonal arcs in open subsets of the plane

To extend an arc by a segment, traverse the new segment backwards
until the first point of the old arc. Keep the old arc only up to
that point, then follow the remaining segment to the new endpoint.
The possible endpoints form a relatively clopen subset of the image
of the original path.
-/

open Set
open scoped unitInterval

namespace Db666.D2Geometry

open D2Plane

noncomputable section

namespace OpenArc

/-- Pull one closed block back through the affine parameter change
on the retained part of a path. An empty block uses reversed ends. -/
private theorem pull_block (c : ℝ) (hc : 0 < c) (d : I) (b : I × I) :
    ∃ e : I × I, ∀ x : I, x ∈ Icc e.1 e.2 ↔
      x ≤ d ∧ c * (x : ℝ) ∈ Icc (b.1 : ℝ) (b.2 : ℝ) := by
  let S := Iic d ∩ (fun x : I => c * (x : ℝ)) ⁻¹' Icc (b.1 : ℝ) (b.2 : ℝ)
  have closed : IsClosed S :=
    isClosed_Iic.inter (isClosed_Icc.preimage (continuous_subtype_val.const_mul c))
  by_cases ne : S.Nonempty
  · obtain ⟨l, hl, low⟩ := closed.isCompact.exists_isMinOn ne continuousOn_id
    obtain ⟨r, hr, high⟩ := closed.isCompact.exists_isMaxOn ne continuousOn_id
    refine ⟨(l,r), fun x => ?_⟩
    change x ∈ Icc l r ↔ x ∈ S
    constructor
    · intro hx
      exact ⟨hx.2.trans hr.1,
        hl.2.1.trans (mul_le_mul_of_nonneg_left hx.1 hc.le),
        (mul_le_mul_of_nonneg_left (show (x : ℝ) ≤ r from hx.2) hc.le).trans hr.2.2⟩
    · exact fun hx => ⟨low hx, high hx⟩
  · refine ⟨(1,0), fun x => ?_⟩
    change x ∈ Icc (1 : I) 0 ↔ x ∈ S
    rw [Icc_eq_empty_of_lt zero_lt_one, Set.not_nonempty_iff_eq_empty.mp ne]

private theorem scaled_prefix {f q : I → Plane} (D : Polyline f)
    {c : ℝ} (hc : 0 < c) {d : I} (τ : I → I)
    (scale : ∀ x ≤ d, (τ x : ℝ) = c * (x : ℝ))
    (first : ∀ x ≤ d, q x = f (τ x)) (last : LinearOn q d 1) :
    Nonempty (Polyline q) := by
  choose block spec using pull_block c hc d
  refine ⟨⟨insert (d,1) (D.blocks.image block), ?_, ?_⟩⟩
  · intro x
    rcases le_total x d with h | h
    · obtain ⟨b, hb, hx⟩ := D.cover (τ x)
      refine ⟨block b, Finset.mem_insert.mpr (.inr (Finset.mem_image.mpr ⟨b, hb, rfl⟩)),
        (spec b x).mpr ⟨h, ?_⟩⟩
      rw [← scale x h]
      exact ⟨hx.1, hx.2⟩
    · exact ⟨(d,1), Finset.mem_insert_self .., h, unitInterval.le_one'⟩
  · intro e he
    rcases Finset.mem_insert.mp he with rfl | he
    · exact last
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp he
    obtain ⟨p, v, line⟩ := D.linear b hb
    refine ⟨p, c • v, fun x hx => ?_⟩
    obtain ⟨h, hx'⟩ := (spec b x).mp hx
    rw [← scale x h] at hx'
    rw [first x h, line _ ⟨hx'.1, hx'.2⟩, scale x h]
    apply Prod.ext <;> simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> ring

private theorem line_block {q : I → Plane} {l r : I} (p v : Plane) (a b : ℝ)
    (eq : ∀ x ∈ Icc l r, q x = AffineMap.lineMap p v (a + b * (x : ℝ))) :
    LinearOn q l r := by
  refine ⟨(1 - a) • p + a • v, b • (v - p), fun x hx => ?_⟩
  rw [eq x hx, AffineMap.lineMap_apply_module]
  apply Prod.ext <;> simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add,
    Prod.snd_add, Prod.fst_sub, Prod.snd_sub, smul_eq_mul] <;> ring

private def Arc (U : Set Plane) (a b : Plane) : Prop :=
  ∃ q : I → Plane, Continuous q ∧ Function.Injective q ∧ Nonempty (Polyline q) ∧
    q 0 = a ∧ q 1 = b ∧ ∀ t, q t ∈ U

variable {U : Set Plane} {a x y : Plane}

private theorem straight_arc (ne : a ≠ y) (sub : segment ℝ a y ⊆ U) : Arc U a y := by
  let q (t : I) := AffineMap.lineMap a y (t : ℝ)
  have linear : LinearOn q 0 1 := line_block a y 0 1 (by simp [q])
  refine ⟨q, AffineMap.lineMap_continuous.comp continuous_subtype_val,
    (AffineMap.lineMap_injective ℝ ne).comp Subtype.val_injective, ?_,
    AffineMap.lineMap_apply_zero _ _, AffineMap.lineMap_apply_one _ _,
    fun t => sub (lineMap_mem_segment ℝ a y t.2)⟩
  refine ⟨⟨{(0,1)}, fun t => ⟨(0,1), Finset.mem_singleton.mpr rfl, unitInterval.nonneg',
    unitInterval.le_one'⟩, ?_⟩⟩
  intro b hb
  obtain rfl := Finset.mem_singleton.mp hb
  exact linear

/-- The first point of the reversed new segment on the old path exists
by compactness. The old endpoint gives at least one such point. -/
private theorem first_hit {f : I → Plane} (cf : Continuous f) (endpt : f 1 = x) (y : Plane) :
    ∃ u : I, ∃ v ∈ Icc (0 : ℝ) 1, f u = AffineMap.lineMap y x v ∧
      ∀ t ∈ Ico (0 : ℝ) v, AffineMap.lineMap y x t ∉ range f := by
  let line : ℝ → Plane := AffineMap.lineMap y x
  have compact : IsCompact (Icc (0 : ℝ) 1 ∩ line ⁻¹' range f) :=
    isCompact_Icc.inter_right
      ((isCompact_range cf).isClosed.preimage AffineMap.lineMap_continuous)
  have ne : (Icc (0 : ℝ) 1 ∩ line ⁻¹' range f).Nonempty :=
    ⟨1, right_mem_Icc.mpr zero_le_one, 1, endpt.trans (AffineMap.lineMap_apply_one _ _).symm⟩
  obtain ⟨v, ⟨hv, u, hu⟩, least⟩ := compact.exists_isMinOn ne continuousOn_id
  exact ⟨u, v, hv, hu, fun t ht h => ht.2.not_ge (least ⟨⟨ht.1, ht.2.le.trans hv.2⟩, h⟩)⟩

/-! The two retained times u and v may individually vanish. Their sum
is positive whenever the initial and new terminal points differ. -/
private theorem extend_arc (old : Arc U a x) (ay : a ≠ y)
    (side : segment ℝ y x ⊆ U) : Arc U a y := by
  by_cases same : y = x
  · exact same.symm ▸ old
  obtain ⟨f, cf, inj, ⟨D⟩, start, finish, withinU⟩ := old
  obtain ⟨u, v, hv, hit, clear⟩ := first_hit cf finish y
  let c := (u : ℝ) + v
  have pos : 0 < c := by
    refine (add_nonneg u.2.1 hv.1).lt_of_ne ?_
    intro zero
    obtain ⟨h₁, h₂⟩ := (add_eq_zero_iff_of_nonneg u.2.1 hv.1).mp zero.symm
    have hu : u = 0 := Subtype.ext h₁
    rw [hu, start, h₂, AffineMap.lineMap_apply_zero] at hit
    exact ay hit
  let d : I := ⟨(u : ℝ) / c, div_nonneg u.2.1 pos.le,
    (div_le_one pos).mpr (le_add_of_nonneg_right hv.1)⟩
  let τ (t : I) := projIcc 0 1 zero_le_one (c * (t : ℝ))
  let ρ (t : I) := c - c * (t : ℝ)
  let line : ℝ → Plane := AffineMap.lineMap y x
  let q (t : I) := if t ≤ d then f (τ t) else line (ρ t)
  have cd : c * (d : ℝ) = u := mul_div_cancel₀ _ pos.ne'
  have scale (t : I) (ht : t ≤ d) : (τ t : ℝ) = c * (t : ℝ) := by
    have h : c * (t : ℝ) ∈ Icc (0 : ℝ) 1 := by
      refine ⟨mul_nonneg pos.le t.2.1, ?_⟩
      calc
        _ ≤ c * (d : ℝ) := mul_le_mul_of_nonneg_left ht pos.le
        _ = (u : ℝ) := cd
        _ ≤ 1 := u.2.2
    unfold τ
    rw [projIcc_of_mem zero_le_one h]
  have seam : f (τ d) = line (ρ d) := by
    have hτ : τ d = u := Subtype.ext ((scale d le_rfl).trans cd)
    have hρ : ρ d = v := by
      unfold ρ
      rw [cd]
      exact add_sub_cancel_left ..
    rw [hτ, hρ]
    exact hit
  have first (t : I) (ht : t ≤ d) : q t = f (τ t) := ite_eq_left ht
  have last (t : I) (ht : d ≤ t) : q t = line (ρ t) := by
    rcases ht.eq_or_lt with rfl | lt
    · exact (first d le_rfl).trans seam
    · exact ite_eq_right lt.not_ge
  have time (t : I) (ht : d < t) : ρ t ∈ Ico (0 : ℝ) v := by
    have later := mul_lt_mul_of_pos_left (show (d : ℝ) < t from ht) pos
    rw [cd] at later
    refine ⟨sub_nonneg.mpr (mul_le_of_le_one_right pos.le t.2.2), ?_⟩
    exact sub_lt_iff_lt_add.mpr (by unfold c; linarith)
  have away (t : I) (ht : d < t) : q t ∉ range f := by
    rw [last t ht.le]
    exact clear _ (time t ht)
  refine ⟨q, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have ct : Continuous τ := continuous_projIcc.comp (continuous_subtype_val.const_mul c)
    have cr : Continuous ρ := continuous_const.sub (continuous_subtype_val.const_mul c)
    refine Continuous.if_le (cf.comp ct) (AffineMap.lineMap_continuous.comp cr)
      continuous_id continuous_const ?_
    intro t ht
    change t = d at ht
    subst t
    exact seam
  · intro t z eq
    rcases le_or_gt t d with ht | ht <;> rcases le_or_gt z d with hz | hz
    · rw [first t ht, first z hz] at eq
      have he := congrArg Subtype.val (inj eq)
      rw [scale t ht, scale z hz] at he
      exact Subtype.ext (mul_left_cancel₀ pos.ne' he)
    · exact (away z hz ⟨τ t, (first t ht).symm.trans eq⟩).elim
    · exact (away t ht ⟨τ z, (first z hz).symm.trans eq.symm⟩).elim
    · rw [last t ht.le, last z hz.le] at eq
      have he : ρ t = ρ z := AffineMap.lineMap_injective ℝ same eq
      exact Subtype.ext (mul_left_cancel₀ pos.ne' (sub_right_injective he))
  · apply scaled_prefix D pos τ scale first
    refine line_block y x c (-c) ?_
    intro t ht
    rw [last t ht.1, neg_mul, ← sub_eq_add_neg]
  · have zero : τ 0 = 0 := Subtype.ext ((scale 0 unitInterval.nonneg').trans (mul_zero c))
    rw [first 0 unitInterval.nonneg', zero, start]
  · have zero : ρ 1 = 0 := sub_eq_zero.mpr (mul_one c).symm
    rw [last 1 unitInterval.le_one', zero]
    exact AffineMap.lineMap_apply_zero _ _
  · intro t
    rcases le_or_gt t d with h | h
    · rw [first t h]
      exact withinU _
    · rw [last t h.le]
      have hρ := time t h
      exact side (lineMap_mem_segment ℝ y x ⟨hρ.1, hρ.2.le.trans hv.2⟩)

private def reachable (U : Set Plane) (a : Plane) : Set Plane := {x | a = x ∨ Arc U a x}

private theorem extend_reachable (hx : x ∈ reachable U a) (sub : segment ℝ y x ⊆ U) :
    y ∈ reachable U a := by
  by_cases same : a = y
  · exact .inl same
  right
  rcases hx with rfl | arc
  · exact straight_arc same ((segment_symm ℝ _ _).subset.trans sub)
  · exact extend_arc arc same sub

private theorem reachable_open (op : IsOpen U) (ha : a ∈ U) : IsOpen (reachable U a) := by
  apply Metric.isOpen_iff.mpr
  intro x hx
  have here : x ∈ U := by
    rcases hx with rfl | ⟨f, _, _, _, _, rfl, sub⟩
    · exact ha
    · exact sub 1
  obtain ⟨r, hr, small⟩ := Metric.isOpen_iff.mp op x here
  refine ⟨r, hr, fun y hy => extend_reachable hx ?_⟩
  exact ((convex_ball x r).segment_subset hy (Metric.mem_ball_self hr)).trans small

private theorem reachable_closed (op : IsOpen U) :
    closure (reachable U a) ∩ U ⊆ reachable U a := by
  rintro x ⟨hx, here⟩
  obtain ⟨r, hr, small⟩ := Metric.isOpen_iff.mp op x here
  obtain ⟨y, hy, close⟩ := Metric.mem_closure_iff.mp hx r hr
  apply extend_reachable hy
  have mem : y ∈ Metric.ball x r := Metric.mem_ball.mpr ((dist_comm y x).trans_lt close)
  exact ((convex_ball x r).segment_subset (Metric.mem_ball_self hr) mem).trans small

end OpenArc

open OpenArc

/-- Any two distinct endpoints of a continuous path in an open planar
set can be joined inside that same set by a simple polygonal arc. -/
theorem polygonal_arc {U : Set Plane} (op : IsOpen U) {f : I → Plane} (cf : Continuous f)
    {l r : I} (lr : l < r) (sub : ∀ t ∈ Icc l r, f t ∈ U) (ne : f l ≠ f r) :
    ∃ q : I → Plane, Continuous q ∧ Function.Injective q ∧ Nonempty (Polyline q) ∧
      q 0 = f l ∧ q 1 = f r ∧ ∀ t, q t ∈ U := by
  have conn : IsPreconnected (f '' Icc l r) := isPreconnected_Icc.image f cf.continuousOn
  have first := left_mem_Icc.mpr lr.le
  have reach : f '' Icc l r ⊆ reachable U (f l) := by
    apply conn.subset_of_closure_inter_subset (reachable_open op (sub l first))
    · exact ⟨f l, mem_image_of_mem f first, .inl rfl⟩
    · rintro _ ⟨hx, t, ht, rfl⟩
      exact reachable_closed op ⟨hx, sub t ht⟩
  exact (reach (mem_image_of_mem f (right_mem_Icc.mpr lr.le))).resolve_left ne

end
end Db666.D2Geometry

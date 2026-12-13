import D2Straight

/-!
A cut given as the graph of a continuous real function can be put on the
horizontal axis by a shear of the entire sphere. At a contact the two
one-sided slopes of the graph may differ. The hypotheses on the residual
edge describe rays in the original chart. The finite incidence theorem
rules out any sheared ray running along the inside of the cut.
-/

open Set Filter Topology
open scoped unitInterval

namespace Db666.D2Plane

open OnePoint

private noncomputable def planeShear (h : ℝ → ℝ) (hh : Continuous h) : Plane ≃ₜ Plane where
  toFun p := (p.1, p.2 - h p.1)
  invFun p := (p.1, p.2 + h p.1)
  left_inv _ := Prod.ext rfl (sub_add_cancel _ _)
  right_inv _ := Prod.ext rfl (add_sub_cancel_right _ _)
  continuous_toFun := continuous_fst.prodMk (continuous_snd.sub (hh.comp continuous_fst))
  continuous_invFun := continuous_fst.prodMk (continuous_snd.add (hh.comp continuous_fst))

/-- The plane homeomorphism extends over infinity even for unbounded h. -/
noncomputable def shear (h : ℝ → ℝ) (hh : Continuous h) : Sphere ≃ₜ Sphere :=
  (planeShear h hh).onePointCongr

theorem shear_infty (h : ℝ → ℝ) (hh : Continuous h) : shear h hh ∞ = ∞ := rfl

theorem shear_apply (h : ℝ → ℝ) (hh : Continuous h) (x y : ℝ) :
    shear h hh ((x, y) : Plane) = ((x, y - h x) : Plane) := rfl

theorem shear_graph (h : ℝ → ℝ) (hh : Continuous h) (x : ℝ) :
    shear h hh ((x, h x) : Plane) = ((x, (0 : ℝ)) : Plane) := by
  rw [shear_apply, sub_self]

end Db666.D2Plane

namespace Db666.D2Geometry

open D2Incidence D2Plane ContinuousCrossingOrder

/-- The graph may have a corner at x. The condition is local to the
contact and allows different slopes at every contact. -/
def AffineSides (h : ℝ → ℝ) (x : ℝ) : Prop :=
  ∃ left right : ℝ, ∀ᶠ u in 𝓝 x,
    (u ≤ x → h u = h x + (u - x) * left) ∧
    (x ≤ u → h u = h x + (u - x) * right)

theorem AffineSides.along_ray {h : ℝ → ℝ} {x : ℝ} (sides : AffineSides h x) (dx : ℝ) :
    ∃ slope : ℝ, ∀ᶠ a in 𝓝 (0 : ℝ),
      0 ≤ a → h (x + a * dx) = h x + a * (dx * slope) := by
  obtain ⟨left, right, sides⟩ := sides
  have cont : Tendsto (fun a : ℝ => x + a * dx) (𝓝 0) (𝓝 x) := by
    simpa using ((continuous_id.mul_const dx).const_add x).tendsto 0
  rcases le_total dx 0 with neg | pos
  · refine ⟨left, ?_⟩
    filter_upwards [cont.eventually sides] with a ha ha'
    rw [ha.1 (add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos ha' neg)),
      add_sub_cancel_left, mul_assoc]
  · refine ⟨right, ?_⟩
    filter_upwards [cont.eventually sides] with a ha ha'
    rw [ha.2 (le_add_of_nonneg_right (mul_nonneg ha' pos)), add_sub_cancel_left, mul_assoc]

/-- An outgoing germ in the original chart. No choice of side of the
graph or non-tangency condition is part of this definition. -/
def GraphBranch {α : Type} [Preorder α] [TopologicalSpace α]
    (g : α → Sphere) (t : α) (x : ℝ) (h : ℝ → ℝ) : Prop :=
  (∃ b, t < b) → ∃ w, t < w ∧ ∃ (dx dy : ℝ) (scale : α → ℝ),
    ContinuousAt scale t ∧ scale t = 0 ∧ StrictMonoOn scale (Icc t w) ∧
      ∀ z ∈ Icc t w, g z = ((x + scale z * dx, h x + scale z * dy) : Plane)

/-- An isolated contact with the graph cannot shear to a horizontal
segment directed inwards. At an endpoint an outward ray is possible. -/
private theorem off_of_isolated {g : ℝ → ℝ} {x dx dy slope a : ℝ}
    (hx : x ∈ Icc (-1 : ℝ) 1) (ha : 0 < a)
    (lower : -1 < x → -1 < x + a * dx) (upper : x < 1 → x + a * dx < 1)
    (affine : g (x + a * dx) = g x + a * (dx * slope))
    (isolated : x + a * dx ∈ Icc (-1 : ℝ) 1 → g x + a * dy ≠ g (x + a * dx)) :
    OffSegment x dx (dy - dx * slope) := by
  by_cases tangent : dy = dx * slope
  · have out : x + a * dx ∉ Icc (-1 : ℝ) 1 :=
      fun hin => isolated hin (by rw [tangent, affine])
    rcases lt_or_ge (x + a * dx) (-1) with below | above
    · have eq := hx.1.eq_or_lt.resolve_right fun h => (lower h).not_ge below.le
      exact .inr (.inr ⟨eq.symm, lt_of_not_ge fun hd =>
        below.not_ge (hx.1.trans (le_add_of_nonneg_right (mul_nonneg ha.le hd)))⟩)
    · have high : 1 < x + a * dx := lt_of_not_ge fun h => out ⟨above, h⟩
      have eq := hx.2.eq_or_lt.resolve_right fun h => (upper h).not_ge high.le
      exact .inr (.inl ⟨eq, lt_of_not_ge fun hd =>
        high.not_ge ((add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos ha.le hd)).trans hx.2)⟩)
  exact .inl (sub_ne_zero.mpr tangent)

theorem GraphBranch.shear_radial {α : Type} [TopologicalSpace α] [LinearOrder α]
    [OrderTopology α] [DenselyOrdered α] {g : α → Sphere} {t : α}
    {x : ℝ} {h : ℝ → ℝ} (branch : GraphBranch g t x h) (hh : Continuous h)
    (hx : x ∈ Icc (-1 : ℝ) 1) (sides : AffineSides h x)
    (isolated : ∀ᶠ z in 𝓝 t, ∀ u ∈ Icc (-1 : ℝ) 1, g z = ((u, h u) : Plane) → z = t) :
    RadialBranch (shear h hh ∘ g) t x := by
  intro existsAbove
  obtain ⟨w, hw, dx, dy, scale, cont, zero, mono, coords⟩ := branch existsAbove
  obtain ⟨m, hm⟩ := sides.along_ray dx
  have tend : Tendsto scale (𝓝 t) (𝓝 0) := zero ▸ cont.tendsto
  have coord : Tendsto (fun z => x + scale z * dx) (𝓝 t) (𝓝 x) := by
    simpa [zero] using ((cont.mul_const dx).const_add x).tendsto
  have low : ∀ᶠ u in 𝓝 x, -1 < x → -1 < u := by
    by_cases h : -1 < x
    · filter_upwards [Ioi_mem_nhds h] with u hu _ using hu
    exact Eventually.of_forall fun _ e => (h e).elim
  have high : ∀ᶠ u in 𝓝 x, x < 1 → u < 1 := by
    by_cases h : x < 1
    · filter_upwards [Iio_mem_nhds h] with u hu _ using hu
    exact Eventually.of_forall fun _ e => (h e).elim
  have near := (tend.eventually hm).and ((coord.eventually low).and
    ((coord.eventually high).and isolated))
  obtain ⟨v, hv, localData⟩ := exists_Ico_subset_of_mem_nhds near existsAbove
  obtain ⟨u, hu, hu'⟩ := exists_between (lt_min hw hv)
  have sub : Icc t u ⊆ Icc t w := Icc_subset_Icc le_rfl (lt_min_iff.mp hu').1.le
  have small : Icc t u ⊆ Ico t v := Icc_subset_Ico_right (lt_min_iff.mp hu').2
  refine ⟨u, hu, dx, dy - dx * m, scale, ?_, zero, mono.mono sub, ?_⟩
  · have hu₀ := right_mem_Icc.mpr hu.le
    have pos : 0 < scale u := zero ▸ mono (left_mem_Icc.mpr hw.le) (sub hu₀) hu
    obtain ⟨affine, lower, upper, unique⟩ := localData (small hu₀)
    apply off_of_isolated hx pos lower upper (affine pos.le)
    intro inside heq
    exact hu.ne' (unique _ inside (by rw [coords u (sub hu₀), heq]))
  · intro z hz
    have nonneg : 0 ≤ scale z :=
      zero ▸ mono.monotoneOn (left_mem_Icc.mpr hw.le) (sub hz) hz.1
    rw [Function.comp_apply, coords z (sub hz), shear_apply, (localData (small hz)).1 nonneg,
      add_sub_add_left_eq_sub, mul_sub]

variable {S : S2JordanSchoenfliesModel} {G : SimpleGraphFin}
variable [TopologicalSpace S.Point] {T : TopologicalS2Thrackle S G}

structure GraphPath (P : ParameterizedEdges T) (c : Cut G) where
  ψ : S.Point ≃ₜ Sphere
  h : ℝ → ℝ
  continuous : Continuous h
  first : ∀ t : I, ψ (orientedPath P c.e1 c.v1 c.u c.ends1.symm t) =
    (((t : ℝ) - 1, h ((t : ℝ) - 1)) : Plane)
  second : ∀ t : I, ψ (orientedPath P c.e2 c.u c.v2 c.ends2 t) =
    (((t : ℝ), h t) : Plane)
  germs : ∀ e, c.Residual e → ∀ t, ∀ x ∈ Icc (-1 : ℝ) 1,
    ψ (P.edgePath e t) = ((x, h x) : Plane) →
      AffineSides h x ∧ GraphBranch (ψ ∘ P.edgePath e) t x h ∧
      GraphBranch (α := Iᵒᵈ) (ψ ∘ P.edgePath e) t x h

namespace GraphPath

variable {P : ParameterizedEdges T} {c : Cut G} (A : GraphPath P c)

/-- The graph between the two outer endpoints consists precisely
of the two oriented path images. -/
theorem onPath_iff (exactArcs : ExactArcs T) (p : S.Point) :
    c.OnPath T p ↔ ∃ x ∈ Icc (-1 : ℝ) 1, A.ψ p = ((x, A.h x) : Plane) := by
  rw [Cut.OnPath, ← range_iff P exactArcs, ← range_iff P exactArcs,
    ← (orientedPath_spec P c.e1 c.v1 c.u c.ends1.symm).2,
    ← (orientedPath_spec P c.e2 c.u c.v2 c.ends2).2]
  constructor
  · rintro (⟨t, rfl⟩ | ⟨t, rfl⟩)
    · exact ⟨_, ⟨by linarith [t.2.1], by linarith [t.2.2]⟩, A.first t⟩
    · exact ⟨_, ⟨by linarith [t.2.1], t.2.2⟩, A.second t⟩
  · rintro ⟨x, ⟨low, high⟩, eq⟩
    rcases le_total x 0 with left | right
    · let t : I := ⟨x + 1, by constructor <;> linarith⟩
      refine .inl ⟨t, A.ψ.injective ?_⟩
      rw [A.first, eq, show (t : ℝ) - 1 = x from add_sub_cancel_right x 1]
    · exact .inr ⟨⟨x, right, high⟩, A.ψ.injective ((A.second ⟨x, right, high⟩).trans eq.symm)⟩

/-- A residual edge has at most two contacts, so removing t from
the set of its graph parameters leaves a closed set missing t. -/
theorem isolated (exactArcs : ExactArcs T) {e : Fin G.numEdges} (he : c.Residual e) (t : I) :
    ∀ᶠ z in 𝓝 t, ∀ u ∈ Icc (-1 : ℝ) 1,
      A.ψ (P.edgePath e z) = ((u, A.h u) : Plane) → z = t := by
  obtain ⟨p, q, only, _⟩ := c.encounters T he
  have finite : {z | c.OnPath T (P.edgePath e z)}.Finite := by
    apply (((finite_singleton q).insert p).preimage (P.injective e).injOn).subset
    intro z hz
    exact (only _).mp ⟨(range_iff P exactArcs e _).mp ⟨z, rfl⟩, hz⟩
  have avoid := (finite.sdiff (t := {t})).isClosed.isOpen_compl.mem_nhds
    (show t ∉ {z | c.OnPath T (P.edgePath e z)} \ {t} from fun h => h.2 rfl)
  filter_upwards [avoid] with z hz u hu eq
  by_contra ne
  exact hz ⟨(A.onPath_iff exactArcs _).mpr ⟨u, hu, eq⟩, ne⟩

noncomputable def flat : S.Point ≃ₜ Sphere :=
  A.ψ.trans (shear A.h A.continuous)

theorem radial (exactArcs : ExactArcs T) {e : Fin G.numEdges}
    (he : c.Residual e) (t : I) (ht : c.OnPath T (P.edgePath e t)) :
    Radial (A.flat ∘ P.edgePath e) t := by
  obtain ⟨x, hx, eq⟩ := (A.onPath_iff exactArcs _).mp ht
  obtain ⟨sides, right, left⟩ := A.germs e he t x hx eq
  have iso := A.isolated exactArcs he t
  refine ⟨(A.flat.continuous.comp (P.edgePath e).continuous).continuousAt, x, hx, ?_,
    right.shear_radial A.continuous hx sides iso,
    left.shear_radial A.continuous hx sides iso⟩
  rw [Function.comp_apply, flat, Homeomorph.trans_apply, eq, shear_graph]

/-- Feed the graph chart directly into the straight-cut constructions. -/
noncomputable def straight (exactArcs : ExactArcs T) : Straight P c where
  φ := A.flat
  first t := by rw [flat, Homeomorph.trans_apply, A.first, shear_graph]
  second t := by rw [flat, Homeomorph.trans_apply, A.second, shear_graph]
  radial _ he t ht := A.radial exactArcs he t ht

end GraphPath

end Db666.D2Geometry

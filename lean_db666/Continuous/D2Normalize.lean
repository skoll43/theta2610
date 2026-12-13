import D2Scale
import D2NoSeams
import D2Ordered

/-!
One positive vertical dilation separates the vertex rays from the seams.
For a ray with a nonzero vertical component, any factor larger than
|dx|/|dy| works. A horizontal ray can only leave through the outer side
of one of the end caps. No compactness of a space of directions is needed.
-/

open Set Filter Topology
open scoped unitInterval

namespace Db666.D2Geometry

open D2Plane D2Incidence ContinuousCrossingOrder

private def Steep (x dx dy : ℝ) : Prop :=
  (x = -1 → dx < |dy|) ∧ (x = 1 → -dx < |dy|) ∧ (x = 0 → |dx| < |dy|)

private theorem steep_eventually {x u v : ℝ} (off : OffSegment x u v) :
    ∀ᶠ M : ℝ in atTop, Steep x u (M * v) := by
  rcases off with ne | ⟨rfl, h⟩ | ⟨rfl, h⟩
  · filter_upwards [eventually_gt_atTop (|u| / |v|), eventually_gt_atTop (0 : ℝ)]
      with M h hm
    have lt : |u| < |M * v| := by
      rw [abs_mul, abs_of_pos hm]
      exact (div_lt_iff₀ (abs_pos.mpr ne)).mp h
    exact ⟨fun _ => (le_abs_self _).trans_lt lt,
      fun _ => (neg_le_abs _).trans_lt lt, fun _ => lt⟩
  · exact Eventually.of_forall fun M =>
      ⟨by norm_num, fun _ => (neg_lt_zero.mpr h).trans_le (abs_nonneg _), by norm_num⟩
  · exact Eventually.of_forall fun M =>
      ⟨fun _ => h.trans_le (abs_nonneg _), by norm_num, by norm_num⟩

private theorem Steep.mul {x u v s : ℝ} (h : Steep x u v) (hs : 0 < s) :
    Steep x (s * u) (s * v) := by
  unfold Steep
  rw [abs_mul, abs_mul, abs_of_pos hs, ← mul_neg]
  exact ⟨fun e => mul_lt_mul_of_pos_left (h.1 e) hs,
    fun e => mul_lt_mul_of_pos_left (h.2.1 e) hs,
    fun e => mul_lt_mul_of_pos_left (h.2.2 e) hs⟩

private theorem steep_germ {α : Type} [TopologicalSpace α] [LinearOrder α]
    [OrderTopology α] {g : α → Sphere} {t : α} {x : ℝ} (h : RadialBranch g t x) :
    ∀ᶠ M : ℝ in atTop, ∀ hm : 0 < M, ∀ᶠ z in 𝓝 t, t < z →
      ∃ u v : ℝ, verticalScale M hm (g z) = ((x + u, v) : Plane) ∧ Steep x u v := by
  by_cases right : ∃ b, t < b
  · obtain ⟨w, hw, u, v, s, off, zero, inc, ray⟩ := h right
    filter_upwards [steep_eventually off] with M hM hm
    filter_upwards [eventually_lt_nhds hw] with z hzw htz
    have hz : z ∈ Icc t w := ⟨htz.le, hzw.le⟩
    have hs : 0 < s z := zero ▸ inc (left_mem_Icc.mpr hw.le) hz htz
    refine ⟨s z * u, s z * (M * v), ?_, hM.mul hs⟩
    rw [ray z hz, verticalScale_coe, mul_left_comm M (s z)]
  exact Eventually.of_forall fun _ _ =>
    Eventually.of_forall fun z hz => (right ⟨z, hz⟩).elim

variable {S : S2JordanSchoenfliesModel} {G : SimpleGraphFin}
variable [TopologicalSpace S.Point] {T : TopologicalS2Thrackle S G}
variable {P : ParameterizedEdges T} {c : Cut G}

/-- Quantify over the actual contacts, a finite subset of edge × I. -/
theorem eventually_contacts {β : Type} {F : Filter β} (P : ParameterizedEdges T)
    (c : Cut G) (exactArcs : ExactArcs T) (R : β → Fin G.numEdges → I → Prop)
    (each : ∀ e, c.Residual e → ∀ t, c.OnPath T (P.edgePath e t) →
      ∀ᶠ m in F, R m e t) :
    ∀ᶠ m in F, ∀ e, c.Residual e → ∀ t, c.OnPath T (P.edgePath e t) → R m e t := by
  apply eventually_all.mpr
  intro e
  apply eventually_imp_distrib_left.mpr
  intro he
  obtain ⟨p, q, h, _⟩ := c.encounters T he
  have fin : {t | c.OnPath T (P.edgePath e t)}.Finite := by
    apply (((finite_singleton q).insert p).preimage (P.injective e).injOn).subset
    intro t ht
    exact (h _).mp ⟨(range_iff P exactArcs e _).mp ⟨t, rfl⟩, ht⟩
  exact (eventually_all_finite fin).mpr (each e he)

/-- The dilation works on both sides of every contact, also at endpoints. -/
theorem Radial.steep_scale {g : I → Sphere} {t : I} (rad : Radial g t) :
    ∀ᶠ M : ℝ in atTop, ∀ hm : 0 < M, StrictCones (verticalScale M hm ∘ g) t := by
  obtain ⟨_, x, _, origin, R, L⟩ := rad
  filter_upwards [steep_germ R, steep_germ (α := Iᵒᵈ) L] with M hr hl hm
  let f := verticalScale M hm ∘ g
  have at_t : f t = ((x, 0) : Plane) := by simp [f, origin]
  have near : ∀ᶠ z in 𝓝 t, z ≠ t → ∃ u v : ℝ, f z = ((x+u,v) : Plane) ∧
      Steep x u v := by
    filter_upwards [hr hm, hl hm] with z h₁ h₂ ne
    exact (lt_or_gt_of_ne ne).elim h₂ h₁
  constructor
  · intro h
    have eq : x = -1 := congrArg Prod.fst (OnePoint.coe_injective (at_t.symm.trans h))
    filter_upwards [near] with z hz ne
    obtain ⟨u,v,e,hv⟩ := hz ne
    exact ⟨u,v,eq ▸ e,hv.1 eq⟩
  · intro h
    have eq : x = 1 := congrArg Prod.fst (OnePoint.coe_injective (at_t.symm.trans h))
    filter_upwards [near] with z hz ne
    obtain ⟨u,v,e,hv⟩ := hz ne
    exact ⟨u,v,eq ▸ e,hv.2.1 eq⟩
  · intro h
    have eq : x = 0 := congrArg Prod.fst (OnePoint.coe_injective (at_t.symm.trans h))
    filter_upwards [near] with z hz ne
    obtain ⟨u,v,e,hv⟩ := hz ne
    exact ⟨u,v,by simpa only [eq, zero_add] using e,hv.2.2 eq⟩

def Straight.Strict (A : Straight P c) : Prop :=
  ∀ e, c.Residual e → ∀ t, c.OnPath T (P.edgePath e t) →
    StrictCones (A.φ ∘ P.edgePath e) t

theorem Straight.Strict.fits {A : Straight P c} (h : A.Strict) : A.Fits :=
  fun e he t ht => (h e he t ht).weak

theorem Straight.strict_scale (A : Straight P c) (exactArcs : ExactArcs T) :
    ∀ᶠ M : ℝ in atTop, ∀ hm : 0 < M, (A.scale M hm).Strict := by
  let prop := fun (M : ℝ) e t => ∀ hm : 0 < M,
    StrictCones ((A.scale M hm).φ ∘ P.edgePath e) t
  have all := eventually_contacts (F := atTop) P c exactArcs prop
    (fun e he t ht => (A.radial e he t ht).steep_scale)
  exact all.mono fun _ h hm e he t ht => h e he t ht hm

theorem Straight.normalize (A : Straight P c) (exactArcs : ExactArcs T) :
    ∃ (M : ℝ) (hm : 0 < M), (A.scale M hm).Strict := by
  obtain ⟨M,hM,h⟩ := ((eventually_gt_atTop (0 : ℝ)).and (A.strict_scale exactArcs)).exists
  exact ⟨M,hM,h hM⟩

end Db666.D2Geometry

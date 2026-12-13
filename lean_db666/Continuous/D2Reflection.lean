import D2Signed
import D2Alternates

/-!
# D2-01. Reflection of a straightening chart

Vertical reflection fixes the oriented path pointwise, including every
contact. It also preserves radiality and alternation. The incoming sides
are reversed, so agreement on signs across charts needs an additional
orientation condition whenever the cut has an interior crossing.
-/

open Set Filter Topology
open scoped unitInterval

namespace Db666.D2Geometry

open D2Incidence D2Plane ContinuousCrossingOrder D2Orientation

noncomputable section

def verticalReflect : Sphere ≃ₜ Sphere :=
  Homeomorph.onePointCongr
    { toFun := fun p : Plane => (p.1, -p.2)
      invFun := fun p : Plane => (p.1, -p.2)
      left_inv := fun p => Prod.ext rfl (neg_neg p.2)
      right_inv := fun p => Prod.ext rfl (neg_neg p.2)
      continuous_toFun := continuous_fst.prodMk continuous_snd.neg
      continuous_invFun := continuous_fst.prodMk continuous_snd.neg }

@[simp] theorem verticalReflect_coe (x y : ℝ) :
    verticalReflect ((x, y) : Plane) = ((x, -y) : Plane) := rfl

theorem RadialBranch.reflect {α : Type} [Preorder α] {g : α → Sphere} {t : α} {x : ℝ}
    (branch : RadialBranch g t x) : RadialBranch (verticalReflect ∘ g) t x := by
  intro room
  obtain ⟨w, hw, dx, dy, speed, off, hz, inc, ray⟩ := branch room
  refine ⟨w, hw, dx, -dy, speed, off.imp neg_ne_zero.mpr id, hz, inc, ?_⟩
  intro z hzw
  rw [Function.comp_apply, ray z hzw, verticalReflect_coe, mul_neg]

theorem Radial.reflect {g : I → Sphere} {t : I} (rad : Radial g t) :
    Radial (verticalReflect ∘ g) t := by
  obtain ⟨cont, x, hx, origin, right, left⟩ := rad
  refine ⟨verticalReflect.continuous.continuousAt.comp cont, x, hx, ?_,
    right.reflect, left.reflect⟩
  rw [Function.comp_apply, origin, verticalReflect_coe, neg_zero]

theorem Alternates.reflect {g : I → Sphere} {t : I} (alt : Alternates g t) :
    Alternates (verticalReflect ∘ g) t := by
  constructor
  · refine alt.2.mono ?_
    rintro z ⟨x, y, eq, hy⟩
    exact ⟨x, -y, congrArg verticalReflect eq, neg_pos.mpr hy⟩
  · refine alt.1.mono ?_
    rintro z ⟨x, y, eq, hy⟩
    exact ⟨x, -y, congrArg verticalReflect eq, neg_neg_of_pos hy⟩

private theorem branch_upper_reflect {α : Type} [TopologicalSpace α] [LinearOrder α]
    [OrderTopology α] {g : α → Sphere} {t : α} {x : ℝ}
    (inside : x ∈ Ioo (-1 : ℝ) 1) (branch : RadialBranch g t x) (room : ∃ u, t < u) :
    ∀ᶠ z in 𝓝 t, t < z → (Upper (verticalReflect (g z)) ↔ ¬ Upper (g z)) := by
  obtain ⟨w, hw, dx, dy, speed, off, hz, inc, ray⟩ := branch room
  have hdy : dy ≠ 0 := off.resolve_right fun h =>
    h.elim (fun p => inside.2.ne p.1) (fun p => inside.1.ne' p.1)
  filter_upwards [Iio_mem_nhds hw] with z hzw htz
  have h : z ∈ Icc t w := ⟨htz.le, le_of_lt hzw⟩
  have pos : 0 < speed z := hz ▸ inc (left_mem_Icc.mpr hw.le) h htz
  rw [ray z h, verticalReflect_coe, upper_coe_iff, upper_coe_iff, neg_pos, not_lt]
  exact ⟨le_of_lt, fun hle => hle.lt_of_ne (mul_ne_zero pos.ne' hdy)⟩

/-- Away from the two endpoints, radiality rules out a horizontal
branch. Thus reflection exchanges the two open sides on both germs. -/
theorem Switch.reflect {g : I → Sphere} {t : I} {s : Bool} {x : ℝ}
    (sw : Switch g t s) (rad : Radial g t) (origin : g t = ((x, 0) : Plane))
    (hx : x ∈ Ioo (-1) 0 ∪ Ioo 0 1) (mid : 0 < t ∧ t < 1) :
    Switch (verticalReflect ∘ g) t (!s) := by
  have inside : x ∈ Ioo (-1 : ℝ) 1 := by
    rcases hx with h | h
    · exact ⟨h.1, h.2.trans zero_lt_one⟩
    · exact ⟨neg_one_lt_zero.trans h.1, h.2⟩
  obtain ⟨_, u, _, eq, outgoing, incoming⟩ := rad
  have same : u = x := congrArg Prod.fst (OnePoint.coe_injective (eq.symm.trans origin))
  subst u
  have left := branch_upper_reflect (α := Iᵒᵈ) inside incoming ⟨0, mid.1⟩
  have right := branch_upper_reflect inside outgoing ⟨1, mid.2⟩
  filter_upwards [sw, left, right] with z hs hl hr ne
  have flip : Upper (verticalReflect (g z)) ↔ ¬ Upper (g z) :=
    (lt_or_gt_of_ne ne).elim (fun h => hl h) (fun h => hr h)
  rw [Function.comp_apply, flip, hs ne]
  split <;> simp

variable {S : S2JordanSchoenfliesModel} {G : SimpleGraphFin}
variable [TopologicalSpace S.Point] {T : TopologicalS2Thrackle S G}
variable {P : ParameterizedEdges T} {c : Cut G} {A : Straight P c}

def Straight.reflect (A : Straight P c) : Straight P c where
  φ := A.φ.trans verticalReflect
  first t := by rw [Homeomorph.trans_apply, A.first, verticalReflect_coe, neg_zero]
  second t := by rw [Homeomorph.trans_apply, A.second, verticalReflect_coe, neg_zero]
  radial e he t ht := (A.radial e he t ht).reflect

@[simp] theorem Straight.reflect_apply (A : Straight P c) (p : S.Point) :
    A.reflect.φ p = verticalReflect (A.φ p) := rfl

def BankContact.reflect (i : BankContact A) : BankContact A.reflect :=
  ⟨i.e, i.t, i.x, i.residual, i.interior, by rw [Straight.reflect_apply, i.pos,
    verticalReflect_coe, neg_zero]⟩

@[simp] theorem BankContact.reflect_e (i : BankContact A) : i.reflect.e = i.e := rfl
@[simp] theorem BankContact.reflect_t (i : BankContact A) : i.reflect.t = i.t := rfl
@[simp] theorem BankContact.reflect_x (i : BankContact A) : i.reflect.x = i.x := rfl
@[simp] theorem BankContact.reflect_arm (i : BankContact A) : i.reflect.arm = i.arm := rfl
@[simp] theorem BankContact.reflect_forward (i : BankContact A) :
    i.reflect.forward = i.forward := rfl

theorem BankContact.reflect_switch (i : BankContact A) (exactArcs : ExactArcs T)
    {s : Bool} (sw : Switch (A.φ ∘ P.edgePath i.e) i.t s) :
    Switch (A.reflect.φ ∘ P.edgePath i.reflect.e) i.reflect.t (!s) :=
  sw.reflect (A.radial _ i.residual _ (i.on_path exactArcs)) i.pos i.interior (i.mid exactArcs)

/-- The uniquely recovered incoming sign at an alternating contact
is complemented by reflection. -/
theorem BankContact.reflect_alternating (i : BankContact A) (exactArcs : ExactArcs T)
    (alt : Alternates (A.φ ∘ P.edgePath i.e) i.t) :
    ∃! s, Switch (A.φ ∘ P.edgePath i.e) i.t s ∧
      Switch (A.reflect.φ ∘ P.edgePath i.reflect.e) i.reflect.t (!s) := by
  obtain ⟨s, sw, unique⟩ := switch_of_alternates (A.radial _ i.residual _ (i.on_path exactArcs))
    i.pos i.interior (i.mid exactArcs) alt
  exact ⟨s, ⟨sw, i.reflect_switch exactArcs sw⟩, fun b h => unique b h.1⟩

theorem ReadsSigns.reflect {sign : Fin G.numEdges → Fin G.numEdges → Bool}
    (read : ReadsSigns A sign) (exactArcs : ExactArcs T) :
    ReadsSigns A.reflect (fun e f => !(sign e f)) := by
  intro j
  have eq : A.φ (P.edgePath j.e j.t) = ((j.x, 0) : Plane) := by
    apply verticalReflect.injective
    rw [show verticalReflect (A.φ (P.edgePath j.e j.t)) = _ from j.pos,
      verticalReflect_coe, neg_zero]
  let i : BankContact A := ⟨j.e, j.t, j.x, j.residual, j.interior, eq⟩
  have flip : along j.forward (!(sign j.e j.arm)) = !(along j.forward (sign j.e j.arm)) := by
    cases j.forward <;> rfl
  rw [flip]
  exact i.reflect_switch exactArcs (read i)

/-- With at least one contact, the two charts cannot read the same
assignment. Alternation need not be assumed for this obstruction. -/
theorem BankContact.no_common_signs (i : BankContact A) (exactArcs : ExactArcs T) :
    ¬ ∃ sign, ReadsSigns A sign ∧ ReadsSigns A.reflect sign := by
  rintro ⟨sign, read, mirrored⟩
  have eq := (i.reflect_switch exactArcs (read i)).unique (mirrored i.reflect) (i.mid exactArcs)
  exact Bool.not_ne_self _ eq

end

end Db666.D2Geometry

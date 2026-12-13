import D2Switch
import D2Scale

/-!
# D2-01. Recovering the incoming sign from an unoriented crossing

On each radial branch through an interior point of a cut edge, the
vertical coordinate has constant strict sign away from the contact.
Visits to both open half-planes force the two signs to be opposite.
-/

open Set Filter Topology
open scoped unitInterval

namespace Db666.D2Geometry

open D2Plane

def Alternates (g : I → Sphere) (t : I) : Prop :=
  (∃ᶠ z in 𝓝 t, Upper (g z)) ∧
  (∃ᶠ z in 𝓝 t, ∃ x y : ℝ, g z = ((x, y) : Plane) ∧ y < 0)

private def Below (p : Sphere) : Prop := ∃ x y : ℝ, p = ((x, y) : Plane) ∧ y < 0

private theorem below_coe_iff (x y : ℝ) : Below ((x, y) : Plane) ↔ y < 0 := by
  constructor
  · rintro ⟨u, v, e, hv⟩
    have hy : y = v := congrArg Prod.snd (OnePoint.coe_injective e)
    exact hy.symm ▸ hv
  · exact fun hy => ⟨x, y, rfl, hy⟩

private theorem branch_side {α : Type} [TopologicalSpace α] [LinearOrder α] [OrderTopology α]
    {g : α → Sphere} {t : α} {x : ℝ} (hx : x ∈ Ioo (-1 : ℝ) 1)
    (branch : RadialBranch g t x) (room : ∃ u, t < u) :
    ∃ s : Bool, ∀ᶠ z in 𝓝 t, t < z →
      (Upper (g z) ↔ s = true) ∧ (Below (g z) ↔ s = false) := by
  obtain ⟨w, hw, dx, dy, scale, off, hz, inc, ray⟩ := branch room
  have hdy : dy ≠ 0 := off.resolve_right fun h =>
    h.elim (fun p => hx.2.ne p.1) (fun p => hx.1.ne' p.1)
  refine ⟨decide (0 < dy), ?_⟩
  filter_upwards [Iio_mem_nhds hw] with z hzw htz
  have h : z ∈ Icc t w := ⟨htz.le, le_of_lt hzw⟩
  have pos : 0 < scale z := hz ▸ inc (left_mem_Icc.mpr hw.le) h htz
  rw [ray z h, upper_coe_iff, below_coe_iff, (verticalScale_sign _ pos dy).1,
    (verticalScale_sign _ pos dy).2.2]
  rcases lt_or_gt_of_ne hdy with neg | pos
  · simp [neg, neg.not_gt]
  · simp [pos, pos.not_gt]

theorem switch_of_alternates {g : I → Sphere} {t : I} {x : ℝ}
    (rad : Radial g t) (ht : g t = ((x, (0 : ℝ)) : Plane))
    (hx : x ∈ Ioo (-1) 0 ∪ Ioo 0 1) (mid : 0 < t ∧ t < 1)
    (alt : Alternates g t) : ∃! s, Switch g t s := by
  have inside : x ∈ Ioo (-1 : ℝ) 1 := by
    rcases hx with h | h
    · exact ⟨h.1, h.2.trans zero_lt_one⟩
    · exact ⟨(neg_one_lt_zero.trans h.1), h.2⟩
  obtain ⟨_, u, _, hu, outgoing, incoming⟩ := rad
  have ex : u = x := congrArg Prod.fst (OnePoint.coe_injective (hu.symm.trans ht))
  subst u
  obtain ⟨l, hl⟩ := branch_side (α := Iᵒᵈ) inside incoming ⟨0, mid.1⟩
  obtain ⟨r, hr⟩ := branch_side inside outgoing ⟨1, mid.2⟩
  have sides : ∀ᶠ z in 𝓝 t, z ≠ t →
      (Upper (g z) ↔ (if z < t then l else r) = true) ∧
      (Below (g z) ↔ (if z < t then l else r) = false) := by
    filter_upwards [hl, hr] with z left right hzt
    rcases lt_or_gt_of_ne hzt with lt | gt
    · rw [ite_eq_left lt]
      exact left lt
    · rw [ite_eq_right gt.not_gt]
      exact right gt
  have opp : r = !l := by
    apply Bool.eq_not_of_ne
    intro same
    subst r
    obtain ⟨a, up, ha⟩ := (alt.1.and_eventually sides).exists
    obtain ⟨b, low, hb⟩ := (alt.2.and_eventually sides).exists
    have hat : a ≠ t := by
      rintro rfl
      rw [ht, upper_coe_iff] at up
      exact lt_irrefl _ up
    have hbt : b ≠ t := by
      rintro rfl
      change Below (g b) at low
      rw [ht, below_coe_iff] at low
      exact lt_irrefl _ low
    have hp : l = true := by simpa using (ha hat).1.mp up
    have hn : l = false := by simpa using (hb hbt).2.mp low
    exact Bool.noConfusion (hp.symm.trans hn)
  have sw : Switch g t l := by
    filter_upwards [sides] with z hs hzt
    simpa only [opp] using (hs hzt).1
  exact ⟨l, sw, fun _ other => other.unique sw mid⟩

theorem upper_scale_iff (p : Sphere) (M : ℝ) (hm : 0 < M) :
    Upper (verticalScale M hm p) ↔ Upper p := by
  induction p using OnePoint.rec with
  | infty => rfl
  | coe p =>
    obtain ⟨x, y⟩ := p
    rw [verticalScale_coe, upper_coe_iff, upper_coe_iff]
    exact (verticalScale_sign M hm y).1

theorem Switch.scale {g : I → Sphere} {t : I} {sign : Bool}
    (h : Switch g t sign) (M : ℝ) (hm : 0 < M) :
    Switch (verticalScale M hm ∘ g) t sign := by
  filter_upwards [h] with z hz ne
  exact (upper_scale_iff (g z) M hm).trans (hz ne)

end Db666.D2Geometry

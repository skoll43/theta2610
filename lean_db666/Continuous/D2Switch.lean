import D2Radial
import D2PortLimit

/-!
# D2-01. The oriented crossing and its two bank ports

The sign describes which side of the straightened path the incoming
branch occupies. The outgoing branch must occupy the opposite side.
-/

open Set Filter Topology
open scoped unitInterval

namespace Db666.D2Geometry

open D2Plane

def Upper (p : Sphere) : Prop := ∃ x y : ℝ, p = ((x, y) : Plane) ∧ 0 < y

theorem upper_coe_iff (x y : ℝ) : Upper ((x, y) : Plane) ↔ 0 < y := by
  constructor
  · rintro ⟨u, v, e, hv⟩
    have hy : y = v := congrArg Prod.snd (OnePoint.coe_injective e)
    exact hy.symm ▸ hv
  · exact fun hy => ⟨x, y, rfl, hy⟩

def Switch (g : I → Sphere) (t : I) (sign : Bool) : Prop :=
  ∀ᶠ z in 𝓝 t, z ≠ t → (Upper (g z) ↔ (if z < t then sign else !sign) = true)

theorem Switch.unique {g : I → Sphere} {t : I} {sign sign' : Bool}
    (sw : Switch g t sign) (sw' : Switch g t sign') (mid : 0 < t ∧ t < 1) :
    sign = sign' := by
  unfold Switch at sw sw'
  obtain ⟨v, hv, h⟩ := exists_Ioc_subset_of_mem_nhds (inter_mem sw sw') ⟨0, mid.1⟩
  obtain ⟨z, hz, hzt⟩ := exists_between hv
  obtain ⟨p, q⟩ := h (show z ∈ Ioc v t from ⟨hz, hzt.le⟩)
  apply Bool.eq_iff_iff.mpr
  simpa only [ite_eq_left hzt] using (p hzt.ne).symm.trans (q hzt.ne)

/-- The forward and reverse banks occur in opposite order along the perimeter. -/
noncomputable def bankIndex (x : ℝ) (bit : Bool) : Fin 8 :=
  if x < 0 then if bit then 0 else 6 else if bit then 2 else 4

theorem BankPort.mem_bankIndex {p : Sphere} {x r q : ℝ} {sign : Bool}
    (port : BankPort x r q p) (hr : 0 < r) (side : Upper p ↔ sign = true) :
    p ∈ stretch r (bankIndex x sign) := by
  have above (e : p = ((q, r) : Plane)) : sign = true :=
    side.mp ⟨q, r, e, hr⟩
  have below (e : p = ((q, -r) : Plane)) : sign = false := by
    apply Bool.eq_false_of_not_eq_true
    rw [← side, e, upper_coe_iff]
    exact (neg_nonpos.mpr hr.le).not_gt
  unfold BankPort at port
  unfold bankIndex
  by_cases left : x < 0
  · rw [ite_eq_left left] at port ⊢
    rcases port.2 with ⟨e, h⟩ | ⟨e, h⟩
    · rw [above e]; exact h
    · rw [below e]; exact h
  · rw [ite_eq_right left] at port ⊢
    rcases port.2 with ⟨e, h⟩ | ⟨e, h⟩
    · rw [above e]; exact h
    · rw [below e]; exact h

/-- Every sufficiently thin sublevel piece through the contact enters
on the indicated bank and exits on its opposite. -/
theorem switch_ports {g : I → Sphere} {t : I} {x : ℝ} {sign : Bool}
    (rad : Radial g t) (ht : g t = ((x, (0 : ℝ)) : Plane))
    (hx : x ∈ Ioo (-1) 0 ∪ Ioo 0 1) (mid : 0 < t ∧ t < 1) (sw : Switch g t sign) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ a b, Piece (height ∘ g) r t a b →
      g a ∈ stretch r (bankIndex x sign) ∧ g b ∈ stretch r (bankIndex x (!sign)) := by
  have rise := radial_rise rad
  let U := {z | z ≠ t → (Upper (g z) ↔ (if z < t then sign else !sign) = true)}
  have near := piece_near rise rad.height_zero (U := U) sw
  have banks := piece_port rad.1 ht hx rise (V := univ) univ_mem
  filter_upwards [near, banks, self_mem_nhdsWithin] with r hnear ports hr a b j
  obtain ⟨ha, hb⟩ := hnear a b j
  obtain ⟨_, hat, ea⟩ := j.incoming mid.1
  obtain ⟨htb, _, eb⟩ := j.outgoing mid.2
  have hab := j.before.trans j.after
  obtain ⟨_, _, pa⟩ := ports a b j a (left_mem_Icc.mpr hab) ea
  obtain ⟨_, _, pb⟩ := ports a b j b (right_mem_Icc.mpr hab) eb
  refine ⟨pa.mem_bankIndex hr ?_, pb.mem_bankIndex hr ?_⟩
  · simpa only [ite_eq_left hat] using ha hat.ne
  · simpa only [ite_eq_right htb.not_gt] using hb htb.ne'

end Db666.D2Geometry

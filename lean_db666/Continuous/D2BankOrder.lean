import D2PortLimit

/-!
# D2-01. Simultaneous order of the bank ports

For two distinct horizontal contacts, use their midpoint to separate all
ports at the first contact from all ports at the second. Finiteness makes
one range of positive widths work for every ordered pair.
-/

open Set Filter Topology
open scoped unitInterval

namespace Db666.D2Geometry

open D2Plane

/-- The coordinates follow the orientation of the straightened path.
Reading the lower banks in boundary order reverses this order. -/
theorem bank_order {ι : Type*} [Finite ι] (g : ι → I → Sphere) (t : ι → I) (x : ι → ℝ)
    (hg : ∀ i, ContinuousAt (g i) (t i))
    (ht : ∀ i, g i (t i) = ((x i, (0 : ℝ)) : Plane))
    (hx : ∀ i, x i ∈ Ioo (-1) 0 ∪ Ioo 0 1)
    (rise : ∀ i, LocalRise (height ∘ g i) (t i)) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ i j, x i < x j →
      ∀ a b c d, Piece (height ∘ g i) r (t i) a b → Piece (height ∘ g j) r (t j) c d →
      ∀ z ∈ Icc a b, height (g i z) = r →
      ∀ w ∈ Icc c d, height (g j w) = r →
      ∃ q₁ q₂, q₁ < q₂ ∧ BankPort (x i) r q₁ (g i z) ∧ BankPort (x j) r q₂ (g j w) := by
  refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
  apply eventually_imp_distrib_left.mpr
  intro hij
  have left := piece_port (hg i) (ht i) (hx i) (rise i)
    (Iio_mem_nhds (left_lt_add_div_two.mpr hij))
  have right := piece_port (hg j) (ht j) (hx j) (rise j)
    (Ioi_mem_nhds (add_div_two_lt_right.mpr hij))
  filter_upwards [left, right] with r hl hr a b c d pi pj z hz ez w hw ew
  obtain ⟨q₁, h₁, p₁⟩ := hl a b pi z hz ez
  obtain ⟨q₂, h₂, p₂⟩ := hr c d pj w hw ew
  exact ⟨q₁, q₂, lt_trans (mem_Iio.mp h₁) (mem_Ioi.mp h₂), p₁, p₂⟩

end Db666.D2Geometry

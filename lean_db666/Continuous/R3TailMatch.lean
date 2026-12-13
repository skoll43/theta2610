import R3SixEnds
import R3ArcMatch

/-!
# Matching the six tails to a central diagram

Each strand image specifies which pair of tails belongs to it. A
homeomorphism of the parameter interval determines which of those two
tails belongs at each port. After gluing, the full ranges agree and
the common clocks follow from the same parametrization theorem.
-/

open Set
open scoped unitInterval

namespace Db666.R3

open D2Geometry D2Plane SphereReduction Theta2610Encoder Template

variable {U : Drawing} {A : Chart U} {t : Triple} {ht : t.Valid}
variable {S : Square A ht} {r R : ℝ} {T : SixEnds S r}

structure Fit (T : SixEnds S r) (R : ℝ) where
  J : Plane ≃ₜ Plane
  b : Bool
  central : ∀ i, J '' range (strand b i) = A.path (label t i) '' Icc (T.lo i) (T.hi i)
  small : ∀ x ∈ Metric.ball (0 : Plane) 4, ‖S.F (J x)‖ < R
  away : ∀ i d u, u < 1 → T.arm i d u ∉ J '' Metric.closedBall 0 4

namespace Fit

variable (H : Fit T R)

private theorem clock_ends (w : I ≃ₜ I) (dir : StrictMono w ∨ StrictAnti w) :
    ∃ π : Bool ≃ Bool, ∀ d : Bool,
      w (if d then 1 else 0) = if π d then 1 else 0 := by
  obtain ⟨s,hs⟩ := w.surjective 0
  obtain ⟨u,hu⟩ := w.surjective 1
  rcases dir with inc | dec
  · refine ⟨Equiv.refl Bool, ?_⟩
    rintro (_ | _)
    · exact le_antisymm ((inc.monotone unitInterval.nonneg').trans_eq hs) unitInterval.nonneg'
    · exact le_antisymm unitInterval.le_one' (hu.symm.trans_le (inc.monotone unitInterval.le_one'))
  · refine ⟨Equiv.swap false true, ?_⟩
    rintro (_ | _)
    · change w 0 = 1
      exact le_antisymm unitInterval.le_one' (hu.symm.trans_le (dec.antitone unitInterval.nonneg'))
    · change w 1 = 0
      exact le_antisymm ((dec.antitone unitInterval.le_one').trans_eq hs) unitInterval.nonneg'

theorem match_ports (i : Strand) :
    ∃ π : Bool ≃ Bool, ∀ d, T.arm i (π d) 1 = H.J (Template.port (i,d)) := by
  let f := A.path (label t i) ∘ chordTime (T.lo i) (T.hi i)
  let g := H.J ∘ strand H.b i
  have eq : range f = range g := by
    unfold f g
    rw [range_comp, range_comp, chordTime_range, uIcc_of_le (T.ordered i).le, H.central]
  obtain ⟨w,dir,agree⟩ := path_clock (f := f) (g := g)
    ((A.continuous _).comp (chordTime_continuous ..))
    ((A.injective _).comp (chordTime_injective (T.ordered i).ne))
    (H.J.continuous.comp (strand_continuous ..))
    (H.J.injective.comp (strand_injective ..)) eq
  obtain ⟨π,ends⟩ := clock_ends w dir
  refine ⟨π, fun d => ?_⟩
  have a := agree (if d then 1 else 0)
  unfold f g at a
  rw [ends d, Function.comp_apply, Function.comp_apply, Template.endpoints] at a
  rw [T.arm_one, ← a, SixEnds.cut]
  cases π d <;> simp

private noncomputable def exterior (π : Strand → Bool ≃ Bool)
    (ends : ∀ i d, T.arm i (π i d) 1 = H.J (Template.port (i,d))) : Exterior H.J where
  chart := H.J.continuous.continuousOn
  embedding := H.J.injective.injOn
  arm i d := T.arm i (π i d)
  continuous i d := T.continuous i (π i d)
  ends := ends
  outside i d := H.away i (π i d)
  separate i d s j q u _ _ eq := by
    obtain ⟨rfl, same, rfl⟩ := T.separate i _ s j _ u eq
    exact ⟨rfl, (π i).injective same, rfl⟩

private theorem range_eq (π : Strand → Bool ≃ Bool)
    (ends : ∀ i d, T.arm i (π i d) 1 = H.J (Template.port (i,d))) (i : Strand) :
    range (A.path (label t i)) = range ((H.exterior π ends).path H.b i) := by
  let E := H.exterior π ends
  have tail (d : Bool) : range (T.arm i d) ⊆ range (E.path H.b i) := by
    rintro _ ⟨s,rfl⟩
    obtain ⟨q,rfl⟩ := (π i).surjective d
    exact ⟨_, E.path_side H.b i q s⟩
  apply Subset.antisymm
  · rintro _ ⟨s,rfl⟩
    rcases le_or_gt s (T.lo i) with left | left
    · apply tail false
      change A.path _ s ∈ range (A.path _ ∘ chordTime 0 (T.lo i))
      rw [range_comp, chordTime_range, uIcc_of_le unitInterval.nonneg']
      exact ⟨s,⟨unitInterval.nonneg', left⟩,rfl⟩
    rcases le_or_gt (T.hi i) s with right | right
    · apply tail true
      change A.path _ s ∈ range (A.path _ ∘ chordTime 1 (T.hi i))
      rw [range_comp, chordTime_range, uIcc_of_ge unitInterval.le_one']
      exact ⟨s,⟨right,unitInterval.le_one'⟩,rfl⟩
    have mem : A.path (label t i) s ∈ H.J '' range (strand H.b i) := by
      rw [H.central]
      exact ⟨s,⟨left.le,right.le⟩,rfl⟩
    obtain ⟨_,⟨u,rfl⟩,hit⟩ := mem
    exact ⟨_, (E.path_slot H.b i u).trans hit⟩
  · rintro _ ⟨s,rfl⟩
    rcases Exterior.slot_cases s with ⟨d,u,_,rfl⟩ | ⟨u,rfl⟩
    · rw [Exterior.path_side]
      exact ⟨T.armTime i (π i d) u,rfl⟩
    rw [Exterior.path_slot]
    apply image_subset_range (A.path (label t i)) (Icc (T.lo i) (T.hi i))
    rw [← H.central]
    exact ⟨_,mem_range_self u,rfl⟩

include H in
theorem site (out : ∀ e : Edge, t.Outside e → ∀ s : I, R < ‖S.F (A.path e s)‖) :
    Nonempty (Site t A) := by
  choose π ends using H.match_ports
  apply site_of_ranges H.J (H.exterior π ends) H.b (H.range_eq π ends)
  intro e he
  rw [disjoint_left]
  rintro _ ⟨s,rfl⟩ ⟨x,hx,hit⟩
  exact (out e he s).not_ge ((congrArg (fun z => ‖S.F z‖) hit.symm).trans_le (H.small x hx).le)

end Fit
end Db666.R3

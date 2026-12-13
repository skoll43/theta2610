import R3Site

/-!
# Matching the clocks of two simple parametrizations

Both parametrizations identify the unit interval with the same compact
arc. Composing one identification with the inverse of the other gives
the required clock. Its endpoints determine its direction.
-/

open Set
open scoped unitInterval

namespace Db666.R3

open D2Geometry D2Plane SphereReduction

theorem path_clock {f g : I → Plane} (cf : Continuous f) (fi : Function.Injective f)
    (cg : Continuous g) (gi : Function.Injective g) (eq : range f = range g) :
    ∃ w : I ≃ₜ I, (StrictMono w ∨ StrictAnti w) ∧ ∀ t, f (w t) = g t := by
  let F := (cf.isClosedEmbedding fi).isEmbedding.toHomeomorph
  let G := (cg.isClosedEmbedding gi).isEmbedding.toHomeomorph
  let H := G.trans (Homeomorph.setCongr eq.symm)
  let w := H.trans F.symm
  refine ⟨w, ?_, fun t => congrArg Subtype.val (F.apply_symm_apply (H t))⟩
  have mem (t : I) : t ∈ Icc (0 : I) 1 := ⟨unitInterval.nonneg', unitInterval.le_one'⟩
  rcases le_total (w 0) (w 1) with h | h
  · have mono := ContinuousOn.strictMonoOn_of_injOn_Icc zero_le_one h
      w.continuous.continuousOn w.injective.injOn
    exact .inl fun _ _ lt => mono (mem _) (mem _) lt
  · have anti := ContinuousOn.strictAntiOn_of_injOn_Icc zero_le_one h
      w.continuous.continuousOn w.injective.injOn
    exact .inr fun _ _ lt => anti (mem _) (mem _) lt

/-- Matching the three arc images allows independent reversal of their
parameter intervals. No clock data are needed in the geometric input. -/
theorem site_of_ranges {U : Drawing} {A : Chart U} {t : Triple}
    (J : Plane ≃ₜ Plane) (E : Template.Exterior J) (b : Bool)
    (same : ∀ i, range (A.path (label t i)) = range (E.path b i))
    (avoids : ∀ e, t.Outside e → Disjoint (range (A.path e)) (J '' Metric.ball 0 4)) :
    Nonempty (Site t A) := by
  choose tick direction before using fun i =>
    path_clock (A.continuous _) (A.injective _) (E.path b i).continuous
      (E.path_injective b i) (same i)
  exact ⟨⟨J, E, b, tick, direction, before, avoids⟩⟩

end Db666.R3

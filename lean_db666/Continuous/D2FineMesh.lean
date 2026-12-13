import D2ArcSystem

/-!
# Subdivision into small subarcs

For each arc choose a finite net of the parameter interval at half
its uniform continuity scale. A longer gap would contain a net point
near its midpoint. Adding these points preserves every existing mark.
-/

open Set
open scoped unitInterval

namespace Db666.D2Geometry.ArcSystem

open D2Plane

private theorem fine_nodes {f : I → Plane} (hf : Continuous f) (old : Finset I)
    {ε : ℝ} (pos : 0 < ε) :
    ∃ s : Finset I, old ⊆ s ∧ ∀ a b, Consecutive s a b →
      ∀ t ∈ Icc a b, dist (f t) (f a) < ε := by
  obtain ⟨δ, hd, small⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous hf) ε pos
  obtain ⟨net, _, fin, cover⟩ := (isCompact_univ (X := I)).finite_cover_balls (half_pos hd)
  refine ⟨old ∪ fin.toFinset, Finset.subset_union_left, ?_⟩
  intro a b gap t ht
  apply small
  have at' : (a : ℝ) ≤ t := ht.1
  have tb : (t : ℝ) ≤ b := ht.2
  rw [Subtype.dist_eq, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr at')]
  by_contra! far
  let m : I := ⟨((a : ℝ) + b) / 2, by
    constructor <;> linarith [a.2.1, b.2.2]⟩
  obtain ⟨z, hz, near⟩ := mem_iUnion₂.mp (cover (mem_univ m))
  rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq, abs_lt] at near
  change -(δ / 2) < ((a : ℝ) + b) / 2 - z ∧ ((a : ℝ) + b) / 2 - z < δ / 2 at near
  apply gap.2.2.2 z (Finset.mem_union_right _ (fin.mem_toFinset.mpr hz))
  change (a : ℝ) < z ∧ (z : ℝ) < b
  constructor <;> linarith [near.1, near.2]

theorem fine_mesh {E : Type} (A : ArcSystem E) {ε : ℝ} (pos : 0 < ε) :
    ∃ B : ArcSystem E, B.f = A.f ∧ (∀ e, A.mesh e ⊆ B.mesh e) ∧
      ∀ i : B.Gap, ∀ t ∈ Icc i.a i.b, dist (B.f i.e t) (B.f i.e i.a) < ε := by
  choose nodes sub fine using fun e => fine_nodes (A.cont e) (A.mesh e) pos
  let B : ArcSystem E :=
    { A with
      mesh := nodes
      zero := fun e => sub e (A.zero e)
      one := fun e => sub e (A.one e)
      hit := fun {e _ _ _} ne eq => sub e (A.hit ne eq) }
  exact ⟨B, rfl, sub, fun i => fine i.e i.a i.b i.seq⟩

end Db666.D2Geometry.ArcSystem

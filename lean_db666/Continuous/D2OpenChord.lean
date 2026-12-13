import D2ChordTables

/-!
# D2-03. The open middle chord

An edge parameter strictly outside the closed band is between the two
contacts exactly when it is on the middle chord. The strict inequality
rules out the two endpoints even for queries that use the closed range.
-/

open Set
open scoped unitInterval

namespace Db666.D2Geometry

open ContinuousCrossingOrder

/-- Both orders of the encounter intervals are allowed. -/
theorem Two.between_iff_gap {f : I → ℝ} {r : ℝ} {x y a b l d t : I}
    (p : Two f r x y a b l d) (ho : r < f t) :
    BetweenContacts x t y ↔ t ∈ Icc b l ∪ Icc d a := by
  have out : t ∉ Icc a b ∪ Icc l d := fun h => ho.not_ge ((p.sublevel t).mpr h)
  have ax := p.first.before
  have xb := p.first.after
  have ly := p.second.before
  have yd := p.second.after
  simp only [BetweenContacts, mem_union, mem_Icc] at out ⊢
  grind

namespace MiddleChord

variable {S : S2JordanSchoenfliesModel} [TopologicalSpace S.Point]
variable {T : TopologicalS2Thrackle S theta2610SimpleGraph} {P : ParameterizedEdges T}
variable {D : PlanarDrawing P} {r : ℝ} {q : ChordInput} (M : MiddleChord D r q)

noncomputable def openArc : Set S.Point := range M.run \ {M.run 0, M.run 1}

theorem not_endpoints {p : S.Point} (ho : r < D.band q.c p) :
    p ≠ M.run 0 ∧ p ≠ M.run 1 := by
  rw [M.starts, M.ends]
  exact ⟨fun eq => ho.ne' ((congrArg (D.band q.c) eq).trans M.left.fiber.level),
    fun eq => ho.ne' ((congrArg (D.band q.c) eq).trans M.right.fiber.level)⟩

theorem mem_openArc_iff {p : S.Point} (ho : r < D.band q.c p) :
    p ∈ M.openArc ↔ p ∈ range M.run := by
  obtain ⟨h₀, h₁⟩ := M.not_endpoints ho
  simp [openArc, h₀, h₁]

theorem openArc_eq_image (B : D.DirectBand q.c r) :
    M.openArc = M.run '' Ioo 0 1 := by
  have inj : Function.Injective M.run :=
    (P.injective _).comp (chordTime_injective (M.faces.order B q.off).2)
  ext p
  simp only [openArc, mem_sdiff, mem_insert_iff, mem_singleton_iff, not_or]
  constructor
  · rintro ⟨⟨s, rfl⟩, h₀, h₁⟩
    exact ⟨s, ⟨unitInterval.nonneg'.lt_of_ne (fun h => h₀ (congrArg M.run h.symm)),
      unitInterval.le_one'.lt_of_ne (fun h => h₁ (congrArg M.run h))⟩, rfl⟩
  · rintro ⟨s, ⟨hs, ht⟩, rfl⟩
    exact ⟨⟨s, rfl⟩, inj.ne hs.ne', inj.ne ht.ne⟩

theorem outside (B : D.DirectBand q.c r) {p : S.Point} (hp : p ∈ M.openArc) :
    r < D.band q.c p := by
  rw [M.openArc_eq_image B] at hp
  have h := (M.proper B).open_subset hp
  rw [B.adapted.disks.interior_out] at h
  exact h

theorem between_iff_range (B : D.DirectBand q.c r) {t : I}
    (ho : r < D.band q.c (P.edgePath q.f t)) :
    BetweenContacts M.left.t t M.right.t ↔ P.edgePath q.f t ∈ range M.run := by
  obtain ⟨a, b, l, d, two, _, hz, hw, _⟩ := M.faces.intervals B q.off
  rw [M.image, (P.injective q.f).mem_set_image, hz, hw, two.facing_gap]
  exact two.between_iff_gap ho

theorem between_iff (B : D.DirectBand q.c r) {t : I}
    (ho : r < D.band q.c (P.edgePath q.f t)) :
    BetweenContacts M.left.t t M.right.t ↔ P.edgePath q.f t ∈ M.openArc :=
  (M.between_iff_range B ho).trans (M.mem_openArc_iff ho).symm

/-- The corresponding test for an arbitrary point on the original edge. -/
theorem between_and_outside_iff (B : D.DirectBand q.c r) (t : I) :
    BetweenContacts M.left.t t M.right.t ∧ r < D.band q.c (P.edgePath q.f t) ↔
      P.edgePath q.f t ∈ M.openArc := by
  refine ⟨fun h => (M.between_iff B h.2).mp h.1, fun h => ?_⟩
  have ho := M.outside B h
  exact ⟨(M.between_iff B ho).mpr h, ho⟩

end MiddleChord
end Db666.D2Geometry

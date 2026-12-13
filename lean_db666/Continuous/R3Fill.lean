import R3Extensions

/-!
# Extending a boundary identification over the bounded region

A continuous bijection on the boundary is a homeomorphism by compactness.
After normalization by the unit rim, the two defining functions detect the
same bounded side. The extension therefore matches the closed sublevels too.
-/

open Set Real

namespace Db666.R3

open D2Plane

private theorem boundary_membership {s t : Set Plane} (e : ↥s ≃ₜ ↥t) (F : Plane ≃ₜ Plane)
    (agrees : ∀ x : ↥s, F x = e x) (z : Plane) : F z ∈ t ↔ z ∈ s := by
  constructor
  · intro hz
    obtain ⟨x, hx⟩ := e.surjective ⟨F z, hz⟩
    have same : (x : Plane) = z :=
      F.injective ((agrees x).trans (congrArg Subtype.val hx))
    exact same ▸ x.property
  · intro hz
    exact (agrees ⟨z, hz⟩).symm ▸ (e ⟨z, hz⟩).property

private theorem normalized_fill {g : Plane → ℝ} (cg : Continuous g)
    (kg : IsCompact {z | g z ≤ 0}) (ng : ∃ z, g z < 0) (F : Plane ≃ₜ Plane)
    (boundary : ∀ z, g (F z) = 0 ↔ ‖z‖ = 1) (z : Plane) :
    g (F z) ≤ 0 ↔ ‖z‖ ≤ 1 := by
  obtain ⟨y, hy⟩ := ng
  have inside : g (F z) < 0 ↔ ‖z‖ < 1 :=
    bounded_side (cg.comp F.continuous) boundary (F.isCompact_preimage.mpr kg)
      ⟨F.symm y, by simpa using hy⟩ z
  exact le_iff_lt_or_eq.trans ((or_congr inside (boundary z)).trans le_iff_lt_or_eq.symm)

theorem extend_fill (sf : RelativeSchoenflies) {g h : Plane → ℝ}
    (cg : Continuous g) (ch : Continuous h)
    (kg : IsCompact {z | g z ≤ 0}) (kh : IsCompact {z | h z ≤ 0})
    (ng : ∃ z, g z < 0) (nh : ∃ z, h z < 0)
    (circ : Nonempty (UnitAddCircle ≃ₜ ↥{z | g z = 0}))
    (f : Plane → Plane) (cf : ContinuousOn f {z | g z = 0})
    (bf : BijOn f {z | g z = 0} {z | h z = 0}) :
    ∃ J : Plane ≃ₜ Plane, EqOn J f {z | g z = 0} ∧ ∀ z, (h (J z) ≤ 0 ↔ g z ≤ 0) := by
  have compact : IsCompact {z | g z = 0} :=
    kg.of_isClosed_subset (isClosed_eq cg continuous_const) (fun _ hz => le_of_eq hz)
  let : CompactSpace ↥{z | g z = 0} := isCompact_iff_compactSpace.mp compact
  have ct : Continuous (bf.equiv f) :=
    cf.domRestrict.subtype_mk (fun z => bf.mapsTo z.property)
  let e := ct.homeoOfEquivCompactToT2
  obtain ⟨G⟩ := circ
  obtain ⟨J, j⟩ := sf ⟨G⟩ ⟨G.trans e⟩ e
  have boundary : ∀ z, h (J z) = 0 ↔ g z = 0 := boundary_membership e J j
  refine ⟨J, fun z hz => j ⟨z, hz⟩, ?_⟩
  obtain ⟨S⟩ := rim_circle
  obtain ⟨F, a⟩ := sf ⟨S⟩ ⟨G⟩ (S.symm.trans G)
  have first (x : Plane) : g (F x) = 0 ↔ ‖x‖ = 1 := by
    have b : g (F x) = 0 ↔ x ∈ rim := boundary_membership _ F a x
    rwa [rim, Metric.mem_sphere, dist_zero_right] at b
  have second (x : Plane) : h (F.trans J x) = 0 ↔ ‖x‖ = 1 :=
    (boundary (F x)).trans (first x)
  intro z
  obtain ⟨x, rfl⟩ := F.surjective z
  exact (normalized_fill ch kh nh (F.trans J) second x).trans
    (normalized_fill cg kg ng F first x).symm

end Db666.R3

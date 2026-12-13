import D2RayRotation
import D2VertexRay

/-!
# Outer vertex ports in the prescribed rotation

Turn the right cap by half a turn so that both reference rays point right.
Choose a common range of widths for all incidences before selecting the
pieces or their ports. No data on the reference edge itself are required.
-/

open Set Filter Topology
open scoped unitInterval

namespace Db666.D2Geometry

open D2Plane D2Corners

noncomputable def capFrame (x : ℝ) (u : Plane) : Plane :=
  if x = -1 then u else -u

variable {α : Type} [DecidableEq α]

structure CapStar (rot : List α) (ref : α) (x : ℝ) (g : α → I → Sphere)
    (t : α → I) (p : α → Plane) : Prop where
  nd : rot.Nodup
  href : ref ∈ rot
  vertex : x = -1 ∨ x = 1
  atx : ∀ i ∈ cornerListCW rot ref, g i (t i) = ((x, 0) : Plane)
  radial : ∀ i ∈ cornerListCW rot ref, Radial (g i) (t i)
  cones : ∀ i ∈ cornerListCW rot ref, StrictCones (g i) (t i)
  ray : ∀ i ∈ cornerListCW rot ref, LocalRay (g i) (t i) x (p i)
  ccw : (afterRefCCW rot ref).Pairwise
    (fun i j => RayCW (capFrame x (p j)) (capFrame x (p i)))

namespace CapStar

/-- Coordinates are in the original chart. Only angular comparisons and
cap membership use the frame with a rightward reference ray. -/
structure Ports (rot : List α) (ref : α) (x : ℝ) (g : α → I → Sphere)
    (p : α → Plane) (r : ℝ) (z : α → I) (q : α → Plane) : Prop where
  coords : ∀ i ∈ cornerListCW rot ref, g i (z i) = ((x + r * (q i).1, r * (q i).2) : Plane)
  cap : ∀ i ∈ cornerListCW rot ref, Cap (capFrame x (q i))
  ray : ∀ i ∈ cornerListCW rot ref, ∃ s : ℝ, 0 < s ∧ q i = s • p i
  pairwise : (cornerListCW rot ref).Pairwise
    (fun i j => capKey (capFrame x (q i)) < capKey (capFrame x (q j)))
  lt_iff : ∀ {i j : α}, i ∈ cornerListCW rot ref → j ∈ cornerListCW rot ref →
    (capKey (capFrame x (q i)) < capKey (capFrame x (q j)) ↔
      (cornerListCW rot ref).idxOf i < (cornerListCW rot ref).idxOf j)

variable {rot : List α} {ref : α} {x : ℝ} {g : α → I → Sphere} {t : α → I} {p : α → Plane}

theorem ports [Finite α] (star : CapStar rot ref x g t p) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ z : α → I,
      (∀ i ∈ cornerListCW rot ref, ∃ a b, Piece (height ∘ g i) r (t i) a b ∧
        z i ∈ Icc a b ∧ height (g i (z i)) = r) →
      ∃ q : α → Plane, Ports rot ref x g p r z q := by
  have all : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ i ∈ cornerListCW rot ref, ∀ a b,
      Piece (height ∘ g i) r (t i) a b → ∀ w ∈ Icc a b, height (g i w) = r →
      ∃ u : Plane, g i w = ((x + r * u.1, r * u.2) : Plane) ∧
        Cap (capFrame x u) ∧ ∃ s : ℝ, 0 < s ∧ u = s • p i := by
    refine eventually_all.mpr fun i => eventually_imp_distrib_left.mpr fun hi => ?_
    have vertex : x = -1 ∨ x = 0 ∨ x = 1 := star.vertex.imp_right Or.inr
    filter_upwards [(star.ray i hi).vertex_ports (star.radial i hi) (star.cones i hi)
      (star.atx i hi) vertex] with r usePort a b piece w hw level
    obtain ⟨u, pos, ray, left, right, _⟩ := usePort a b piece w hw level
    refine ⟨u, pos, ?_, ray⟩
    unfold capFrame
    split
    · exact left ‹x = -1›
    · exact right (star.vertex.resolve_left ‹x ≠ -1›)
  filter_upwards [all] with r port z hz
  have selected : ∀ i, ∃ u : Plane, i ∈ cornerListCW rot ref →
      g i (z i) = ((x + r * u.1, r * u.2) : Plane) ∧
        Cap (capFrame x u) ∧ ∃ s : ℝ, 0 < s ∧ u = s • p i := by
    intro i
    by_cases hi : i ∈ cornerListCW rot ref
    · obtain ⟨a, b, piece, mem, level⟩ := hz i hi
      obtain ⟨u, hu⟩ := port i hi a b piece (z i) mem level
      exact ⟨u, fun _ => hu⟩
    · exact ⟨0, fun h => (hi h).elim⟩
  choose q hq using selected
  have framed : ∀ i ∈ rot, i ≠ ref → Cap (capFrame x (q i)) ∧
      ∃ s : ℝ, 0 < s ∧ capFrame x (q i) = s •
        ((capFrame x (p i)).1, 1 * (capFrame x (p i)).2) := by
    intro i hi ne
    obtain ⟨_, cap, s, hs, eq⟩ := hq i ((mem_corner_iff star.nd star.href).mpr ⟨hi, ne⟩)
    refine ⟨cap, s, hs, ?_⟩
    rw [one_mul, Prod.mk.eta, eq]
    unfold capFrame
    split <;> simp
  exact ⟨q, fun i hi => (hq i hi).1, fun i hi => (hq i hi).2.1,
    fun i hi => (hq i hi).2.2, corner_capKey_pairwise star.nd star.href star.ccw
      zero_lt_one framed, corner_capKey_lt_iff star.nd star.href star.ccw zero_lt_one framed⟩

end CapStar
end Db666.D2Geometry

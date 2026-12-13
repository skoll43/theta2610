import D2TubeDisk

/-!
# Ambient deformation of a ball into a thin polygonal tube

Translate the ball to the initial vertex and deform it by the radial
attachments of the consecutive capsules. All intermediate maps are
homeomorphisms of the entire plane. The construction is for each fixed
sufficiently small positive radius.
-/

open Set Filter Topology Metric
open scoped unitInterval

namespace Db666.D2Geometry

open D2Plane

theorem IsotopicToId.translate (p : Plane) : IsotopicToId (Homeomorph.addRight p) := by
  refine ⟨fun t => Homeomorph.addRight ((t : ℝ) • p), ?_, ?_, ?_⟩
  · change Continuous (fun z : I × Plane => z.2 + (z.1 : ℝ) • p)
    fun_prop
  · intro x
    change x + ((0 : I) : ℝ) • p = x
    simp
  · intro x
    change x + ((1 : I) : ℝ) • p = x + p
    simp

variable {f : I → Plane}

theorem Polyline.tube_homeomorph_isotopy (D : Polyline f)
    (hf : Continuous f) (inj : Function.Injective f) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∃ H : Plane ≃ₜ Plane,
      H '' closedBall (0 : Plane) r = thick (range f) r ∧ IsotopicToId H := by
  obtain ⟨n, v, _, _, _, cover, small⟩ := D.chain hf inj
  filter_upwards [self_mem_nhdsWithin, small] with r hr sep
  obtain ⟨H, img, iso⟩ := chain_disk_isotopy v (show 0 < r from hr) sep
  refine ⟨(Homeomorph.addRight (v 0)).trans H, ?_, (IsotopicToId.translate _).trans iso⟩
  change (fun x => H (IsometryEquiv.addRight (v 0) x)) '' closedBall (0 : Plane) r = _
  rw [← image_image, IsometryEquiv.image_closedBall, IsometryEquiv.addRight_apply,
    zero_add, img, cover r]

theorem Polyline.tube_isotopy (D : Polyline f) (hf : Continuous f)
    (inj : Function.Injective f) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∃ H : Plane ≃ₜ Plane,
      H '' closedBall (0 : Plane) r = thick (range f) r ∧
      ∃ F : I → Plane → Plane, Continuous (Function.uncurry F) ∧
        (∀ s, Function.Injective (F s)) ∧ (∀ x, F 0 x = x) ∧ ∀ x, F 1 x = H x := by
  filter_upwards [D.tube_homeomorph_isotopy hf inj] with r h
  obtain ⟨H, img, F, cont, start, finish⟩ := h
  exact ⟨H, img, fun s => F s, cont, fun s => (F s).injective, start, finish⟩

end Db666.D2Geometry

import D2ChainDisk
import D2ChainNodes
import D2CapsuleInside
import D2BandBoundary

/-!
# A sufficiently thin metric tube of a simple polyline is a closed disk

Use a chain of convex bands glued along full neighbourhoods of the
vertices. Nonconsecutive bands are disjoint at every sufficiently small
width. The ambient homeomorphism transports the open and closed disks
together. This also gives the complementary disk in the sphere.
-/

open Set Filter Topology Metric
open scoped unitInterval

namespace Db666.D2Geometry

open D2Plane

theorem thick_zero (K : Set Plane) : thick K 0 = K := by
  ext z
  simp [thick,closedBall_zero]

/-- Relate the strict sublevel to the interior. The outer inclusion uses
the chain condition, since interiors do not distribute over general unions. -/
private theorem inside_chain {K : Set Plane} {n : ℕ} (v : ℕ → Plane)
    (init : v 0 ∈ K)
    (cover : ∀ r : ℝ, thick K r = closedBall (v 0) r ∪
      ⋃ i, ⋃ (_ : i < n), capsule (v i) (v (i+1)) r)
    {r : ℝ} (hr : 0 < r)
    (sep : ∀ i j : ℕ, i+1 < j → j < n →
      Disjoint (capsule (v i) (v (i+1)) r) (capsule (v j) (v (j+1)) r)) (z : Plane) :
    z ∈ interior (thick K r) ↔ ∃ a ∈ K, z ∈ ball a r := by
  constructor
  · rw [cover r, chain_interior v hr sep]
    rintro (h|h)
    · exact ⟨_,init,h⟩
    obtain ⟨i,hi,mem⟩ := mem_iUnion₂.mp h
    obtain ⟨a,ha,hz⟩ := (capsule_interior hr _ _ _).mp mem
    refine ⟨a,?_,hz⟩
    rw [← thick_zero K,cover 0]
    apply Or.inr
    refine mem_iUnion₂.mpr ⟨i,hi,?_⟩
    rw [← thick_segment,thick_zero]
    exact ha
  · rintro ⟨a,ha,hz⟩
    exact mem_interior_iff_mem_nhds.mpr (mem_of_superset (isOpen_ball.mem_nhds hz)
      (fun _ h => ⟨a,ha,ball_subset_closedBall h⟩))

theorem Polyline.tube_disk {f : I → Plane} (D : Polyline f)
    (hf : Continuous f) (inj : Function.Injective f) :
    ∀ᶠ r in 𝓝[>] (0:ℝ), ∃ H : Plane ≃ₜ Plane,
      H '' closedBall (f 0) r = thick (range f) r ∧
      ∀ z, z ∈ H '' ball (f 0) r ↔ ∃ p ∈ range f, z ∈ ball p r := by
  obtain ⟨n,v,_,start,_,cover,small⟩ := D.chain hf inj
  filter_upwards [self_mem_nhdsWithin,small] with r hr sep
  change 0 < r at hr
  obtain ⟨H,closed⟩ := chain_disk v hr sep
  have whole := closed.trans (cover r).symm
  rw [← start]
  refine ⟨H,whole,fun z => ?_⟩
  rw [← interior_closedBall _ hr.ne', H.image_interior,whole]
  exact inside_chain v (start.symm ▸ mem_range_self (f := f) 0) cover hr sep z

/-- An unmarked decomposition of the common frontier. The homeomorphism
here is allowed to depend on the radius. It need not send the centreline
to the horizontal axis or locate any particular port. -/
theorem Polyline.tube_pair {f : I → Plane} (D : Polyline f)
    (hf : Continuous f) (inj : Function.Injective f)
    {X : Type} [TopologicalSpace X] (ψ : X ≃ₜ Sphere) :
    ∀ᶠ r in 𝓝[>] (0:ℝ),
      let h := tubeHeight (range f) ∘ ψ
      DiskPair h r ∧ ∃ φ : X ≃ₜ Sphere,
        Eight {x | h x ≤ r} {x | r ≤ h x}
          (fun i => φ ⁻¹' stretch r i) (fun i => φ.symm (breakPoint r i)) := by
  have compact := isCompact_range hf
  filter_upwards [D.tube_disk hf inj, Ioo_mem_nhdsGT (show (0:ℝ) < 1/2 by norm_num)]
    with r disk hr
  obtain ⟨H,closed,opened⟩ := disk
  have lt : r < 1 := by linarith [hr.2]
  apply band_boundary (p := f 0) ψ H hr.1 hr.2
  · intro x
    rw [Function.comp_apply,tubeHeight_le compact (range_nonempty _) lt]
    constructor
    · rintro ⟨p,hp,q,hq,eq⟩
      have mem : q ∈ thick (range f) r := ⟨p,hp,hq⟩
      rw [← closed] at mem
      obtain ⟨z,hz,rfl⟩ := mem
      exact ⟨z,hz,eq⟩
    · rintro ⟨q,hq,eq⟩
      have mem := mem_image_of_mem H hq
      rw [closed] at mem
      obtain ⟨p,hp,h⟩ := mem
      exact ⟨p,hp,H q,h,eq⟩
  · intro x
    rw [Function.comp_apply,tubeHeight_lt compact (range_nonempty _) lt.le]
    constructor
    · rintro ⟨p,hp,q,hq,eq⟩
      obtain ⟨z,hz,rfl⟩ := (opened q).mpr ⟨p,hp,hq⟩
      exact ⟨z,hz,eq⟩
    · rintro ⟨q,hq,eq⟩
      obtain ⟨p,hp,h⟩ := (opened _).mp (mem_image_of_mem H hq)
      exact ⟨p,hp,H q,h,eq⟩

end Db666.D2Geometry

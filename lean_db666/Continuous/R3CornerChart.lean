import R3PlaneAxes
import R3AxisClock
import R3Corners
import R3SideTest

/-!
# Matching the two crossing germs at an aligned corner

The closed quadrant already has the correct trace. Normalize the two
axis coordinates of the original crossing and invert this chart. The
result preserves both positive rays pointwise near the corner, and the
opposite horizontal ray cannot re-enter the closed quadrant.
-/

open Set Filter Topology

namespace Db666.R3

open D2Geometry D2Plane SphereReduction Theta2610Encoder Template

private theorem normalize_corner (j G : Plane ≃ₜ Plane) (X Y : Set Plane)
    (zero : G (j 0) = 0)
    (axes : ∀ᶠ p in 𝓝 (j 0), (p ∈ X ↔ (G p).2 = 0) ∧ (p ∈ Y ↔ (G p).1 = 0))
    (face : ∀ᶠ z in 𝓝 (0 : Plane), 0 ≤ z.1 → 0 ≤ z.2 →
      (j z ∈ X ↔ z.2 = 0) ∧ (j z ∈ Y ↔ z.1 = 0)) :
    ∃ H : Plane ≃ₜ Plane, H 0 = 0 ∧
      (∀ᶠ s : ℝ in 𝓝[≥] 0, H (s,0) = (s,0)) ∧
      (∀ᶠ s : ℝ in 𝓝[≥] 0, H (0,s) = (0,s)) ∧
      (∀ᶠ s : ℝ in 𝓝[<] 0, (H (s,0)).1 < 0 ∨ (H (s,0)).2 < 0) ∧
      ∀ᶠ z in 𝓝 (0 : Plane), (j (H z) ∈ X ↔ z.2 = 0) ∧ (j (H z) ∈ Y ↔ z.1 = 0) := by
  have on := (j.continuous.tendsto 0).eventually axes
  let F := j.trans G
  have h : ∀ᶠ s : ℝ in 𝓝[≥] 0, (F (s,0)).2 = 0 := by
    have line : Tendsto (fun s : ℝ => ((s,0) : Plane)) (𝓝[≥] 0) (𝓝 0) :=
      ((continuous_id.prodMk continuous_const).tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
    filter_upwards [line.eventually on, line.eventually face, self_mem_nhdsWithin] with s hc hf hs
    exact hc.1.mp ((hf hs le_rfl).1.mpr rfl)
  have v : ∀ᶠ s : ℝ in 𝓝[≥] 0, (F (0,s)).1 = 0 := by
    have line : Tendsto (fun s : ℝ => ((0,s) : Plane)) (𝓝[≥] 0) (𝓝 0) :=
      ((continuous_const.prodMk continuous_id).tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
    filter_upwards [line.eventually on, line.eventually face, self_mem_nhdsWithin] with s hc hf hs
    exact hc.2.mp ((hf le_rfl hs).2.mpr rfl)
  obtain ⟨K,kz,hx,hy,co⟩ := fix_positive_axes F zero h v
  have z0 : K.symm 0 = 0 := K.symm_apply_eq.mpr kz.symm
  have back : Tendsto K.symm (𝓝 0) (𝓝 0) := by simpa only [z0] using K.symm.continuous.tendsto 0
  have near : ∀ᶠ z in 𝓝 (0 : Plane),
      (j (K.symm z) ∈ X ↔ z.2 = 0) ∧ (j (K.symm z) ∈ Y ↔ z.1 = 0) := by
    filter_upwards [back.eventually on] with z hz
    have ck := co (K.symm z)
    rw [K.apply_symm_apply] at ck
    exact ⟨hz.1.trans ck.2.symm, hz.2.trans ck.1.symm⟩
  refine ⟨K.symm, z0, hx.mono (fun _ eq => K.symm_apply_eq.mpr eq.symm),
    hy.mono (fun _ eq => K.symm_apply_eq.mpr eq.symm), ?_, near⟩
  have line : Tendsto (fun s : ℝ => ((s,0) : Plane)) (𝓝[<] 0) (𝓝 0) :=
    ((continuous_id.prodMk continuous_const).tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
  have first : Tendsto (fun s : ℝ => (K.symm (s,0)).1) (𝓝[<] 0) (𝓝 0) :=
    (continuous_fst.tendsto (0 : Plane)).comp (back.comp line)
  filter_upwards [line.eventually near, (back.comp line).eventually face,
    first.eventually (eventually_nhdsWithin_iff.mp hx), self_mem_nhdsWithin] with s axis inFace fix neg
  by_contra! quadrant
  have flat : (K.symm (s,0)).2 = 0 :=
    (inFace quadrant.1 quadrant.2).1.mp (axis.1.mpr rfl)
  have eq := fix quadrant.1
  change K ((K.symm (s,0)).1,0) = ((K.symm (s,0)).1,0) at eq
  have coord : ((K.symm (s,0)).1,0) = K.symm (s,0) := Prod.ext rfl flat.symm
  rw [coord, K.apply_symm_apply] at eq
  exact (show s < 0 from neg).not_ge (quadrant.1.trans_eq (congrArg Prod.fst eq.symm))

variable {U : Drawing} {A : Chart U} {t : Triple} {ht : t.Valid} {S : Square A ht}

theorem Alignment.corner_chart (L : Alignment S true) (k : Strand) :
    let C := cornerMap k
    ∃ H : Plane ≃ₜ Plane, H 0 = 0 ∧
      (∀ᶠ s : ℝ in 𝓝[≥] 0, H (s,0) = (s,0)) ∧
      (∀ᶠ s : ℝ in 𝓝[≥] 0, H (0,s) = (0,s)) ∧
      (∀ᶠ s : ℝ in 𝓝[<] 0, (H (s,0)).1 < 0 ∨ (H (s,0)).2 < 0) ∧
      ∀ᶠ z in 𝓝 (0 : Plane), ∀ i : Strand,
        L.J (C (H z)) ∈ range (A.path (label t i)) ↔ OnLine i (C z) := by
  let j := (cornerMap k).trans L.J
  let X := range (A.path (label t (cyc k)))
  let Y := range (A.path (label t (cyc (cyc k))))
  have face : ∀ᶠ z in 𝓝 (0 : Plane), 0 ≤ z.1 → 0 ≤ z.2 →
      (j z ∈ X ↔ z.2 = 0) ∧ (j z ∈ Y ↔ z.1 = 0) := by
    have small : ∀ᶠ z in 𝓝 (0 : Plane), z.1 + z.2 < 1 :=
      (continuous_fst.add continuous_snd).continuousAt.eventually
        (gt_mem_nhds (show (0 : Plane).1 + (0 : Plane).2 < 1 by simp))
    filter_upwards [small] with z hz x y
    have low := (corner_nonpos k z).mpr ⟨x,y,hz.le⟩
    exact ⟨(L.face_test (cyc k) low).trans (corner_hor k z),
      (L.face_test (cyc (cyc k)) low).trans (corner_vert k z)⟩
  have ne : cyc k ≠ cyc (cyc k) := by cases k <;> decide
  obtain ⟨x,y⟩ := face.self_of_nhds le_rfl le_rfl
  obtain ⟨u,hu⟩ := x.mpr rfl
  obtain ⟨v,hv⟩ := y.mpr rfl
  have eq := Patch.time_from_meet A (ht.cross ne) (hu.trans hv.symm)
  obtain ⟨G,zero,axes⟩ := plane_axes A (ht.cross ne)
  rw [eq,hu] at zero axes
  obtain ⟨H,h0,hor,vert,ext,near⟩ := normalize_corner j G X Y zero axes face
  refine ⟨H,h0,hor,vert,ext,?_⟩
  have off : j 0 ∉ range (A.path (label t k)) :=
    mt (L.face_test k ((corner_nonpos k 0).mpr (by simp))).mp (corner_miss k)
  have closed := (isCompact_range (A.continuous (label t k))).isClosed
  have tend : Tendsto (j ∘ H) (𝓝 0) (𝓝 (j 0)) := by
    simpa only [Function.comp_apply,h0] using (j.continuous.comp H.continuous).tendsto 0
  filter_upwards [near, corner_miss_near k, tend.eventually (closed.isOpen_compl.mem_nhds off)]
    with z hz miss avoid i
  have cases' : i = k ∨ i = cyc k ∨ i = cyc (cyc k) := by cases k <;> cases i <;> decide
  rcases cases' with rfl | rfl | rfl
  · exact iff_of_false avoid miss
  · exact hz.1.trans (corner_hor k z).symm
  · exact hz.2.trans (corner_vert k z).symm

end Db666.R3

import D2Gauge
import D2RadialFactor
import D2RayHomeo

/-!
# Attaching a solid by an ambient homeomorphism

Two compact convex bodies share an interior point. Extend the radial
boundary of the first to the farther boundary on each ray. A positive
margin in the gauge of the second body lets the extension fix any
prescribed compact set disjoint from that body. Linear interpolation
with the identity gives a continuous family of plane homeomorphisms.
-/

open Set
open scoped unitInterval

namespace Db666.D2Geometry

open D2Plane

/-- A jointly continuous deformation through homeomorphisms of the plane. -/
def IsotopicToId (H : Plane ≃ₜ Plane) : Prop :=
  ∃ F : I → Plane ≃ₜ Plane, Continuous (fun z : I × Plane => F z.1 z.2) ∧
    (∀ x, F 0 x = x) ∧ ∀ x, F 1 x = H x

theorem IsotopicToId.refl : IsotopicToId (Homeomorph.refl Plane) :=
  ⟨fun _ => Homeomorph.refl _, continuous_snd, fun _ => rfl, fun _ => rfl⟩

theorem IsotopicToId.trans {H L : Plane ≃ₜ Plane} (h : IsotopicToId H)
    (l : IsotopicToId L) : IsotopicToId (H.trans L) := by
  obtain ⟨F, hf, f₀, f₁⟩ := h
  obtain ⟨G, hg, g₀, g₁⟩ := l
  refine ⟨fun t => (F t).trans (G t), hg.comp (continuous_fst.prodMk hf), ?_, ?_⟩
  · intro x
    rw [Homeomorph.trans_apply, f₀, g₀]
  · intro x
    rw [Homeomorph.trans_apply, f₁, g₁, Homeomorph.trans_apply]

/-- Interpolate the radial multiplier with one. Although this multiplier
may be discontinuous at the centre, the displacement is continuous there. -/
theorem push_homeo_isotopy {p : Plane} {s : Plane → ℝ} (hs : ∀ x, 1 ≤ s x)
    (bound : ∃ M : ℝ, ∀ x, s x ≤ M) (cont : ∀ x, x ≠ p → ContinuousAt s x)
    (strict : ∀ x, x ≠ p → StrictMonoOn (fun a : ℝ => a * s (p + a • (x - p))) (Ioi 0)) :
    ∃ H : Plane ≃ₜ Plane, (∀ x, H x = push p s x) ∧ IsotopicToId H := by
  let w (t : I) (x : Plane) := 1 - (t : ℝ) + t * s x
  have family (t : I) : ∃ H : Plane ≃ₜ Plane, ∀ x, H x = push p (w t) x := by
    apply push_homeo
    · intro x
      dsimp only [w]
      linarith only [mul_le_mul_of_nonneg_left (hs x) t.2.1]
    · obtain ⟨M, hM⟩ := bound
      exact ⟨1 - (t : ℝ) + t * M, fun x =>
        add_le_add_right (mul_le_mul_of_nonneg_left (hM x) t.2.1) _⟩
    · exact fun x hx => continuousAt_const.add (continuousAt_const.mul (cont x hx))
    · intro x hx a ha b hb ab
      dsimp only [w]
      rcases t.2.1.eq_or_lt with ht | ht
      · simpa only [← ht, sub_zero, zero_mul, add_zero, mul_one] using ab
      have lt := strict x hx ha hb ab
      dsimp only at lt
      linarith only [mul_le_mul_of_nonneg_right ab.le (sub_nonneg.mpr t.2.2),
        mul_lt_mul_of_pos_left lt ht]
  choose F act using family
  have linear (t : I) (x : Plane) : F t x = x + (t : ℝ) • (push p s x - x) := by
    rw [act]
    simp only [push, w, add_smul, sub_smul, mul_smul, one_smul, smul_add, smul_sub]
    abel
  refine ⟨F 1, fun x => by simp [linear], F, ?_, fun x => by simp [linear], fun _ => rfl⟩
  simp_rw [linear]
  have hc := push_continuous hs bound cont
  exact continuous_snd.add ((continuous_subtype_val.comp continuous_fst).smul
    ((hc.comp continuous_snd).sub continuous_snd))

variable {A B K : Set Plane} {p : Plane}

private theorem solid_margin (k : Solid B p) (ck : IsCompact K) (sep : Disjoint K B) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ x ∈ K, 1 + ε ≤ depth B p x := by
  rcases K.eq_empty_or_nonempty with rfl | ne
  · exact ⟨1, zero_lt_one, by simp⟩
  obtain ⟨a, ha, low⟩ := ck.exists_isMinOn ne k.continuous.continuousOn
  have gt : 1 < depth B p a :=
    lt_of_not_ge fun le => disjoint_left.mp sep ha ((k.mem a).mp le)
  refine ⟨depth B p a - 1, sub_pos.mpr gt, fun x hx => ?_⟩
  rw [add_sub_cancel]
  exact low hx

theorem attach_solid_isotopy (h : Solid A p) (k : Solid B p) (ck : IsCompact K)
    (sep : Disjoint K B) :
    ∃ H : Plane ≃ₜ Plane, H '' A = A ∪ B ∧ (∀ x ∈ K, H x = x) ∧ IsotopicToId H := by
  obtain ⟨ε, he, margin⟩ := solid_margin k ck sep
  let s (x : Plane) := factor ε (depth A p x) (depth B p x)
  have hs (x : Plane) : 1 ≤ s x := factor_one_le _ _ _
  have bound : ∃ M : ℝ, ∀ x, s x ≤ M := by
    obtain ⟨M, hm, le⟩ := h.bound k
    refine ⟨M, fun x => ?_⟩
    by_cases hx : x = p
    · subst x
      simpa [s, depth_self, factor] using hm
    exact factor_bound (k.pos hx) hm (le x)
  have cont (x : Plane) (hx : x ≠ p) : ContinuousAt s x :=
    (factor_continuousAt he (h.pos hx) (k.pos hx)).comp
      (f := fun y => (depth A p y, depth B p y)) (h.continuous.prodMk k.continuous).continuousAt
  have strict (x : Plane) (hx : x ≠ p) :
      StrictMonoOn (fun t : ℝ => t * s (p + t • (x - p))) (Ioi 0) := by
    apply (factor_strict he (h.pos hx) (k.pos hx)).congr
    intro t ht
    simp only [s, depth_scale _ p x (le_of_lt ht)]
  obtain ⟨H, act, isotopy⟩ := push_homeo_isotopy (p := p) hs bound cont strict
  refine ⟨H, ?_, ?_, isotopy⟩
  · have pre : H ⁻¹' (A ∪ B) = A := by
      ext x
      rw [mem_preimage, act, push]
      by_cases hx : x = p
      · subst x
        simp [interior_subset h.center]
      have nn := zero_le_one.trans (hs x)
      rw [mem_union, ← h.mem, ← k.mem, ← h.mem, depth_scale A p x nn, depth_scale B p x nn]
      exact factor_mem he (h.pos hx) (k.pos hx)
    exact (congrArg (Set.image H) pre.symm).trans (H.surjective.image_preimage _)
  · intro x hx
    have ne : x ≠ p := fun e => disjoint_left.mp sep hx (e.symm ▸ interior_subset k.center)
    have fixed : s x = 1 := factor_fixed he (h.pos ne) (margin x hx)
    rw [act, push, fixed, one_smul, add_sub_cancel]

theorem attach_solid (h : Solid A p) (k : Solid B p) (ck : IsCompact K)
    (sep : Disjoint K B) : ∃ H : Plane ≃ₜ Plane, H '' A = A ∪ B ∧ ∀ x ∈ K, H x = x := by
  obtain ⟨H, img, fixed, _⟩ := attach_solid_isotopy h k ck sep
  exact ⟨H, img, fixed⟩

end Db666.D2Geometry

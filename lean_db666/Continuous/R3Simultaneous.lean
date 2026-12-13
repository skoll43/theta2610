import R3CornerSupport
import R3OpenSides
import R3HalfPatch
import R3Compress

/-!
# Straight traces on a neighbourhood of the entire closed face

Work in three disjoint open cells. Each change of coordinates is
the identity off its own cell and fixes the rim pointwise. Away from
the corners, a supporting line locally lies on the rim on both sides
of this change of coordinates.
-/

open Set Filter Topology
open scoped unitInterval

namespace Db666.R3

open D2Plane D2Geometry SphereReduction Theta2610Encoder Template

variable {U : Drawing} {A : Chart U} {t : Triple} {ht : t.Valid} {S : Square A ht}

private theorem all_three {x : Plane} {P : Strand → Plane → Prop}
    (p : ∀ i, ∀ᶠ w in 𝓝 x, P i w) : ∀ᶠ w in 𝓝 x, ∀ i, P i w := by
  filter_upwards [p .up,p .down,p .middle] with w a b c i
  cases i <;> assumption

private def cell (k : Strand) : Set Plane :=
  {z | ∀ j, j ≠ k → dist z (cornerMap k 0) < dist z (cornerMap j 0)}

private theorem cell_near (k : Strand) : cell k ∈ 𝓝 (cornerMap k 0) := by
  apply all_three (P := fun j z => j ≠ k → dist z (cornerMap k 0) < dist z (cornerMap j 0))
  intro j
  by_cases eq : j = k
  · exact Eventually.of_forall fun _ ne => (ne eq).elim
  have lt : dist (cornerMap k 0) (cornerMap k 0) < dist (cornerMap k 0) (cornerMap j 0) := by
    rw [dist_self]
    exact dist_pos.mpr (corner_injective.ne (Ne.symm eq))
  filter_upwards [(continuous_id.dist continuous_const).continuousAt.eventually_lt
    (continuous_id.dist continuous_const).continuousAt lt] with z h _
  exact h

private theorem on_rim (k : Strand) : level true (cornerMap k 0) = 0 :=
  (corner_level k).self_of_nhds.2.mpr (.inl ⟨le_rfl,rfl⟩)

theorem Alignment.simultaneous (L : Alignment S true) (upper : UpperPatch) :
    ∃ G : Plane ≃ₜ Plane, (∀ z, level true z = 0 → G z = z) ∧
      (∀ z, level true z ≤ 0 → level true (G z) ≤ 0) ∧
      ∀ k, ∀ᶠ z in 𝓝 (cornerMap k 0), ∀ i : Strand,
        L.J (G z) ∈ range (A.path (label t i)) ↔ OnLine i z := by
  choose F out fix maps near using fun k => L.corner_support k (cell k) (cell_near k) upper
  let G := ((F .up).trans (F .down)).trans (F .middle)
  refine ⟨G,?_,fun z hz => maps _ _ (maps _ _ (maps _ _ hz)),?_⟩
  · intro z hz
    simp only [G,Homeomorph.trans_apply,fix _ z hz]
  intro k
  have keep (j : Strand) (ne : j ≠ k) {w : Plane} (m : w ∈ cell k) : F j w = w :=
    out j _ fun h => (m j ne).not_ge (h k ne.symm).le
  have stays {w : Plane} (m : w ∈ cell k) : F k w ∈ cell k := by
    by_contra bad
    have eq : F k w = w := (F k).injective (out k _ bad)
    exact bad (eq.symm ▸ m)
  filter_upwards [cell_near k,near k] with z hz hit
  have fz := stays hz
  have eq : G z = F k z := by
    simp only [G,Homeomorph.trans_apply]
    cases k
    · rw [keep .down (by decide) fz,keep .middle (by decide) fz]
    · rw [keep .up (by decide) hz,keep .middle (by decide) fz]
    · rw [keep .up (by decide) hz,keep .down (by decide) hz]
  rw [eq]
  exact hit

theorem Alignment.straight_near (L : Alignment S true) (free : Free (read A) t)
    (upper : UpperPatch) : ∃ J : Plane ≃ₜ Plane,
      (∀ z, level true z = 0 → J z = L.J z) ∧
      ∀ z : Plane, level true z ≤ 0 → ∀ᶠ w in 𝓝 z, GoodAt A t J w := by
  obtain ⟨F,fix,maps,near⟩ := L.simultaneous upper
  obtain ⟨r,big,out,ends⟩ := S.collar free
  refine ⟨F.trans L.J,fun z hz => congrArg L.J (fix z hz),?_⟩
  intro z hz
  have hf := maps z hz
  have arcs : ∀ᶠ w in 𝓝 z, ∀ i : Strand,
      L.J (F w) ∈ range (A.path (label t i)) ↔ OnLine i w := by
    by_cases corner : ∃ k, z = cornerMap k 0
    · obtain ⟨k,rfl⟩ := corner
      exact near k
    have nc : ∀ k, z ≠ cornerMap k 0 := not_exists.mp corner
    have nc' : ∀ k, F z ≠ cornerMap k 0 := fun k eq =>
      nc k (F.injective (eq.trans (fix _ (on_rim k)).symm))
    have ct := F.continuous.tendsto z
    apply all_three
    intro i
    filter_upwards [ct.eventually (L.open_side hf nc'),line_boundary i hz nc,
      ct.eventually (line_boundary i hf nc')] with w side before after
    rw [side i]
    constructor
    · intro hit
      have eq : F w = w := F.injective (fix _ (after hit))
      rwa [eq] at hit
    · intro hit
      rwa [fix _ (before hit)]
  have small : ‖S.F (L.J (F z))‖ < r := by
    rcases hf.lt_or_eq with h | h
    · exact ((L.inside _).mp h).trans big
    · exact ((S.boundary _).mpr ((L.boundary _).mp h)).trans_lt big
  have ct : Continuous (fun w => ‖S.F (L.J (F w))‖) := by fun_prop
  filter_upwards [arcs,ct.continuousAt.eventually (gt_mem_nhds small)] with w hw sw
  change ‖S.F (L.J (F w))‖ < r at sw
  refine ⟨hw,?_,?_⟩
  · rintro e he ⟨s,eq⟩
    exact sw.not_ge (eq ▸ (out e he s).le)
  · intro e s hs eq
    exact sw.not_ge (eq ▸ (ends e s hs).le)

theorem Alignment.site (L : Alignment S true) (sf : RelativeSchoenflies)
    (free : Free (read A) t) : Nonempty (Site t A) := by
  obtain ⟨J,_,good⟩ := L.straight_near free (patch_upper sf)
  exact compress_site ht J good

end Db666.R3

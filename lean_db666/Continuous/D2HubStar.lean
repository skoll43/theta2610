import D2HubOrder
import D2VertexRay

/-!
# Actual ports of a finite hub star

Normalize each nonhorizontal direction by its absolute vertical
component. The two horizontal cut directions stay fixed. On the strict
hub cone this is also normalization in the maximum norm. The direction
of the port is independent of the radius and of the piece selected.
-/

open Set Filter Topology
open scoped unitInterval

namespace Db666.D2Geometry

open D2Plane D2Corners

variable {α : Type} [DecidableEq α]

structure HubStar (rot : List α) (e₁ e₂ : α) (g : α → I → Sphere)
    (t : α → I) (p : α → Plane) : Prop where
  nodup : rot.Nodup
  first : e₁ ∈ rot
  second : e₂ ∈ rot
  left : p e₁ = (-1, 0)
  right : p e₂ = (1, 0)
  hit : ∀ i ∈ rot, i ≠ e₁ → i ≠ e₂ → g i (t i) = ((0, 0) : Plane)
  radial : ∀ i ∈ rot, i ≠ e₁ → i ≠ e₂ → Radial (g i) (t i)
  cones : ∀ i ∈ rot, i ≠ e₁ → i ≠ e₂ → StrictCones (g i) (t i)
  ray : ∀ i ∈ rot, i ≠ e₁ → i ≠ e₂ → LocalRay (g i) (t i) 0 (p i)
  ccw : (rot.drop (rot.idxOf e₁ + 1) ++ rot.take (rot.idxOf e₁)).Pairwise
    (fun i j => RayCW (-(p j)) (-(p i)))

/-- One actual frontier contact on each residual edge of the star.
Neither cut edge has to supply a port. -/
def HubPorts (rot : List α) (e₁ e₂ : α) (g : α → I → Sphere)
    (t : α → I) (r : ℝ) (z : α → I) : Prop :=
  ∀ i ∈ rot, i ≠ e₁ → i ≠ e₂ → ∃ a b,
    Piece (height ∘ g i) r (t i) a b ∧ z i ∈ Icc a b ∧ height (g i (z i)) = r

namespace HubStar

noncomputable def normalize (v : Plane) : Plane :=
  if v.2 = 0 then v else |v.2|⁻¹ • v

private theorem scale (v : Plane) : ∃ c : ℝ, 0 < c ∧ normalize v = c • v := by
  unfold normalize
  split
  · exact ⟨1, zero_lt_one, (one_smul ℝ v).symm⟩
  · rename_i ne
    exact ⟨_, inv_pos.mpr (abs_pos.mpr ne), rfl⟩

private theorem normalized {v q : Plane} (scaled : ∃ c : ℝ, 0 < c ∧ q = c • v)
    (hy : |q.2| = 1) : q = normalize v := by
  obtain ⟨c, hc, rfl⟩ := scaled
  rw [Prod.smul_snd, smul_eq_mul, abs_mul, abs_of_pos hc] at hy
  have ne : v.2 ≠ 0 := by
    intro he
    simp [he] at hy
  rw [normalize, ite_eq_right ne, eq_inv_of_mul_eq_one_left hy]

private theorem order {u v : Plane} (h : RayCW (-u) (-v)) :
    RayCW (-(normalize u)) (-(normalize v)) := by
  obtain ⟨a, ha, hu⟩ := scale u
  obtain ⟨b, hb, hv⟩ := scale v
  rw [hu, hv, ← smul_neg, ← smul_neg, rayCW_scale ha hb]
  exact h

variable {rot : List α} {e₁ e₂ : α} {g : α → I → Sphere} {t : α → I} {p : α → Plane}

/-- All incident edges use the same range of radii. The quantification
over the selection z is inside the eventual statement. -/
theorem fixed_ports [Finite α] (h : HubStar rot e₁ e₂ g t p) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ z, HubPorts rot e₁ e₂ g t r z →
      HubRays rot e₁ e₂ (normalize ∘ p) ∧
      ∀ i ∈ rot, i ≠ e₁ → i ≠ e₂ → g i (z i) = ↑(r • normalize (p i)) := by
  have all : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ i, i ∈ rot ∧ i ≠ e₁ ∧ i ≠ e₂ →
      ∀ a b, Piece (height ∘ g i) r (t i) a b →
      ∀ u ∈ Icc a b, height (g i u) = r →
        g i u = ↑(r • normalize (p i)) ∧
        |(normalize (p i)).2| = 1 ∧ |(normalize (p i)).1| < 1 := by
    apply eventually_all.mpr
    intro i
    apply eventually_imp_distrib_left.mpr
    rintro ⟨hi, h₁, h₂⟩
    have each := (h.ray i hi h₁ h₂).vertex_ports (h.radial i hi h₁ h₂)
      (h.cones i hi h₁ h₂) (h.hit i hi h₁ h₂) (.inr (.inl rfl))
    filter_upwards [each] with r ports a b piece u hu level
    obtain ⟨q, eq, sc, _, _, hub⟩ := ports a b piece u hu level
    obtain ⟨hy, hx⟩ := hub rfl
    rw [← normalized sc hy]
    rw [zero_add] at eq
    exact ⟨eq, hy, hx⟩
  filter_upwards [all] with r data z hz
  have point (i : α) (hi : i ∈ rot) (h₁ : i ≠ e₁) (h₂ : i ≠ e₂) :
      g i (z i) = ↑(r • normalize (p i)) ∧
      |(normalize (p i)).2| = 1 ∧ |(normalize (p i)).1| < 1 := by
    obtain ⟨a, b, piece, mem, level⟩ := hz i hi h₁ h₂
    exact data i ⟨hi, h₁, h₂⟩ a b piece (z i) mem level
  refine ⟨⟨h.nodup, h.first, h.second, ?_, ?_, ?_, ?_, ?_⟩,
    fun i hi h₁ h₂ => (point i hi h₁ h₂).1⟩
  · simp [Function.comp, h.left, normalize]
  · simp [Function.comp, h.right, normalize]
  · intro i hi h₁ h₂
    obtain ⟨_, hy, hx⟩ := point i hi h₁ h₂
    rw [Function.comp_apply, hy, max_eq_right hx.le]
  · intro i hi h₁ h₂
    obtain ⟨_, hy, hx⟩ := point i hi h₁ h₂
    exact hx.trans_eq hy.symm
  · exact h.ccw.imp (fun cw => order cw)

theorem ports [Finite α] (h : HubStar rot e₁ e₂ g t p) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ z, HubPorts rot e₁ e₂ g t r z →
      ∃ q, HubRays rot e₁ e₂ q ∧
        ∀ i ∈ rot, i ≠ e₁ → i ≠ e₂ → g i (z i) = ((r * (q i).1, r * (q i).2) : Plane) := by
  filter_upwards [h.fixed_ports] with r fixed z hz
  exact ⟨normalize ∘ p, fixed z hz⟩

/-- The two outputs of the combinatorial scan classify the actual ports
on the complementary disk, for every simultaneous choice of pieces. -/
theorem split_ports [Finite α] (h : HubStar rot e₁ e₂ g t p) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ z, HubPorts rot e₁ e₂ g t r z →
      ∀ i ∈ rot, i ≠ e₁ → i ≠ e₂ →
        (i ∈ (splitCornerU rot e₁ e₂).1 ↔ g i (z i) ∈ stretch r 1) ∧
        (i ∈ (splitCornerU rot e₁ e₂).2 ↔ g i (z i) ∈ stretch r 5) := by
  filter_upwards [h.fixed_ports, self_mem_nhdsWithin] with r fixed hr z hz i hi h₁ h₂
  obtain ⟨rays, coord⟩ := fixed z hz
  rw [coord i hi h₁ h₂]
  exact (rays.port_membership (r := r) hr ⟨hi, h₁, h₂⟩).2

end HubStar
end Db666.D2Geometry

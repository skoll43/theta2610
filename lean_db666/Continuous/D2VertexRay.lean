import D2CapOrder
import D2NoSeams
import D2PortLimit

/-!
# From terminal radial branches to normalized ports

Only one branch extends beyond a terminal contact in parameter space.
Within its strict vertex cone the rectangular height is the maximum norm
of the displacement from the vertex. Dividing by the width preserves the
outgoing direction, including at a horizontal continuation of the cut.
-/

open Set Filter Topology
open scoped unitInterval

namespace Db666.D2Geometry

open D2Plane

def LocalRay (g : I → Sphere) (t : I) (x : ℝ) (p : Plane) : Prop :=
  ∀ᶠ z in 𝓝 t, z ≠ t → ∃ s : ℝ, 0 < s ∧ g z = ((x + s * p.1, s * p.2) : Plane)

private theorem initial_ray {α : Type} [TopologicalSpace α] [LinearOrder α] [OrderTopology α]
    {g : α → Sphere} {t : α} {x : ℝ} (branch : RadialBranch g t x)
    (first : ∀ z, t ≤ z) (more : ∃ b, t < b) :
    ∃ p : Plane, ∀ᶠ z in 𝓝 t, z ≠ t →
      ∃ s : ℝ, 0 < s ∧ g z = ((x + s * p.1, s * p.2) : Plane) := by
  obtain ⟨w, hw, dx, dy, speed, _, zero, inc, coords⟩ := branch more
  refine ⟨(dx, dy), ?_⟩
  filter_upwards [Iio_mem_nhds hw] with z hz ne
  have mem : z ∈ Icc t w := ⟨first z, hz.le⟩
  have pos := inc (left_mem_Icc.mpr hw.le) mem ((first z).lt_of_ne ne.symm)
  exact ⟨speed z, zero ▸ pos, coords z mem⟩

theorem radial_vertex_ray {g : I → Sphere} {t : I} {x : ℝ}
    (rad : Radial g t) (atx : g t = ((x, 0) : Plane)) (terminal : t = 0 ∨ t = 1) :
    ∃ p, LocalRay g t x p := by
  obtain ⟨_, y, _, aty, right, left⟩ := rad
  have eq : y = x := congrArg Prod.fst (OnePoint.coe_injective (aty.symm.trans atx))
  subst y
  rcases terminal with rfl | rfl
  · exact initial_ray right (fun _ => unitInterval.nonneg') ⟨1, zero_lt_one⟩
  · exact initial_ray (α := Iᵒᵈ) left (fun _ => unitInterval.le_one')
      ⟨(0 : I), (show (0 : I) < 1 from zero_lt_one)⟩

private def Sector (x dx dy : ℝ) : Prop :=
  (x = -1 → dx < |dy|) ∧ (x = 1 → -dx < |dy|) ∧ (x = 0 → |dx| < |dy|)

private theorem local_sector {g : I → Sphere} {t : I} {x : ℝ}
    (cone : StrictCones g t) (atx : g t = ((x, 0) : Plane))
    (vertex : x = -1 ∨ x = 0 ∨ x = 1) :
    ∀ᶠ z in 𝓝 t, z ≠ t → ∀ dx dy : ℝ, g z = ((x + dx, dy) : Plane) → Sector x dx dy := by
  rcases vertex with rfl | rfl | rfl
  · filter_upwards [cone.left atx] with z branch ne dx dy coords
    obtain ⟨a, b, h, lt⟩ := branch ne
    have eq := OnePoint.coe_injective (h.symm.trans coords)
    simp only [Prod.mk.injEq, add_right_inj] at eq
    norm_num [Sector, ← eq.1, ← eq.2]
    exact lt
  · filter_upwards [cone.hub atx] with z branch ne dx dy coords
    obtain ⟨a, b, h, lt⟩ := branch ne
    have eq := OnePoint.coe_injective (h.symm.trans coords)
    simp only [Prod.mk.injEq, zero_add] at eq
    norm_num [Sector, ← eq.1, ← eq.2]
    exact lt
  · filter_upwards [cone.right atx] with z branch ne dx dy coords
    obtain ⟨a, b, h, lt⟩ := branch ne
    have eq := OnePoint.coe_injective (h.symm.trans coords)
    simp only [Prod.mk.injEq, add_right_inj] at eq
    norm_num [Sector, ← eq.1, ← eq.2]
    exact lt

private theorem vertex_height {x dx dy r : ℝ} (hr : r < 1)
    (vertex : x = -1 ∨ x = 0 ∨ x = 1) (cone : Sector x dx dy)
    (level : height ((x + dx, dy) : Plane) = r) : max |dx| |dy| = r := by
  change min 1 (max (|x + dx| - 1) |dy|) = r at level
  rw [min_eq_iff] at level
  have h := (level.resolve_left (fun h => hr.ne' h.1)).1
  have hy := (le_max_right _ _).trans_eq h
  rcases vertex with rfl | rfl | rfl
  · have lt := cone.1 rfl
    rw [abs_of_neg (show -1 + dx < 0 by linarith), show -(-1 + dx) - 1 = -dx by linarith] at h
    rw [abs_eq_max_neg, max_comm dx, max_assoc, max_eq_right lt.le, h]
  · have lt := cone.2.2 rfl
    rw [zero_add, max_eq_right (by linarith : |dx| - 1 ≤ |dy|)] at h
    exact (max_eq_right lt.le).trans h
  · have lt := cone.2.1 rfl
    rw [abs_of_pos (show 0 < 1 + dx by linarith), show 1 + dx - 1 = dx by linarith] at h
    rw [abs_eq_max_neg, max_assoc, max_eq_right lt.le, h]

private theorem normalized {x r : ℝ} {q : Plane} (hr : 0 < r)
    (cone : Sector x (r * q.1) (r * q.2)) (level : max |r * q.1| |r * q.2| = r) :
    (x = -1 → Cap q) ∧ (x = 1 → Cap (-q)) ∧ (x = 0 → |q.2| = 1 ∧ |q.1| < 1) := by
  have norm : max |q.1| |q.2| = 1 := by
    apply mul_left_cancel₀ hr.ne'
    simpa only [mul_max_of_nonneg _ _ hr.le, mul_one, abs_mul, abs_of_pos hr] using level
  simp only [Sector, abs_mul, abs_of_pos hr, ← mul_neg, mul_lt_mul_iff_right₀ hr] at cone
  refine ⟨fun h => ⟨norm, cone.1 h⟩, fun h => ?_, fun h => ?_⟩
  · simpa only [Cap, Prod.fst_neg, Prod.snd_neg, abs_neg] using And.intro norm (cone.2.1 h)
  · have lt := cone.2.2 h
    rw [max_eq_right lt.le] at norm
    exact ⟨norm, lt.trans_eq norm⟩

theorem LocalRay.vertex_ports {g : I → Sphere} {t : I} {x : ℝ} {p : Plane}
    (ray : LocalRay g t x p) (rad : Radial g t) (cone : StrictCones g t)
    (atx : g t = ((x, 0) : Plane)) (vertex : x = -1 ∨ x = 0 ∨ x = 1) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ a b, Piece (height ∘ g) r t a b →
      ∀ z ∈ Icc a b, height (g z) = r →
      ∃ q : Plane, g z = ((x + r * q.1, r * q.2) : Plane) ∧
        (∃ c : ℝ, 0 < c ∧ q = c • p) ∧ (x = -1 → Cap q) ∧
        (x = 1 → Cap (-q)) ∧ (x = 0 → |q.2| = 1 ∧ |q.1| < 1) := by
  let U := {z | z ≠ t → ∃ s : ℝ, 0 < s ∧ g z = ((x + s * p.1, s * p.2) : Plane) ∧
    Sector x (s * p.1) (s * p.2)}
  have near : U ∈ 𝓝 t := by
    filter_upwards [ray, local_sector cone atx vertex] with z hray hs ne
    obtain ⟨s, pos, coords⟩ := hray ne
    exact ⟨s, pos, coords, hs ne _ _ coords⟩
  filter_upwards [piece_near (radial_rise rad) rad.height_zero near,
    Ioo_mem_nhdsGT (show (0 : ℝ) < 1 from zero_lt_one)] with r close hr a b j z hz level
  have ne : z ≠ t := by
    rintro rfl
    exact hr.1.ne (rad.height_zero.symm.trans level)
  have inU : z ∈ U := by
    rcases (j.ports z hz).mp level with ⟨rfl, _⟩ | ⟨rfl, _⟩
    · exact (close _ _ j).1
    · exact (close _ _ j).2
  obtain ⟨s, pos, coords, sectionAt⟩ := inU ne
  rw [coords] at level
  have size := vertex_height hr.2 vertex sectionAt level
  let q : Plane := (s / r) • p
  have scale (v : ℝ) : r * (s / r * v) = s * v := by
    rw [← mul_assoc, mul_div_cancel₀ _ hr.1.ne']
  have hx : r * q.1 = s * p.1 := scale _
  have hy : r * q.2 = s * p.2 := scale _
  refine ⟨q, by rw [hx, hy, coords], ⟨s / r, div_pos pos hr.1, rfl⟩, ?_⟩
  apply normalized hr.1 <;> rwa [hx, hy]

end Db666.D2Geometry

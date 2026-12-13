import D2PolygonStars
import D2PolygonCross

/-!
# Independence of the chosen affine blocks

Two overlapping linear intervals have positively proportional oriented
chords. In particular, changing the finite cover of each parametrized
edge does not change the angular order of its outgoing chords.
-/

open Set
open scoped unitInterval

namespace Db666.D2Geometry

open D2Incidence D2Plane ContinuousCrossingOrder

theorem LinearOn.parallel {f : I → Plane} {a b u v t : I}
    (h : LinearOn f a b) (k : LinearOn f u v) (ht : t ∈ Ioo a b) (ht' : t ∈ Ioo u v) :
    ∃ r : ℝ, 0 < r ∧ f v - f u = r • (f b - f a) := by
  let z := min b v
  have hz : t < z := lt_min ht.2 ht'.2
  have hab := ht.1.trans ht.2
  have huv := ht'.1.trans ht'.2
  have one := h.slope hab (z := z) ⟨(ht.1.trans hz).le, min_le_left ..⟩
    (Ioo_subset_Icc_self ht)
  have two := k.slope huv (z := z) ⟨(ht'.1.trans hz).le, min_le_right ..⟩
    (Ioo_subset_Icc_self ht')
  have pos : 0 < (z : ℝ) - t := sub_pos.mpr hz
  have pa : 0 < ((z : ℝ) - t) / ((b : ℝ) - a) := div_pos pos (sub_pos.mpr hab)
  have pu : 0 < ((z : ℝ) - t) / ((v : ℝ) - u) := div_pos pos (sub_pos.mpr huv)
  refine ⟨_, mul_pos (inv_pos.mpr pu) pa, ?_⟩
  rw [mul_smul, eq_inv_smul_iff₀ pu.ne']
  exact add_left_cancel (two.symm.trans one)

/-- At the last terminal both chords are traversed backwards. -/
theorem Neighbour.parallel {f : I → Plane} {t w z : I}
    (h : Neighbour f t w) (k : Neighbour f t z) :
    ∃ r : ℝ, 0 < r ∧ f z - f t = r • (f w - f t) := by
  rcases h with ⟨rfl, hw, line⟩ | ⟨rfl, hw, line⟩
  · obtain ⟨_, hz, line'⟩ := k.resolve_right (fun bad => zero_ne_one bad.1)
    obtain ⟨u, hu, ub⟩ := exists_between (lt_min hw hz)
    exact line.parallel line' (t := u)
      ⟨hu, ub.trans_le (min_le_left ..)⟩ ⟨hu, ub.trans_le (min_le_right ..)⟩
  · obtain ⟨_, hz, line'⟩ := k.resolve_left (fun bad => one_ne_zero bad.1)
    obtain ⟨u, au, hu⟩ := exists_between (max_lt hw hz)
    obtain ⟨r, hr, eq⟩ := line.parallel line' (t := u)
      ⟨(le_max_left ..).trans_lt au, hu⟩ ⟨(le_max_right ..).trans_lt au, hu⟩
    refine ⟨r, hr, ?_⟩
    rw [← neg_sub (f 1) (f z), eq, ← smul_neg, neg_sub]

variable {S : S2JordanSchoenfliesModel} {G : SimpleGraphFin}
variable [TopologicalSpace S.Point] {T : TopologicalS2Thrackle S G}
variable {P : ParameterizedEdges T}

namespace PlanarDrawing

variable (D : PlanarDrawing P) (E : ∀ e, Polyline (D.path e))

def reblock : PlanarDrawing P := { D with poly := E }

theorem terminal_neighbour (v : Fin G.numVerts) (e : Fin G.numEdges) :
    Neighbour (D.path e) (terminalTime G v e) (D.near v e) := by
  rcases D.near_block v e with ⟨ht, hw, block⟩ | ⟨ht, hw, block⟩
  · exact .inl ⟨ht, hw, (D.poly e).linear (0, D.near v e) block⟩
  · exact .inr ⟨ht, hw, (D.poly e).linear (D.near v e, 1) block⟩

theorem reblock_chord (v : Fin G.numVerts) (e : Fin G.numEdges) :
    ∃ r : ℝ, 0 < r ∧ (D.reblock E).chord v e = r • D.chord v e :=
  (D.terminal_neighbour v e).parallel ((D.reblock E).terminal_neighbour v e)

theorem reblock_realizes {R : Rotations G} (rot : D.Realizes R) :
    (D.reblock E).Realizes R := by
  intro v ref href
  apply (rot v ref href).imp
  intro i j h
  obtain ⟨a, ha, refEq⟩ := D.reblock_chord E v ref
  obtain ⟨b, hb, jEq⟩ := D.reblock_chord E v j
  obtain ⟨d, hd, iEq⟩ := D.reblock_chord E v i
  rw [refEq, jEq, iEq]
  exact h.scale ha hb hd

end PlanarDrawing
end Db666.D2Geometry

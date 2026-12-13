import K13Projection

/-!
# Only the omitted arm can collapse under the two-arm projection

Each of the retained arms occupies a separate interval of slots, disjoint
from both possible hub positions. Within an arm its index order is strict.
-/

namespace Db666.K13

private theorem first_injective {a b : Mark}
    (eq : D2Intervals.position .e1 a.first = D2Intervals.position .e1 b.first) : a = b := by
  have ne₁ := (Mark.first_order a b).not.mp (by rw [eq]; exact Nat.lt_irrefl _)
  have ne₂ := (Mark.first_order b a).not.mp (by rw [eq]; exact Nat.lt_irrefl _)
  have same : a.index = b.index := Fin.ext (by omega)
  rw [← Mark.read_index a, same, Mark.read_index]

private theorem second_injective {a b : Mark}
    (eq : D2Intervals.position .e2 a.second = D2Intervals.position .e2 b.second) : a = b := by
  have ne₁ := (Mark.second_order a b).not.mp (by rw [eq]; exact Nat.lt_irrefl _)
  have ne₂ := (Mark.second_order b a).not.mp (by rw [eq]; exact Nat.lt_irrefl _)
  have same : a.index = b.index := Fin.ext (by omega)
  rw [← Mark.read_index a, same, Mark.read_index]

private theorem first_ne_hub (a : D2Intervals.Port 18) (i j k : Arm) :
    D2Intervals.position .e1 a ≠ hubPosition i j k := by
  rcases a with ⟨_|(_|_),u⟩ <;> simp only [Ne, Fin.ext_iff,D2Intervals.position,hubPosition] <;>
    split <;> dsimp only <;> omega

private theorem second_ne_hub (a : D2Intervals.Port 18) (i j k : Arm) :
    D2Intervals.position .e2 a ≠ hubPosition i j k := by
  rcases a with ⟨_|(_|_),u⟩ <;> simp only [Ne, Fin.ext_iff,D2Intervals.position,hubPosition] <;>
    split <;> dsimp only <;> omega

theorem project_ne {i j : Arm} (lt : i < j) {x q : Spot} (supported : x.k = i ∨ x.k = j)
    (ne : x ≠ q) : project i j x ≠ project i j q := by
  intro eq
  have diff : x.k = q.k → x.mark ≠ q.mark :=
    fun same marks => ne (Spot.mk.injEq .. |>.mpr ⟨same,marks⟩)
  unfold project at eq
  rcases supported with first | second
  · rw [ite_eq_left first] at eq
    split at eq
    · exact diff (first.trans (by assumption : q.k = i).symm) (first_injective eq)
    · split at eq
      · exact (D2Intervals.first_before_second _ _).ne (congrArg Fin.val eq)
      · exact first_ne_hub _ _ _ _ eq
  · have off : x.k ≠ i := fun h => lt.ne (h.symm.trans second)
    rw [ite_eq_right off, ite_eq_left second] at eq
    split at eq
    · exact (D2Intervals.first_before_second _ _).ne (congrArg Fin.val eq.symm)
    · split at eq
      · exact diff (second.trans (by assumption : q.k = j).symm) (second_injective eq)
      · exact second_ne_hub _ _ _ _ eq

end Db666.K13

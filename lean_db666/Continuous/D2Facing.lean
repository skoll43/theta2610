import D2Adapted

/-!
# D2-02. The two ports facing the middle chord

Each encounter interval has exactly one level point strictly between
the two contact parameters. These two ports retain their contact labels
when the stored edge traverses the contacts in reverse order.
-/

open Set
open scoped unitInterval

namespace Db666.D2Geometry

/-- The endpoint of [a,b] facing the contact at y from the contact at x. -/
noncomputable def facing (x y a b : I) : I := if x < y then b else a

namespace Two

variable {f : I → ℝ} {r : ℝ} {x y a b l d : I} (p : Two f r x y a b l d)

include p

private theorem facing_order :
    (x < y ∧ b < l ∧ a < d) ∨ (y < x ∧ d < a ∧ l < b) := by
  rcases p.gap with g | g
  · have xy := p.first.after.trans_lt (g.lt.trans_le p.second.before)
    exact .inl ⟨xy, g.lt, p.first.before.trans_lt (xy.trans_le p.second.after)⟩
  · have yx := p.second.after.trans_lt (g.lt.trans_le p.first.before)
    exact .inr ⟨yx, g.lt, p.second.before.trans_lt (yx.trans_le p.first.after)⟩

theorem facing_spec :
    facing x y a b ∈ Icc a b ∧ f (facing x y a b) = r ∧
      ((x < facing x y a b ∧ facing x y a b < y) ∨
       (y < facing x y a b ∧ facing x y a b < x)) := by
  have ab := p.first.before.trans p.first.after
  rcases p.facing_order with ⟨xy, bl, _⟩ | ⟨yx, da, _⟩
  · obtain ⟨xb, _, level⟩ := p.first.outgoing (xy.trans_le unitInterval.le_one')
    rw [facing, ite_eq_left xy]
    exact ⟨right_mem_Icc.mpr ab, level, .inl ⟨xb, bl.trans_le p.second.before⟩⟩
  · obtain ⟨_, ax, level⟩ := p.first.incoming (unitInterval.nonneg'.trans_lt yx)
    rw [facing, ite_eq_right yx.not_gt]
    exact ⟨left_mem_Icc.mpr ab, level, .inr ⟨p.second.after.trans_lt da, ax⟩⟩

theorem facing_unique {z : I} (hz : z ∈ Icc a b) (level : f z = r)
    (between : (x < z ∧ z < y) ∨ (y < z ∧ z < x)) :
    z = facing x y a b := by
  have port := (p.first.ports z hz).mp level
  rcases between with ⟨xz, zy⟩ | ⟨yz, zx⟩
  · rw [facing, ite_eq_left (xz.trans zy)]
    exact (port.resolve_left (fun h => (p.first.before.trans_lt xz).ne' h.1)).1
  · rw [facing, ite_eq_right (yz.trans zx).not_gt]
    exact (port.resolve_right (fun h => (zx.trans_le p.first.after).ne h.1)).1

theorem facing_lt : facing x y a b < facing y x l d ↔ x < y := by
  rcases p.facing_order with ⟨xy, bl, _⟩ | ⟨yx, da, _⟩
  · rw [facing, facing, ite_eq_left xy, ite_eq_right xy.not_gt]
    exact iff_of_true bl xy
  · rw [facing, facing, ite_eq_right yx.not_gt, ite_eq_left yx]
    exact iff_of_false da.not_gt yx.not_gt

theorem facing_ne : facing x y a b ≠ facing y x l d := by
  rcases p.facing_order with h | h
  · exact (p.facing_lt.mpr h.1).ne
  · exact (p.swap.facing_lt.mpr h.1).ne'

theorem facing_proper {X : Type} [TopologicalSpace X] {g : I → X} {D : Set X}
    (h : ProperChord g D b l ∨ ProperChord g D d a) :
    ProperChord g D (min (facing x y a b) (facing y x l d))
      (max (facing x y a b) (facing y x l d)) := by
  rcases p.facing_order with ⟨xy, bl, ad⟩ | ⟨yx, da, lb⟩
  · rw [facing, facing, ite_eq_left xy, ite_eq_right xy.not_gt,
      min_eq_left bl.le, max_eq_right bl.le]
    exact h.resolve_right fun wrong => ad.not_gt wrong.lt
  · rw [facing, facing, ite_eq_right yx.not_gt, ite_eq_left yx,
      min_eq_right da.le, max_eq_left da.le]
    exact h.resolve_left fun wrong => lb.not_gt wrong.lt

/-- The unoriented parameter interval is exactly the union used by
the crossing query. One of the two ordered intervals is empty. -/
theorem facing_gap :
    uIcc (facing x y a b) (facing y x l d) = Icc b l ∪ Icc d a := by
  rcases p.facing_order with ⟨xy, bl, ad⟩ | ⟨yx, da, lb⟩
  · rw [facing, facing, ite_eq_left xy, ite_eq_right xy.not_gt, uIcc_of_le bl.le,
      Icc_eq_empty_of_lt ad, union_empty]
  · rw [facing, facing, ite_eq_right yx.not_gt, ite_eq_left yx, uIcc_of_ge da.le,
      Icc_eq_empty_of_lt lb, empty_union]

end Two
end Db666.D2Geometry

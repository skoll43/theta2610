import SphereGrid
import SphereHits
import SphereBanks

/-!
# The parity at the remaining pole

In the edge enumeration exactly 72 ordered pairs must cross and 15
blocks have odd comparison parity. The other enumeration has only one
uncancelled block, at the common pole of the three paths.
-/

namespace Db666.D2Geometry.PoleParity

open KCompare Theta2610Encoder KSignedSum

def banks (i j : Edge) : Bool :=
  (i == 1 && j == 8) ^^
    ((i == 1 && theta2610SimpleGraph.mustCross (0 : Edge) j) ^^
     (theta2610SimpleGraph.mustCross (0 : Edge) i && j == 1))

def required (i j : Edge) := theta2610SimpleGraph.mustCross i j

private theorem edge_block (p : Pattern) (i j : Edge) (hi : i ∈ longSix) (hj : j ∈ longTen) :
    block p i j = (banks i j ^^ required i j) := by
  have i0 : i ≠ 0 := fun eq => (by decide : (0 : Edge) ∉ longSix) (eq ▸ hi)
  have j0 : j ≠ 0 := fun eq => (by decide : (0 : Edge) ∉ longTen) (eq ▸ hj)
  have split (x : Label) : parity (group j) (cell p x) =
      (parity (group j) (fun y => decide (pos p x < pos p y)) ^^
       parity (group j) (hit p x)) :=
    parity_add _ _ _
  unfold block
  simp only [split]
  rw [parity_add,bank_comparisons p i j hi hj,hits p i j i0 j0]
  rfl

def count (f : Edge → Edge → Bool) : ℕ :=
  (longSix.flatMap fun i => longTen.filter (f i)).length

theorem counts : count required = 72 ∧ count banks = 15 := by decide

theorem grid_edges (p : Pattern) :
    grid p (longSix.flatMap group) (longTen.flatMap group) = true := by
  have eq : (parity longSix fun i =>
      parity longTen fun j => banks i j ^^ required i j) = true := by decide
  rw [grid_map]
  refine Eq.trans (parity_congr ?_) eq
  exact fun i hi => parity_congr fun j hj => edge_block p i j hi hj

theorem pole_rect (p : Pattern)
    (law : ∀ {x z y w}, row x z → row y w → x.2 ≠ y.2 → rect p x z y w = false) :
    rect p anchor left anchor right = true := by
  rw [← grid_vertices p law,← grid_perm p group_six group_ten,grid_edges]

private theorem final_order (a b c : Fin 72) (ab : a ≠ b) (bc : b ≠ c) (ca : c ≠ a)
    (h : (decide (a < c) ^^ (decide (b < a) ^^ decide (b < c))) = true) :
    cwStrictBetween 72 a.val c.val b.val = true := by
  rw [KPortOrder.cwStrictBetween_xor a c b ab bc ca]
  have rev {x y : Fin 72} (ne : x ≠ y) : decide (x.val < y.val) = !decide (y < x) := by
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not]
    omega
  rw [rev ab,rev ca]
  change (((!decide (b < a)) != decide (b < c)) != !decide (a < c)) = true
  revert h
  cases decide (a < c) <;> cases decide (b < a) <;> cases decide (b < c) <;> decide

/-- Ports of edges 1, 17 and 7, in that order around the cut.
The pole order is the sole unknown after the two counts. -/
theorem pole_order (p : Pattern) (ab : pos p anchor ≠ pos p left)
    (bc : pos p left ≠ pos p right) (ca : pos p right ≠ pos p anchor)
    (law : ∀ {x z y w}, row x z → row y w → x.2 ≠ y.2 → rect p x z y w = false) :
    cwStrictBetween 72 (pos p anchor).val (pos p right).val (pos p left).val = true := by
  have h := pole_rect p law
  have aa : hit p anchor anchor = false := rfl
  have ac : hit p anchor right = false := rfl
  have ba : hit p left anchor = false := rfl
  have bc' : hit p left right = false := rfl
  simp only [rect,cell,aa,ac,ba,bc',Bool.xor_false,lt_self_iff_false,decide_false,
    Bool.false_xor] at h
  exact final_order _ _ _ ab bc ca h

end Db666.D2Geometry.PoleParity

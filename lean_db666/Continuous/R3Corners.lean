import R3Extensions
import R3StraightModel

/-!
# Affine charts for the three corners of the upper triangle

Index a corner by the opposite strand. The two positive unit vectors
go from that corner to its two neighbors in cyclic strand order.
-/

open Set Filter Topology

namespace Db666.R3.Template

open D2Plane

def cyc : Strand → Strand
  | .up => .down
  | .down => .middle
  | .middle => .up

noncomputable def cornerMap (k : Strand) : Plane ≃ₜ Plane where
  toFun z := match k with
    | .up => (-1 + z.1 + 2*z.2, 1 - z.1)
    | .down => (1 - 2*z.1 - z.2, 1 - z.2)
    | .middle => (z.1 - z.2, z.1 + z.2)
  invFun p := match k with
    | .up => (1 - p.2, (p.1 + p.2)/2)
    | .down => ((p.2 - p.1)/2, 1 - p.2)
    | .middle => ((p.1 + p.2)/2, (p.2 - p.1)/2)
  left_inv _ := by cases k <;> apply Prod.ext <;> dsimp <;> ring
  right_inv _ := by cases k <;> apply Prod.ext <;> dsimp <;> ring
  continuous_toFun := by cases k <;> dsimp <;> fun_prop
  continuous_invFun := by cases k <;> dsimp <;> fun_prop

theorem corner_injective : Function.Injective (fun k => cornerMap k 0) := by
  intro i j
  cases i <;> cases j <;> norm_num [cornerMap]

theorem corner_hor (k : Strand) (z : Plane) :
    OnLine (cyc k) (cornerMap k z) ↔ z.2 = 0 := by
  cases k <;> simp [cyc,OnLine,cornerMap] <;> grind

theorem corner_vert (k : Strand) (z : Plane) :
    OnLine (cyc (cyc k)) (cornerMap k z) ↔ z.1 = 0 := by
  cases k <;> simp [cyc,OnLine,cornerMap] <;> grind

theorem corner_line (k : Strand) (z : Plane) :
    OnLine k (cornerMap k z) ↔ z.1 + z.2 = 1 := by
  cases k <;> simp [OnLine,cornerMap] <;> grind

theorem corner_miss (k : Strand) : ¬ OnLine k (cornerMap k 0) := by
  simp [corner_line]

private theorem sum_small : ∀ᶠ z in 𝓝 (0 : Plane), z.1 + z.2 < 1 :=
  (continuous_fst.add continuous_snd).continuousAt.eventually
    (gt_mem_nhds (show (0 : Plane).1 + (0 : Plane).2 < 1 by simp))

theorem corner_miss_near (k : Strand) : ∀ᶠ z in 𝓝 (0 : Plane), ¬ OnLine k (cornerMap k z) := by
  filter_upwards [sum_small] with z small
  exact mt (corner_line k z).mp small.ne

theorem corner_neg (k : Strand) (z : Plane) :
    level true (cornerMap k z) < 0 ↔ 0 < z.1 ∧ 0 < z.2 ∧ z.1 + z.2 < 1 := by
  rw [level_neg,abs_lt]
  cases k <;> simp [cornerMap,phase] <;> grind

theorem corner_nonpos (k : Strand) (z : Plane) :
    level true (cornerMap k z) ≤ 0 ↔ 0 ≤ z.1 ∧ 0 ≤ z.2 ∧ z.1 + z.2 ≤ 1 := by
  rw [level,max_le_iff,sub_nonpos,sub_nonpos,abs_le]
  cases k <;> simp [cornerMap,phase] <;> grind

theorem corner_level (k : Strand) : ∀ᶠ z in 𝓝 (0 : Plane),
    (level true (cornerMap k z) < 0 ↔ 0 < z.1 ∧ 0 < z.2) ∧
    (level true (cornerMap k z) = 0 ↔
      (0 ≤ z.1 ∧ z.2 = 0) ∨ (z.1 = 0 ∧ 0 ≤ z.2)) := by
  filter_upwards [sum_small] with z small
  have neg := corner_neg k z
  have closed := corner_nonpos k z
  grind

end Db666.R3.Template

import D2Retiming
import D2Subdivision
import D2WordCross
import D2CyclicWord
import D2FiniteImage
import D2PolyGerm

/-! Exact examples for the polygonal chart and its finite tests. -/

open Set
open scoped unitInterval

namespace Db666.CheckD2Polygon

open D2Geometry D2Plane

noncomputable section

def half : I := ⟨1 / 2, by norm_num⟩

/-- The path (0,0) → (1,1) → (0,2) doubles back in the horizontal projection. -/
def bend (t : I) : Plane := (1 - |2 * (t : ℝ) - 1|, 2 * (t : ℝ))

def path : Polyline bend where
  blocks := {(0, half), (half, 1)}
  cover t := by
    rcases le_total t half with h | h
    · exact ⟨(0, half), by simp, unitInterval.nonneg', h⟩
    · exact ⟨(half, 1), by simp, h, unitInterval.le_one'⟩
  linear b hb := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hb
    rcases hb with rfl | rfl
    · refine ⟨(0, 0), (2, 2), fun z hz => ?_⟩
      have h : (z : ℝ) ≤ 1 / 2 := hz.2
      rw [bend, abs_of_nonpos (by linarith)]
      apply Prod.ext <;> dsimp <;> ring
    · refine ⟨(2, 0), (-2, 2), fun z hz => ?_⟩
      have h : (1 : ℝ) / 2 ≤ z := hz.1
      rw [bend, abs_of_nonneg (by linarith)]
      apply Prod.ext <;> dsimp <;> ring

theorem initial_ray : LocalRay (fun t => bend t) 0 0 (1, 1) := by
  have h : Neighbour bend 0 half :=
    .inl ⟨rfl, by change (0 : ℝ) < 1 / 2; norm_num,
      path.linear (0, half) (by simp [path])⟩
  have ray := h.ray (g := fun t => bend t) (fun _ => rfl)
    (show bend 0 = (0, 0) by norm_num [bend])
  norm_num [bend, half] at ray ⊢
  exact ray

/-- First take (x,y) to (y−1,y−x), then subtract the right-hand slope. -/
def straighten : Word :=
  [.affine ⟨(0, 1), (-1, 1), by norm_num [det]⟩ (-1, 0), .hinge 0 (-2)]

theorem flattened : straighten.eval ∘ bend = fun t : I => (2 * (t : ℝ) - 1, 0) := by
  apply path.image_nodes straighten
  · norm_num [Polyline.Safe, path, straighten, Word.Safe, Move.Safe, Move.eval,
      PositiveFrame.map, half, bend]
  · refine ⟨(-1, 0), (2, 0), fun t _ => ?_⟩
    apply Prod.ext <;> dsimp <;> ring
  · norm_num [path, straighten, Word.eval, Move.eval, PositiveFrame.map, half, bend, max_def]

def fold : Word := [.hinge 0 (-2)]

/-- The true image of the midpoint has height 0, while interpolating the
images of the two endpoints gives height −1. -/
theorem unsafe_midpoint :
    ¬fold.Safe (-1, 0) (1, 0) ∧
    fold.eval (blend (-1, 0) (1, 0) (1 / 2)) = (0, 0) ∧
    blend (fold.eval (-1, 0)) (fold.eval (1, 0)) (1 / 2) = (0, -1) := by
  norm_num [fold, Word.Safe, Move.Safe, Word.eval, Move.eval, blend, max_def]

theorem crossing : fold.Regular (blend (0, 0) (2, 0) (1 / 2)) := by
  apply fold.regular_of_cross (c := (1, -1)) (d := (1, 1)) (s := 1 / 2)
  all_goals norm_num [fold, Word.Safe, Move.Safe, blend, det]

/-- A hinge through the vertex reverses a pair's determinant sign while
preserving the clockwise order of the three rays. -/
theorem vertex :
    0 < det (1, 0) (-1, 1) ∧ det (fold.eval (1, 0)) (fold.eval (-1, 1)) < 0 ∧
    CycleCW (fold.eval (1, 0)) (fold.eval (-1, 1)) (fold.eval (0, 1)) := by
  refine ⟨by norm_num [det], by norm_num [fold, det, Word.eval, Move.eval, max_def], ?_⟩
  have fixed : fold.eval 0 = 0 := by simp [fold, Word.eval, Move.eval]
  have keep := fold.cycle (o := 0) (p := (1, 0)) (q := (-1, 1)) (r := (0, 1))
    (by norm_num [fold, Word.Safe, Move.Safe]) (by norm_num [fold, Word.Safe, Move.Safe])
    (by norm_num [fold, Word.Safe, Move.Safe]) (by norm_num [CycleCW, det])
  simpa only [fixed, sub_zero] using keep

def nodes : List Plane := [(0, 0), (1, 1), (2, -1), (4, 1)]

theorem interpolation :
    (HingeGraph.interpolate nodes).jumps = [(1, -3), (2, 3)] ∧
    nodes.IsChain (fun p q => ∀ t ∈ Icc (0 : ℝ) 1,
      (HingeGraph.interpolate nodes).word.eval (blend p q t) = ((blend p q t).1, 0)) := by
  constructor
  · norm_num [nodes, HingeGraph.interpolate, HingeGraph.changes, HingeGraph.secant]
  · exact HingeGraph.interpolate_segments (by norm_num [nodes, List.pairwise_cons])

/-- The first horizontal displacement is 2 and the second is 5. Both
target intervals have unit length. Each formula holds on a whole arm. -/
def timed : List (Plane × ℝ) := [((-2,3),-1), ((0,-1),0), ((5,2),1)]

theorem unequal_speeds (u : ℝ) (hu : u ∈ Icc (0 : ℝ) 1) :
    (Retiming.word timed).eval (blend (-2,3) (0,-1) u) = (u-1, 0) ∧
    (Retiming.word timed).eval (blend (0,-1) (5,2) u) = (u, 0) := by
  have h := Retiming.segments (nodes := timed) (by norm_num [timed, List.pairwise_cons])
    (by norm_num [timed, List.pairwise_cons])
  obtain ⟨a,b⟩ := List.isChain_cons_cons.mp h
  have one := a u hu
  have two := (List.isChain_pair.mp b) u hu
  simp only [mul_neg, mul_one, mul_zero, zero_add, add_zero, neg_sub] at one two
  exact ⟨one,two⟩

/-- The two bends created on the first leg have distinct abscissas.
Both words share a subdivision, preserving the interior around t = 1/8. -/
theorem subdivision :
    ∃ E : Polyline bend, E.Safe [.hinge (1/3) 1] ∧ E.Safe [.hinge (2/3) (-1)] ∧
      ∃ u ∈ E.blocks, (u.1 : ℝ) < 1/8 ∧ 1/8 < (u.2 : ℝ) := by
  let t : I := ⟨1/8, by norm_num⟩
  obtain ⟨E, safe, _, keep⟩ := path.refine_words [[.hinge (1/3) 1], [.hinge (2/3) (-1)]]
  refine ⟨E, safe _ (by simp), safe _ (by simp), ?_⟩
  apply keep t
  · refine ⟨(0,half), by simp [path], ?_⟩
    change (0 : ℝ) < 1/8 ∧ (1 : ℝ)/8 < 1/2
    norm_num
  · intro W h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl <;> norm_num [Word.Regular, Move.Regular, bend, t]

end
end Db666.CheckD2Polygon

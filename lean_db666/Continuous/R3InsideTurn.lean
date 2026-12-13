import R3Glue
import D2RetimedTurn

/-!
# Moving a tripod through the inside of the square

The three short branches at a crossing in one diagram are translates
of the corresponding branches in the other diagram. Interpolate before
applying the common chart. Its injectivity on the square suffices to
keep the three branches disjoint away from their root throughout.
-/

open Set
open scoped unitInterval

namespace Db666.R3.Template.Exterior

open D2Plane D2Geometry

noncomputable section

private def shift (d : Bool) (z : I) : ℝ := if d then (z : ℝ)/8 else -(z : ℝ)/8

private theorem step_bounds (b : Bool) (i j : Strand) (d : Bool) (z : I) :
    (time b i j : ℝ) + shift d z ∈ Icc (1/4 : ℝ) (3/4) := by
  obtain ⟨l,r⟩ := abs_le.mp (meetX_bound b i j)
  have hi := unitInterval.le_one z
  have lo := unitInterval.nonneg z
  cases d <;> simp only [time,shift,Bool.false_eq_true,↓reduceIte,mem_Icc] <;>
    constructor <;> linarith

def step (b : Bool) (i j : Strand) (d : Bool) (z : I) : I :=
  ⟨(time b i j : ℝ) + shift d z, by
    have h := step_bounds b i j d z
    rw [mem_Icc] at h
    constructor <;> linarith⟩

theorem step_zero (b : Bool) (i j : Strand) (d : Bool) : step b i j d 0 = time b i j := by
  apply Subtype.ext
  cases d <;> simp [step,shift]

theorem step_continuous (b : Bool) (i j : Strand) (d : Bool) : Continuous (step b i j d) := by
  unfold step
  refine Continuous.subtype_mk (continuous_const.add ?_) _
  cases d
  · exact continuous_subtype_val.neg.div_const _
  · exact continuous_subtype_val.div_const _

theorem step_direction (b : Bool) (i j : Strand) (d : Bool) (z : I) :
    if d then time b i j ≤ step b i j d z else step b i j d z ≤ time b i j := by
  cases d
  · change (time b i j : ℝ) + -(z : ℝ)/8 ≤ (time b i j : ℝ)
    linarith [unitInterval.nonneg z]
  · change (time b i j : ℝ) ≤ (time b i j : ℝ) + (z : ℝ)/8
    linarith [unitInterval.nonneg z]

private theorem step_start {b d : Bool} {i j : Strand} {z : I}
    (eq : step b i j d z = time b i j) : z = 0 := by
  have e := congrArg Subtype.val eq
  apply Subtype.ext
  cases d <;> simp only [step, shift, Bool.false_eq_true, ↓reduceIte] at e <;>
    change (z : ℝ) = 0 <;> linarith

private def root (b : Bool) (i j : Strand) := strand b i (time b i j)

private def short (b : Bool) (i j : Strand) (d : Bool) (z : I) :=
  strand b i (step b i j d z)

private theorem short_zero (b : Bool) (i j : Strand) (d : Bool) : short b i j d 0 = root b i j := by
  rw [short,step_zero,root]

private theorem root_symm (b : Bool) {i j : Strand} (ne : i ≠ j) :
    root b i j = root b j i :=
  (crossing_iff b ne _ _).mpr ⟨rfl,time_symm b j i⟩

private theorem arm_eq (b : Bool) (i j : Strand) (d : Bool) (z : I) :
    short b i j d z = root b i j + shift d z • velocity i := by
  have mem : step b i j d z ∈ Icc center.1 center.2 := step_bounds b i j d z
  rw [short,center_affine b i (Ioo_subset_Icc_self (time_center b i j)) mem,root]
  simp only [step,add_sub_cancel_left]

private def slide (b : Bool) (i j : Strand) (d : Bool) (s z : I) : Plane :=
  AffineMap.lineMap (short b i j d z) (short (!b) i j d z) (s : ℝ)

private theorem slide_mem (b : Bool) (i j : Strand) (d : Bool) (s z : I) :
    slide b i j d s z ∈ Metric.closedBall (0 : Plane) 4 :=
  (convex_closedBall (0 : Plane) 4).lineMap_mem (strand_mem b i (step b i j d z)) (strand_mem (!b) i (step (!b) i j d z)) s.2

private theorem slide_eq (b : Bool) (i j : Strand) (d : Bool) (s z : I) :
    slide b i j d s z = (s : ℝ) • (root (!b) i j - root b i j) + short b i j d z := by
  rw [slide,AffineMap.lineMap_apply_module',arm_eq b,arm_eq (!b),add_sub_add_right_eq_sub]

variable {J : Plane → Plane} (E : Exterior J)

private def move (b : Bool) (i j : Strand) (d : Bool) (s z : I) : Plane :=
  J (slide b i j d s z)

include E in
private theorem move_cont (b : Bool) (i j : Strand) (d : Bool) :
    Continuous (Function.uncurry (move (J := J) b i j d)) := by
  have ca : Continuous (short b i j d) := (strand_continuous b i).comp (step_continuous b i j d)
  have cb : Continuous (short (!b) i j d) :=
    (strand_continuous (!b) i).comp (step_continuous (!b) i j d)
  refine E.chart.comp_continuous (f := Function.uncurry (slide b i j d)) ?_ ?_
  · change Continuous (fun x : I × I => slide b i j d x.1 x.2)
    simp only [slide,AffineMap.lineMap_apply_module']
    exact (continuous_fst.subtype_val.smul ((cb.comp continuous_snd).sub
      (ca.comp continuous_snd))).add (ca.comp continuous_snd)
  · exact fun z => slide_mem b i j d z.1 z.2

include E in
private theorem move_cross (b : Bool) {i j : Strand} (ne : i ≠ j) (d e : Bool) (s : I) :
    Fork (move (J := J) b i j d s) (move (J := J) b j i e s) := by
  constructor
  · simp only [move,slide_eq,short_zero, root_symm b ne,root_symm (!b) ne]
  intro u v h
  have eq := E.embedding (slide_mem b i j d s u) (slide_mem b j i e s v) h
  rw [slide_eq,slide_eq,root_symm b ne,root_symm (!b) ne,add_right_inj] at eq
  obtain ⟨l,r⟩ := (crossing_iff b ne _ _).mp eq
  exact ⟨step_start l,step_start (r.trans (time_symm b i j))⟩

include E in
private theorem move_opposite (b : Bool) (i j : Strand) (d : Bool) (s : I) :
    Fork (move (J := J) b i j (!d) s) (move (J := J) b i j d s) := by
  constructor
  · simp only [move,slide_eq,short,step_zero]
  intro u v h
  have eq := E.embedding (slide_mem b i j (!d) s u) (slide_mem b i j d s v) h
  rw [slide_eq,slide_eq,add_right_inj] at eq
  have e := congrArg Subtype.val (strand_injective b i eq)
  have hu := unitInterval.nonneg u
  have hv := unitInterval.nonneg v
  cases d <;> simp only [step,shift,Bool.not_true,Bool.not_false,Bool.false_eq_true,
    ↓reduceIte] at e <;> constructor <;> apply Subtype.ext <;>
    change (_ : ℝ) = (0 : ℝ) <;> linarith

include E in
private theorem moving (b : Bool) {i j : Strand} (ne : i ≠ j) (d e : Bool) (s : I) :
    Tripod (move (J := J) b i j d s) (move (J := J) b j i e s) (move (J := J) b i j (!d) s) :=
  ⟨(move_cont E b i j d).uncurry_left s,(move_cont E b j i e).uncurry_left s,
    (move_cont E b i j (!d)).uncurry_left s,move_cross E b ne d e s,
    move_cross E b ne.symm e (!d) s, move_opposite E b i j d s⟩

def ray (J : Plane → Plane) (b : Bool) (i j : Strand) (d : Bool) (z : I) :=
  J (strand b i (step b i j d z))

private theorem first (b : Bool) (i j : Strand) (d : Bool) :
    move (J := J) b i j d 0 = ray J b i j d := by
  funext z
  exact congrArg J (AffineMap.lineMap_apply_zero (k := ℝ) _ _)

private theorem last (b : Bool) (i j : Strand) (d : Bool) :
    move (J := J) b i j d 1 = ray J (!b) i j d := by
  funext z
  exact congrArg J (AffineMap.lineMap_apply_one (k := ℝ) _ _)

include E in
theorem ray_tripod (b : Bool) {i j : Strand} (ne : i ≠ j) (d e : Bool) :
    Tripod (ray J b i j d) (ray J b j i e) (ray J b i j (!d)) := by
  rw [← first, ← first, ← first]
  exact moving E b ne d e 0

theorem ray_turn (b : Bool) {i j : Strand} (ne : i ≠ j) (d e : Bool) :
    (E.ray_tripod b ne d e).turn = (E.ray_tripod (!b) ne d e).turn := by
  have h := Tripod.turn_invariant (move_cont E b i j d) (move_cont E b j i e)
    (move_cont E b i j (!d)) (moving E b ne d e)
  exact (Tripod.turn_congr (moving E b ne d e 0) (E.ray_tripod b ne d e)
    (first ..) (first ..) (first ..)).symm.trans (h.trans (Tripod.turn_congr
    (moving E b ne d e 1) (E.ray_tripod (!b) ne d e) (last ..) (last ..) (last ..)))

end
end Db666.R3.Template.Exterior

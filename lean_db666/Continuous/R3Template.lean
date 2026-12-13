import D2Frames
import D2Polyline

/-!
# A planar Reidemeister III replacement

Inside the square of radius four, two diagonals cross at the origin.
The third strand follows the horizontal axis near the two sides and
has height −1 or +1 in the central strip. All three crossings occur
strictly inside that strip, where every strand has constant velocity.
The common collars at both ends allow gluing with unchanged germs.
-/

open Set (Icc Ioo)
open Filter Topology
open scoped unitInterval

namespace Db666.R3.Template

open D2Plane D2Geometry

noncomputable section

inductive Strand
  | up
  | down
  | middle
  deriving DecidableEq, Repr

open Strand

def phase (b : Bool) : ℝ := if b then 1 else -1

def abscissa (t : I) : ℝ := 8 * (t : ℝ) - 4

def roof (x : ℝ) : ℝ := min 1 (max 0 (3 - |x|))

def height (b : Bool) (i : Strand) (x : ℝ) : ℝ :=
  match i with
  | up => x
  | down => -x
  | middle => phase b * roof x

def strand (b : Bool) (i : Strand) (t : I) : Plane :=
  (abscissa t, height b i (abscissa t))

def port (q : Strand × Bool) : Plane :=
  strand false q.1 (if q.2 then 1 else 0)

/-- Crossing abscissas, with a harmless zero on the diagonal. -/
def meetX (b : Bool) (i j : Strand) : ℝ :=
  match i, j with
  | up, middle | middle, up => phase b
  | down, middle | middle, down => -phase b
  | _, _ => 0

theorem meetX_bound (b : Bool) (i j : Strand) : |meetX b i j| ≤ 1 := by
  cases i <;> cases j <;> cases b <;> norm_num [meetX, phase]

def time (b : Bool) (i j : Strand) : I :=
  ⟨(meetX b i j + 4) / 8, by
    obtain ⟨lo, hi⟩ := abs_le.mp (meetX_bound b i j)
    constructor <;> linarith⟩

def velocity (i : Strand) : Plane :=
  (8, match i with | up => 8 | down => -8 | middle => 0)

theorem abscissa_strict : StrictMono abscissa := by
  intro s t lt
  exact sub_lt_sub_right (mul_lt_mul_of_pos_left (show (s : ℝ) < t from lt)
    (show (0 : ℝ) < 8 by norm_num)) _

theorem abscissa_time (b : Bool) (i j : Strand) :
    abscissa (time b i j) = meetX b i j := by
  simp only [abscissa, time]
  ring

theorem time_symm (b : Bool) (i j : Strand) : time b i j = time b j i := by
  apply abscissa_strict.injective
  rw [abscissa_time, abscissa_time]
  cases i <;> cases j <;> rfl

theorem time_interior (b : Bool) (i j : Strand) : time b i j ∈ Ioo (0 : I) 1 := by
  obtain ⟨lo, hi⟩ := abs_le.mp (meetX_bound b i j)
  constructor <;> rw [← abscissa_strict.lt_iff_lt, abscissa_time] <;>
    norm_num [abscissa] <;> linarith

theorem strand_continuous (b : Bool) (i : Strand) : Continuous (strand b i) := by
  have cx : Continuous abscissa := (continuous_const.mul continuous_subtype_val).sub continuous_const
  have cr : Continuous (roof ∘ abscissa) :=
    continuous_const.min (continuous_const.max (continuous_const.sub cx.abs))
  refine cx.prodMk ?_
  cases i
  · exact cx
  · exact cx.neg
  · exact continuous_const.mul cr

theorem strand_injective (b : Bool) (i : Strand) : Function.Injective (strand b i) :=
  fun _ _ eq => abscissa_strict.injective (congrArg Prod.fst eq)

private theorem roof_bounds (x : ℝ) : 0 ≤ roof x ∧ roof x ≤ 1 :=
  ⟨le_min zero_le_one (le_max_left ..), min_le_left ..⟩

theorem central {x : ℝ} (h : |x| ≤ 2) : roof x = 1 :=
  min_eq_left (le_max_of_le_right (by linarith))

theorem collar {x : ℝ} (h : 3 ≤ |x|) : roof x = 0 := by
  rw [roof, max_eq_left (sub_nonpos.mpr h), min_eq_right zero_le_one]

theorem fixed (b : Bool) (i : Strand) {t : I} (h : 3 ≤ |abscissa t|) :
    strand b i t = strand (!b) i t := by
  cases i <;> simp [strand, height, collar h]

theorem endpoints (b : Bool) (i : Strand) (right : Bool) :
    strand b i (if right then 1 else 0) = port (i,right) := by
  cases b
  · rfl
  · exact fixed true i (by cases right <;> norm_num [abscissa])

theorem port_injective : Function.Injective port := by
  rintro ⟨i,a⟩ ⟨j,b⟩
  cases i <;> cases j <;> cases a <;> cases b <;>
    norm_num [port, strand, abscissa, height, roof, phase]

theorem port_boundary (q : Strand × Bool) : ‖port q‖ = 4 := by
  rcases q with ⟨i,b⟩
  cases i <;> cases b <;>
    norm_num [port, strand, abscissa, height, roof, phase, Prod.norm_def, Real.norm_eq_abs]

theorem strand_interior (b : Bool) (i : Strand) {t : I} (h : t ∈ Ioo (0 : I) 1) :
    ‖strand b i t‖ < 4 := by
  have x : |abscissa t| < 4 := by
    have lo : (0 : ℝ) < t := h.1
    have hi : (t : ℝ) < 1 := h.2
    rw [abscissa, abs_lt]
    constructor <;> linarith
  rw [strand, Prod.norm_def, max_lt_iff, Real.norm_eq_abs, Real.norm_eq_abs]
  refine ⟨x, ?_⟩
  cases i
  · exact x
  · simpa only [height, abs_neg] using x
  · have bd := roof_bounds (abscissa t)
    cases b <;> simp only [height, phase, Bool.false_eq_true, ↓reduceIte, neg_mul, one_mul,
      abs_neg, abs_of_nonneg bd.1] <;> linarith

private theorem roof_eq {x s : ℝ} (hs : |s| = 1) : x = s * roof x ↔ x = s := by
  constructor
  · intro eq
    have small : |x| ≤ 2 := by
      have bd := roof_bounds x
      calc
        |x| = |s * roof x| := congrArg abs eq
        _ = roof x := by rw [abs_mul, hs, one_mul, abs_of_nonneg bd.1]
        _ ≤ 2 := by linarith
    simpa only [central small, mul_one] using eq
  · rintro rfl
    rw [central (show |x| ≤ 2 by rw [hs]; norm_num), mul_one]

private theorem height_eq (b : Bool) {i j : Strand} (ne : i ≠ j) (x : ℝ) :
    height b i x = height b j x ↔ x = meetX b i j := by
  have pos : |phase b| = 1 := by cases b <;> norm_num [phase]
  have neg : |-(phase b)| = 1 := by rw [abs_neg, pos]
  have inv : -x = phase b * roof x ↔ x = -phase b := by
    rw [neg_eq_iff_eq_neg, ← neg_mul]
    exact roof_eq neg
  cases i <;> cases j <;> try exact (ne rfl).elim
  · change x = -x ↔ x = 0
    constructor <;> intro h <;> linarith
  · exact roof_eq pos
  · change -x = x ↔ x = 0
    constructor <;> intro h <;> linarith
  · exact inv
  · exact eq_comm.trans (roof_eq pos)
  · exact eq_comm.trans inv

/-- The only point shared by two strands is at the same explicit
parameter on both, so there are no additional tangencies. -/
theorem crossing_iff (b : Bool) {i j : Strand} (ne : i ≠ j) (s t : I) :
    strand b i s = strand b j t ↔ s = time b i j ∧ t = time b i j := by
  have same (x : I) : strand b i x = strand b j x ↔ x = time b i j := by
    rw [strand, strand, Prod.mk.injEq, and_iff_right rfl, height_eq b ne,
      ← abscissa_time b i j, abscissa_strict.injective.eq_iff]
  constructor
  · intro e
    have equal : s = t := abscissa_strict.injective (congrArg Prod.fst e)
    subst t
    exact ⟨(same s).mp e,(same s).mp e⟩
  · rintro ⟨rfl,rfl⟩
    exact (same _).mpr rfl

theorem time_ne (b : Bool) {i j k : Strand} (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) :
    time b i j ≠ time b i k := by
  rw [ne_eq, ← abscissa_strict.injective.eq_iff, abscissa_time, abscissa_time]
  cases i <;> cases j <;> cases k <;> cases b <;> norm_num [meetX, phase] at *

theorem no_triple (b : Bool) {i j k : Strand} (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k)
    {s t u : I} (first : strand b i s = strand b j t) :
    strand b i s ≠ strand b k u :=
  fun second => time_ne b ij ik jk (((crossing_iff b ij s t).mp first).1.symm.trans
    ((crossing_iff b ik s u).mp second).1)

theorem meetX_flip (b : Bool) (i j : Strand) : meetX (!b) i j = -meetX b i j := by
  cases i <;> cases j <;> cases b <;> norm_num [meetX, phase]

theorem order_flip (b : Bool) (i j k : Strand) :
    time (!b) i j < time (!b) i k ↔ time b i k < time b i j := by
  rw [← abscissa_strict.lt_iff_lt, ← abscissa_strict.lt_iff_lt (a := time b i k)]
  simp only [abscissa_time, meetX_flip, neg_lt_neg_iff]

theorem order_negated (b : Bool) {i j k : Strand} (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) :
    decide (time (!b) i j < time (!b) i k) = !decide (time b i j < time b i k) := by
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_eq, order_flip, Bool.not_eq_true', decide_eq_false_iff_not, not_lt]
  exact ⟨le_of_lt, fun h => h.lt_of_ne (time_ne b ij ik jk).symm⟩

theorem transverse {i j : Strand} (ne : i ≠ j) : det (velocity i) (velocity j) ≠ 0 := by
  cases i <;> cases j <;> norm_num [velocity, det] at *

theorem central_affine (b : Bool) (i : Strand) {t z : I}
    (ht : |abscissa t| ≤ 2) (hz : |abscissa z| ≤ 2) :
    strand b i z = strand b i t + ((z : ℝ) - t) • velocity i := by
  cases i <;> apply Prod.ext <;>
    simp [strand, height, central ht, central hz, velocity] <;> unfold abscissa <;> ring

theorem crossing_germ (b : Bool) (i j : Strand) :
    ∀ᶠ z in 𝓝 (time b i j),
      strand b i z = strand b i (time b i j) + ((z : ℝ) - time b i j) • velocity i := by
  have cx : Continuous abscissa := (continuous_const.mul continuous_subtype_val).sub continuous_const
  have hi : |abscissa (time b i j)| < 2 := by
    rw [abscissa_time]
    linarith [meetX_bound b i j]
  filter_upwards [cx.abs.continuousAt.eventually (gt_mem_nhds hi)] with z hz
  exact central_affine b i hi.le (le_of_lt hz)

/-! All six paths use the same subdivision. The middle block is a
witness for both crossings on every strand in both configurations. -/

private def a : I := ⟨1/8, by constructor <;> norm_num⟩
private def l : I := ⟨1/4, by constructor <;> norm_num⟩
private def r : I := ⟨3/4, by constructor <;> norm_num⟩
private def d : I := ⟨7/8, by constructor <;> norm_num⟩

def center : I × I := (l, r)

def blocks : Finset (I × I) := {(0,a), (a,l), center, (r,d), (d,1)}

theorem center_mem : center ∈ blocks := by simp [blocks]

theorem time_center (b : Bool) (i j : Strand) :
    time b i j ∈ Ioo center.1 center.2 := by
  have bounds := abs_le.mp (meetX_bound b i j)
  change (1 : ℝ) / 4 < (meetX b i j + 4) / 8 ∧ (meetX b i j + 4) / 8 < 3 / 4
  constructor <;> linarith

theorem center_affine (b : Bool) (i : Strand) {t z : I}
    (ht : t ∈ Icc center.1 center.2) (hz : z ∈ Icc center.1 center.2) :
    strand b i z = strand b i t + ((z : ℝ) - t) • velocity i := by
  have bd (x : I) (hx : x ∈ Icc center.1 center.2) : |abscissa x| ≤ 2 := by
    change (1 : ℝ)/4 ≤ x ∧ (x : ℝ) ≤ 3/4 at hx
    rw [abscissa, abs_le]
    constructor <;> linarith
  exact central_affine b i (bd t ht) (bd z hz)

private theorem linear (b : Bool) (i : Strand) {x y : I} (p v : ℝ)
    (line : ∀ t ∈ Icc x y, roof (abscissa t) = p + (t : ℝ) * v) :
    LinearOn (strand b i) x y := by
  cases i
  · refine ⟨(-4,-4),(8,8),fun t _ => ?_⟩
    simp only [strand,height,abscissa,Prod.mk.injEq]
    constructor <;> ring
  · refine ⟨(-4,4),(8,-8),fun t _ => ?_⟩
    simp only [strand,height,abscissa,Prod.mk.injEq]
    constructor <;> ring
  · refine ⟨(-4, phase b * p),(8, phase b * v),fun t ht => ?_⟩
    simp only [strand,height,line t ht,Prod.mk.injEq]
    unfold abscissa
    constructor <;> ring

theorem strand_linear (b : Bool) (i : Strand) (u : I × I) (hu : u ∈ blocks) :
    LinearOn (strand b i) u.1 u.2 := by
  simp only [blocks, Finset.mem_insert, Finset.mem_singleton] at hu
  rcases hu with rfl | rfl | rfl | rfl | rfl
  · apply linear b i 0 0
    intro t ht
    have small : (t : ℝ) ≤ 1/8 := ht.2
    rw [collar (by unfold abscissa; linarith [neg_le_abs (8 * (t : ℝ) - 4)])]
    ring
  · apply linear b i (-1) 8
    intro t ht
    change (1 : ℝ)/8 ≤ t ∧ (t : ℝ) ≤ 1/4 at ht
    rw [roof, abscissa, abs_of_nonpos (by linarith), max_eq_right (by linarith),
      min_eq_right (by linarith)]
    ring
  · apply linear b i 1 0
    intro t ht
    change (1 : ℝ)/4 ≤ t ∧ (t : ℝ) ≤ 3/4 at ht
    rw [central (by rw [abscissa, abs_le]; constructor <;> linarith)]
    ring
  · apply linear b i 7 (-8)
    intro t ht
    change (3 : ℝ)/4 ≤ t ∧ (t : ℝ) ≤ 7/8 at ht
    rw [roof, abscissa, abs_of_nonneg (by linarith), max_eq_right (by linarith),
      min_eq_right (by linarith)]
    ring
  · apply linear b i 0 0
    intro t ht
    have big : (7 : ℝ)/8 ≤ t := ht.1
    rw [collar (by unfold abscissa; linarith [le_abs_self (8 * (t : ℝ) - 4)])]
    ring

def poly (b : Bool) (i : Strand) : Polyline (strand b i) where
  blocks := blocks
  linear := strand_linear b i
  cover := by
    intro t
    rcases le_total t a with h | ha
    · exact ⟨(0,a),by simp [blocks],unitInterval.nonneg',h⟩
    rcases le_total t l with h | hl
    · exact ⟨(a,l),by simp [blocks],ha,h⟩
    rcases le_total t r with h | hr
    · exact ⟨center,center_mem,hl,h⟩
    rcases le_total t d with h | hd
    · exact ⟨(r,d),by simp [blocks],hr,h⟩
    exact ⟨(d,1),by simp [blocks],hd,unitInterval.le_one'⟩

def span (b : Bool) (i : Strand) : Plane := strand b i center.2 - strand b i center.1

theorem span_eq (b : Bool) (i : Strand) : span b i = (1/2 : ℝ) • velocity i := by
  have le : center.1 ≤ center.2 := ((time_center b i i).1.trans (time_center b i i).2).le
  have diff : (center.2 : ℝ) - center.1 = 1/2 := by
    change (3 : ℝ)/4 - 1/4 = _
    norm_num
  rw [span, center_affine b i (t := center.1) ⟨le_rfl,le⟩ ⟨le,le_rfl⟩,
    add_sub_cancel_left, diff]

theorem span_det (b : Bool) (i j : Strand) :
    det (span b i) (span b j) = (1/4 : ℝ) * det (velocity i) (velocity j) := by
  rw [span_eq, span_eq]
  simp [det]
  ring

theorem span_transverse (b : Bool) {i j : Strand} (ne : i ≠ j) :
    det (span b i) (span b j) ≠ 0 := by
  rw [span_det]
  exact mul_ne_zero (by norm_num) (transverse ne)

theorem sign_fixed (b : Bool) (i j : Strand) :
    decide (0 < det (span (!b) i) (span (!b) j)) =
      decide (0 < det (span b i) (span b j)) := by
  simp only [span_det]

theorem fixed_near_port (b : Bool) (i : Strand) (right : Bool) :
    strand b i =ᶠ[𝓝 (if right then (1 : I) else 0)] strand (!b) i := by
  have cx : Continuous abscissa := (continuous_const.mul continuous_subtype_val).sub continuous_const
  have h : 3 < |abscissa (if right then 1 else 0)| := by
    cases right <;> norm_num [abscissa]
  filter_upwards [cx.abs.continuousAt.eventually (lt_mem_nhds h)] with t ht
  exact fixed b i (le_of_lt ht)

theorem intersection (b : Bool) {i j : Strand} (ne : i ≠ j) :
    Set.range (strand b i) ∩ Set.range (strand b j) = {strand b i (time b i j)} := by
  ext x
  constructor
  · rintro ⟨⟨s,rfl⟩,⟨t,hit⟩⟩
    exact congrArg (strand b i) (((crossing_iff b ne s t).mp hit.symm).1)
  · rintro rfl
    exact ⟨Set.mem_range_self _,_,((crossing_iff b ne _ _).mpr ⟨rfl,rfl⟩).symm⟩

/-- A certificate for a pair of local diagrams. Each field refers only
to the input paths, their common ports, block, velocities and crossing
times. In particular the signs use actual displacements of that block. -/
structure Replacement (f : Bool → Strand → I → Plane) (ports : Strand × Bool → Plane)
    (τ : Bool → Strand → Strand → I) (v : Strand → Plane) (C : I × I) : Prop where
  distinctPorts : Function.Injective ports
  boundary : ∀ q, ‖ports q‖ = 4
  ends : ∀ b i side, f b i (if side then 1 else 0) = ports (i,side)
  germs : ∀ b i (side : Bool), f b i =ᶠ[𝓝 (if side then 1 else 0)] f (!b) i
  continuous : ∀ b i, Continuous (f b i)
  simple : ∀ b i, Function.Injective (f b i)
  inside : ∀ b i, ∀ t ∈ Ioo (0 : I) 1, ‖f b i t‖ < 4
  polygonal : ∀ b i, ∃ D : Polyline (f b i), C ∈ D.blocks
  openBlock : ∀ b i j, τ b i j ∈ Ioo C.1 C.2
  symmetric : ∀ b i j, τ b i j = τ b j i
  unique : ∀ b i j, i ≠ j → ∀ s t, f b i s = f b j t ↔ s = τ b i j ∧ t = τ b i j
  noTriple : ∀ b i j k, i ≠ j → i ≠ k → j ≠ k → ∀ s t u,
    f b i s = f b j t → f b i s ≠ f b k u
  opposite : ∀ b i j k, i ≠ j → i ≠ k → j ≠ k →
    decide (τ (!b) i j < τ (!b) i k) = !decide (τ b i j < τ b i k)
  affine : ∀ b i, ∀ t ∈ Icc C.1 C.2, ∀ z ∈ Icc C.1 C.2,
    f b i z = f b i t + ((z : ℝ) - t) • v i
  transverse : ∀ i j, i ≠ j → det (v i) (v j) ≠ 0
  determinant : ∀ b i j,
    det (f b i C.2 - f b i C.1) (f b j C.2 - f b j C.1) = 1/4 * det (v i) (v j)

theorem replacement : Replacement strand port time velocity center where
  distinctPorts := port_injective
  boundary := port_boundary
  ends := endpoints
  germs := fixed_near_port
  continuous := strand_continuous
  simple := strand_injective
  inside b i _ ht := strand_interior b i ht
  polygonal b i := ⟨poly b i,center_mem⟩
  openBlock := time_center
  symmetric := time_symm
  unique b _ _ ij := crossing_iff b ij
  noTriple b _ _ _ ij ik jk _ _ _ eq := no_triple b ij ik jk eq
  opposite b _ _ _ ij ik jk := order_negated b ij ik jk
  affine b i _ ht _ hz := center_affine b i ht hz
  transverse _ _ ne := transverse ne
  determinant := span_det

end
end Db666.R3.Template

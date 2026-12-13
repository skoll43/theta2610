import D2Word

/-!
# Straightening a polygonal graph by a finite word

The affine move subtracts the initial line. Each hinge then subtracts
one change of slope, keeping all horizontal coordinates fixed. For
strictly increasing vertex abscissas, the list of hinges can be computed
from consecutive secant slopes. The resulting word straightens each
closed segment with its original interpolation parameter.
-/

open Set

namespace Db666.D2Geometry

open D2Plane

noncomputable section

/-- Each pair in `jumps` records an abscissa and the change in slope there. -/
structure HingeGraph where
  offset : ℝ
  slope : ℝ
  jumps : List (ℝ × ℝ)

namespace HingeGraph

def ramps (js : List (ℝ × ℝ)) (x : ℝ) : ℝ :=
  (js.map fun j => j.2 * max 0 (x - j.1)).sum

theorem ramps_cons (j : ℝ × ℝ) (js : List (ℝ × ℝ)) (x : ℝ) :
    ramps (j :: js) x = j.2 * max 0 (x - j.1) + ramps js x := by
  simp only [ramps, List.map_cons, List.sum_cons]

def height (H : HingeGraph) (x : ℝ) : ℝ :=
  H.offset + H.slope * x + ramps H.jumps x

theorem continuous_height (H : HingeGraph) : Continuous H.height := by
  have h : Continuous (ramps H.jumps) := by
    induction H.jumps with
    | nil => exact continuous_const
    | cons j js ih =>
      have eq : ramps (j :: js) = fun x => j.2 * max 0 (x - j.1) + ramps js x :=
        funext (ramps_cons j js)
      rw [eq]
      fun_prop
  unfold height
  fun_prop

private def hinges (js : List (ℝ × ℝ)) : Word :=
  js.map fun j => Move.hinge j.1 (-j.2)

def word (H : HingeGraph) : Word :=
  Move.affine (PositiveFrame.shear (-H.slope)) (0, -H.offset) :: hinges H.jumps

private theorem eval_hinges (js : List (ℝ × ℝ)) (p : Plane) :
    (hinges js).eval p = (p.1, p.2 - ramps js p.1) := by
  induction js generalizing p with
  | nil => simp [hinges, Word.eval, ramps]
  | cons j js ih =>
    change (hinges js).eval ((Move.hinge j.1 (-j.2)).eval p) = _
    rw [ih, ramps_cons]
    simp only [Move.eval, Prod.mk.injEq, true_and]
    ring

/-- The word is the inverse vertical displacement on the entire plane. -/
theorem eval_word (H : HingeGraph) (p : Plane) :
    H.word.eval p = (p.1, p.2 - H.height p.1) := by
  rw [word, Word.eval, eval_hinges]
  simp [Move.eval, PositiveFrame.shear, PositiveFrame.map, height]
  ring

theorem flatten (H : HingeGraph) (x : ℝ) : H.word.eval (x, H.height x) = (x, 0) := by
  rw [H.eval_word]
  exact Prod.ext rfl (sub_self _)

theorem flatten_sphere (H : HingeGraph) (x : ℝ) :
    H.word.homeo ((x, H.height x) : Plane) = ((x, 0) : Plane) := by
  rw [Word.homeo_coe, H.flatten]

private theorem safe_hinges (js : List (ℝ × ℝ)) (p q : Plane) :
    (hinges js).Safe p q ↔ ∀ j ∈ js, j.1 ∉ Ioo (min p.1 q.1) (max p.1 q.1) := by
  induction js generalizing p q with
  | nil => simp [hinges, Word.Safe]
  | cons j js ih =>
    let M := Move.hinge j.1 (-j.2)
    change M.Safe p q ∧ (hinges js).Safe (M.eval p) (M.eval q) ↔ _
    rw [ih, List.forall_mem_cons]
    refine and_congr ?_ Iff.rfl
    simp only [M, Move.Safe, mem_Ioo, not_and_or, not_lt, le_min_iff, max_le_iff]
    exact or_comm

/-- Knots at either endpoint are allowed. No assumption on the order of
the endpoints, the knot list, or the signs of the jumps is needed. -/
theorem safe_iff (H : HingeGraph) (p q : Plane) :
    H.word.Safe p q ↔ ∀ j ∈ H.jumps, j.1 ∉ Ioo (min p.1 q.1) (max p.1 q.1) := by
  rw [word, Word.Safe, safe_hinges]
  simp [Move.Safe, Move.eval, PositiveFrame.shear, PositiveFrame.map]

private theorem regular_hinges (js : List (ℝ × ℝ)) (p : Plane) :
    (hinges js).Regular p ↔ ∀ j ∈ js, p.1 ≠ j.1 := by
  induction js generalizing p with
  | nil => simp [hinges, Word.Regular]
  | cons j js ih =>
    let M := Move.hinge j.1 (-j.2)
    change M.Regular p ∧ (hinges js).Regular (M.eval p) ↔ _
    rw [ih, List.forall_mem_cons]
    exact Iff.rfl

theorem regular_iff (H : HingeGraph) (p : Plane) :
    H.word.Regular p ↔ ∀ j ∈ H.jumps, p.1 ≠ j.1 := by
  rw [word, Word.Regular, regular_hinges]
  simp [Move.Regular, Move.eval, PositiveFrame.shear, PositiveFrame.map]

/-! ## Computing the slope jumps from vertices -/

def secant (p q : Plane) : ℝ := (q.2 - p.2) / (q.1 - p.1)

private theorem secant_spec {p q : Plane} (hpq : p.1 < q.1) :
    secant p q * (q.1 - p.1) = q.2 - p.2 :=
  div_mul_cancel₀ _ (sub_pos.mpr hpq).ne'

/-- Given the incoming slope at p, compute a jump at each vertex
that has a successor. -/
def changes (s : ℝ) (p : Plane) : List Plane → List (ℝ × ℝ)
  | [] => []
  | q :: tail => (p.1, secant p q - s) :: changes (secant p q) q tail

/-- The first and last segments continue linearly outside the given
abscissas. An empty list gives zero and a singleton gives a constant. -/
def interpolate : List Plane → HingeGraph
  | [] => ⟨0, 0, []⟩
  | [p] => ⟨p.2, 0, []⟩
  | p :: q :: tail =>
    ⟨q.2 - secant p q * q.1, secant p q, changes (secant p q) q tail⟩

private theorem changes_zero {p : Plane} {tail : List Plane}
    (inc : (p :: tail).Pairwise (fun a b => a.1 < b.1)) (s : ℝ) {x : ℝ} (hx : x ≤ p.1) :
    ramps (changes s p tail) x = 0 := by
  induction tail generalizing s p with
  | nil => rfl
  | cons q qs ih =>
    obtain ⟨head, rest⟩ := List.pairwise_cons.mp inc
    have hpq : p.1 < q.1 := head q List.mem_cons_self
    rw [changes, ramps_cons, ih rest _ (hx.trans hpq.le)]
    simp [max_eq_left (sub_nonpos.mpr hx)]

private theorem changes_fit {p r : Plane} {tail : List Plane}
    (inc : (p :: tail).Pairwise (fun a b => a.1 < b.1)) (s : ℝ) (hr : r ∈ p :: tail) :
    p.2 + s * (r.1 - p.1) + ramps (changes s p tail) r.1 = r.2 := by
  induction tail generalizing s p with
  | nil =>
    have eq : r = p := List.mem_singleton.mp hr
    simp [eq, changes, ramps]
  | cons q qs ih =>
    rcases List.mem_cons.mp hr with rfl | hr
    · rw [changes_zero inc s le_rfl]
      simp
    obtain ⟨head, rest⟩ := List.pairwise_cons.mp inc
    have hpq : p.1 < q.1 := head q List.mem_cons_self
    have hpr : p.1 < r.1 := head r hr
    rw [changes, ramps_cons]
    change p.2 + s * (r.1 - p.1) + ((secant p q - s) * max 0 (r.1 - p.1) +
      ramps (changes (secant p q) q qs) r.1) = r.2
    rw [max_eq_right (sub_nonneg.mpr hpr.le)]
    calc
      _ = p.2 + secant p q * (q.1 - p.1) + secant p q * (r.1 - q.1) +
          ramps (changes (secant p q) q qs) r.1 := by ring
      _ = r.2 := by rw [secant_spec hpq, add_sub_cancel, ih rest _ hr]

theorem interpolate_nodes {nodes : List Plane}
    (inc : nodes.Pairwise (fun p q => p.1 < q.1)) {r : Plane} (hr : r ∈ nodes) :
    (interpolate nodes).height r.1 = r.2 := by
  match nodes with
  | [] => simp at hr
  | [p] =>
    have eq : r = p := List.mem_singleton.mp hr
    simp [eq, interpolate, height, ramps]
  | p :: q :: tail =>
    obtain ⟨head, rest⟩ := List.pairwise_cons.mp inc
    have hpq : p.1 < q.1 := head q List.mem_cons_self
    simp only [height, interpolate]
    rcases List.mem_cons.mp hr with rfl | hr
    · rw [changes_zero rest _ hpq.le, add_zero]
      calc
        _ = q.2 - secant r q * (q.1 - r.1) := by ring
        _ = r.2 := by rw [secant_spec hpq, sub_sub_cancel]
    · calc
        _ = q.2 + secant p q * (r.1 - q.1) +
            ramps (changes (secant p q) q tail) r.1 := by ring
        _ = r.2 := changes_fit rest _ hr

private theorem changes_supported {s : ℝ} {p : Plane} {tail : List Plane} {j : ℝ × ℝ}
    (hj : j ∈ changes s p tail) : ∃ r ∈ p :: tail, r.1 = j.1 := by
  induction tail generalizing s p with
  | nil => simp [changes] at hj
  | cons q qs ih =>
    rw [changes, List.mem_cons] at hj
    rcases hj with rfl | hj
    · exact ⟨p, List.mem_cons_self, rfl⟩
    obtain ⟨r, hr, eq⟩ := ih hj
    exact ⟨r, List.mem_cons_of_mem p hr, eq⟩

theorem interpolate_knots {nodes : List Plane} {j : ℝ × ℝ}
    (hj : j ∈ (interpolate nodes).jumps) : ∃ r ∈ nodes, r.1 = j.1 := by
  match nodes with
  | [] => simp [interpolate] at hj
  | [p] => simp [interpolate] at hj
  | p :: q :: tail =>
    simp only [interpolate] at hj
    obtain ⟨r, hr, eq⟩ := changes_supported hj
    exact ⟨r, List.mem_cons_of_mem p hr, eq⟩

theorem interpolate_safe {nodes : List Plane}
    (inc : nodes.Pairwise (fun p q => p.1 < q.1)) :
    nodes.IsChain (interpolate nodes).word.Safe := by
  rw [List.isChain_iff_getElem]
  intro i hi
  have hi' : i < nodes.length := Nat.lt_of_succ_lt hi
  have ord := List.pairwise_iff_getElem.mp inc
  have lt : nodes[i].1 < nodes[i + 1].1 := ord i _ hi' hi (Nat.lt_succ_self _)
  rw [safe_iff, min_eq_left lt.le, max_eq_right lt.le]
  intro j hj inside
  obtain ⟨r, hr, eq⟩ := interpolate_knots hj
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hr
  rw [← eq] at inside
  have h₁ : i < k := by
    rcases lt_trichotomy i k with hit | hit | hit
    · exact hit
    · subst k
      exact (lt_irrefl _ inside.1).elim
    · exact (inside.1.not_gt (ord _ _ hk hi' hit)).elim
  rcases Nat.eq_or_lt_of_le (show i + 1 ≤ k from h₁) with eq | h
  · subst k
    exact lt_irrefl _ inside.2
  · exact inside.2.not_gt (ord _ _ hi hk h)

/-- The same word flattens every point of every consecutive segment.
The horizontal coordinate and the original affine parameter are preserved. -/
theorem interpolate_segments {nodes : List Plane}
    (inc : nodes.Pairwise (fun p q => p.1 < q.1)) :
    nodes.IsChain (fun p q => ∀ t ∈ Icc (0 : ℝ) 1,
      (interpolate nodes).word.eval (blend p q t) = ((blend p q t).1, 0)) := by
  have flat (p : Plane) (hp : p ∈ nodes) : (interpolate nodes).word.eval p = (p.1, 0) := by
    rw [eval_word, interpolate_nodes inc hp, sub_self]
  rw [List.isChain_iff_getElem]
  intro i hi t ht
  have safe := List.isChain_iff_getElem.mp (interpolate_safe inc) i hi
  rw [Word.blend_eval _ safe ht, flat _ (List.getElem_mem (Nat.lt_of_succ_lt hi)),
    flat _ (List.getElem_mem hi)]
  simp [blend]

end HingeGraph
end
end Db666.D2Geometry

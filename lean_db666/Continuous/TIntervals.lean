import R3Sphere
import Db666Verify.TCutVerifyFast

/-!
# The four kinds of T terms on a geometric chart

A spoke is read from the apex to its meeting with the opposite edge.
The opposite side is the open interval between its two corners.
The optional stop is the crossing of the residual edge with another
residual edge. All comparisons are strict.
-/

namespace Db666.ThetaT

open D2Geometry SphereReduction Theta2610Encoder R3

inductive Side where
  | spoke (s r : Edge) (fromTail : Bool)
  | base (r a b : Edge)

def Side.axis : Side → Edge
  | .spoke s _ _ => s
  | .base r _ _ => r

def Side.corners (e : Edge) : Side → Prop
  | .spoke s r _ => Cross s e ∧ Cross s r ∧ e ≠ r
  | .base r a b => Cross r e ∧ Cross r a ∧ Cross r b ∧ a ≠ e ∧ b ≠ e

def Valid (e : Edge) (stop : Option Edge) (s : Side) : Prop :=
  s.corners e ∧ ∀ f, stop = some f → Cross e s.axis ∧ Cross e f ∧ s.axis ≠ f

def term (e : Edge) (stop : Option Edge) (s : Side) : TriTerm :=
  match s with
  | .spoke j r tail =>
    let l := if tail then orderLiteral j e r else orderLiteral j r e
    match stop with
    | none => .lit l
    | some f => .and2 l (orderLiteral e j f)
  | .base r a b =>
    let x := orderLiteral r a e
    let y := orderLiteral r b e
    match stop with
    | none => .xor2 x y
    | some f => .xorAnd x y (orderLiteral e r f)

variable {U : Drawing} (A : Chart U)
noncomputable def time (U : Drawing) (e f : Edge) : ℝ :=
  (Concrete.parameters U).crossingTime e f

def inside (U : Drawing) (e : Edge) : Side → Prop
  | .spoke s r true => time U s e < time U s r
  | .spoke s r false => time U s r < time U s e
  | .base r a b =>
    min (time U r a) (time U r b) < time U r e ∧
      time U r e < max (time U r a) (time U r b)

def meets (U : Drawing) (e : Edge) (stop : Option Edge) (s : Side) : Prop :=
  inside U e s ∧ ∀ f, stop = some f → time U e s.axis < time U e f

theorem literal_iff {e x y : Edge} (hx : Cross e x) (hy : Cross e y) (ne : x ≠ y) :
    (orderLiteral e x y).eval (primaryAssign (read A)) = true ↔
      time U e x < time U e y := by
  rw [orderLiteral_eval _ _ _ _ hx hy ne,chart_order]
  rfl

theorem base_iff {r a b e : Edge} (he : Cross r e) (ha : Cross r a) (hb : Cross r b)
    (nae : a ≠ e) (nbe : b ≠ e) :
    ((orderLiteral r a e).eval (primaryAssign (read A)) ^^
      (orderLiteral r b e).eval (primaryAssign (read A))) = true ↔ inside U e (.base r a b) := by
  have na : time U r a ≠ time U r e :=
    fun eq => nae ((Concrete.parameters U).crossingTime_injective _ _ _ ha he eq)
  have nb : time U r b ≠ time U r e :=
    fun eq => nbe ((Concrete.parameters U).crossingTime_injective _ _ _ hb he eq)
  have bits : ∀ x y : Bool, (x ^^ y) = true ↔
      (x = true ∧ ¬ y = true) ∨ (y = true ∧ ¬ x = true) := by decide
  rw [bits, literal_iff A ha he nae, literal_iff A hb he nbe,inside,min_lt_iff,lt_max_iff]
  grind

theorem term_iff {e : Edge} {stop : Option Edge} {s : Side} (h : Valid e stop s) :
    evalTermTotal (primaryAssign (read A)) (term e stop s) = true ↔ meets U e stop s := by
  obtain ⟨corners,gate⟩ := h
  cases s with
  | spoke j r tail =>
    obtain ⟨he,hr,ne⟩ := corners
    cases stop with
    | none =>
      cases tail <;> simp only [term,evalTermTotal,meets,inside, Bool.false_eq_true,
        ↓reduceIte, reduceCtorEq, false_implies, implies_true, and_true]
      · exact literal_iff A hr he ne.symm
      · exact literal_iff A he hr ne
    | some f =>
      obtain ⟨hj,hf,n⟩ := gate f rfl
      cases tail <;> simp [term,evalTermTotal,meets,inside,Side.axis]
      · rw [literal_iff A hr he ne.symm, literal_iff A (e := e) (x := j) hj hf n]
      · rw [literal_iff A he hr ne, literal_iff A (e := e) (x := j) hj hf n]
  | base r a b =>
    obtain ⟨he,ha,hb,na,nb⟩ := corners
    cases stop with
    | none => simpa [term,evalTermTotal,meets] using base_iff A he ha hb na nb
    | some f =>
      obtain ⟨hr,hf,n⟩ := gate f rfl
      rw [term,evalTermTotal,Bool.and_eq_true,base_iff A he ha hb na nb,
        literal_iff A (e := e) (x := r) hr hf n]
      simp [meets,Side.axis]

open scoped Classical in
noncomputable def count (U : Drawing) (e : Edge) (stop : Option Edge) (sides : List Side) : Nat :=
  (sides.filter fun s => decide (meets U e stop s)).length

private theorem step (n : Nat) :
    decide ((n + 1) % 2 = 1) = !decide (n % 2 = 1) := by
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq,Bool.not_eq_true',decide_eq_false_iff_not]
  omega

theorem row_parity {e : Edge} {stop : Option Edge} {sides : List Side}
    (h : ∀ s ∈ sides, Valid e stop s) :
    evalEdgeTotal (primaryAssign (read A)) (sides.map (term e stop)) =
      decide (count U e stop sides % 2 = 1) := by
  classical
  let eval := fun t => evalTermTotal (primaryAssign (read A)) t
  suffices aux : ∀ b : Bool, (sides.map (term e stop)).foldl (fun x t => x ^^ eval t) b =
      (b ^^ decide (count U e stop sides % 2 = 1)) by
    simpa [evalEdgeTotal,eval] using aux false
  induction sides with
  | nil => simp [count]
  | cons s ss ih =>
    intro b
    have ev : eval (term e stop s) = decide (meets U e stop s) :=
      Bool.eq_iff_iff.mpr ((term_iff A (h s List.mem_cons_self)).trans (iff_of_eq decide_eq_true_eq.symm))
    rw [List.map_cons,List.foldl_cons,ih (fun t ht => h t (List.mem_cons_of_mem s ht)),ev]
    by_cases yes : meets U e stop s
    · have inc : count U e stop (s :: ss) = count U e stop ss + 1 := by
        simp [count,yes]
      rw [inc,step]
      simp [yes]
    · have same : count U e stop (s :: ss) = count U e stop ss := by
        simp only [count,List.filter_cons,decide_eq_true_eq,ite_eq_right yes]
      rw [same]
      simp [yes]

/-- A geometric certificate for a row, expressed without SAT evaluation.
The same color function must work for all rows of the triangle. -/
def Row (U : Drawing) (color : Nat → Bool) (edge : TriEdge) : Prop :=
  ∃ (e : Edge) (stop : Option Edge) (sides : List Side),
    edge.terms = sides.map (term e stop) ∧ (∀ s ∈ sides, Valid e stop s) ∧
    (color edge.u ^^ color edge.v) = decide (count U e stop sides % 2 = 1)

theorem color_rows {tri : TriGraph} {color : Nat → Bool}
    (h : ∀ edge ∈ tri, Row U color edge) :
    SatisfiesTri (primaryAssign (read A)) tri := by
  refine ⟨color,fun edge he => ?_⟩
  obtain ⟨e,stop,sides,eq,valid,colors⟩ := h edge he
  rw [eq,row_parity A valid,colors]

end Db666.ThetaT

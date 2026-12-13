import SymDrawing
import SymCross
import SymTurns
import SymPole

/-!
# A geometric involution on the readings of an oriented drawing

Pole exchange reverses the parameter on all three paths. A reflection
then restores the pole convention. The sign formula is for ordered
pairs, before sorting a pair into the encoder's canonical order.
-/

open scoped unitInterval

namespace Db666.ThetaSym

open D2Geometry D2Plane SphereReduction Theta2610Encoder R3

variable {U V : Drawing} {A : Chart U} {B : Chart V} {e f g k : Edge}

private theorem rotate {x y z : I → Plane} (a : Tripod x y z) : Tripod y z x :=
  ⟨a.second,a.third,a.first,a.gh,a.hf,a.fg⟩

theorem sign_reverse (h : Cross e f) (h' : Cross g k)
    (pe : ∀ s, B.path e s = A.path g (unitInterval.symm s))
    (pf : ∀ s, B.path f s = A.path k (unitInterval.symm s)) :
    (read B).sgn e f = (read A).sgn g k := by
  have r := (theta2610SimpleGraph.mustCross_symm f e).trans h
  have r' := (theta2610SimpleGraph.mustCross_symm k g).trans h'
  have a := A.crossing_tripod (Concrete.exactArcs U) g k h' false 0 2 3
    (by decide) (by decide)
  have b := B.crossing_tripod (Concrete.exactArcs V) e f h false 0 1 2
    (by decide) (by decide)
  have eq : b.turn = a.turn :=
    (b.same_initial (rotate a) (cross_shared h h' pe pf true)
      (cross_shared r r' pf pe true) (cross_shared h h' pe pf false)).trans
      (a.rotate_turn (rotate a))
  have eq_zero (x y : Bool) : x = y ↔ (x = false ↔ y = false) := by
    cases x <;> cases y <;> decide
  rw [eq_zero,sign_iff B h,sign_opposite A h']
  exact iff_of_eq (congrArg (fun v : ℝ => 0 < v) eq)

noncomputable def partner (A : Chart U) : Chart (swapDrawing U) :=
  (swapChart A).reflect

theorem partner_oriented (pole : Oriented A) : Oriented (partner A) := by
  have poles := (A.k13_of_first (Concrete.exactArcs U) (Concrete.alternating A) pole).1
  exact pole_reverse (A := A) (B := swapChart A) (swap_path A 0)
    (swap_path A 2) (swap_path A 8) poles.2

theorem partner_sign (A : Chart U) (h : Cross e f) :
    (read (partner A)).sgn e f = !((read A).sgn (revE e) (revE f)) := by
  exact (sign_reflect (swapChart A) h).trans
    (congrArg Bool.not (sign_reverse (B := swapChart A) (A := A) h (rev_cross h)
      (swap_path A e) (swap_path A f)))

theorem partner_time (A : Chart U) (h : Cross e f) :
    unitInterval.symm ((Concrete.parameters (swapDrawing U)).crossingParameter e f h) =
      (Concrete.parameters U).crossingParameter (revE e) (revE f) (rev_cross h) :=
  cross_time (A := A) (B := swapChart A) h (rev_cross h) (swap_path A e) (swap_path A f)

theorem partner_order (A : Chart U) (hf : Cross e f) (hg : Cross e g) :
    (read (partner A)).crossOrder e f g =
      (read A).crossOrder (revE e) (revE g) (revE f) := by
  let p := Concrete.parameters U
  let q := Concrete.parameters (swapDrawing U)
  rw [Bool.eq_iff_iff,chart_order,chart_order,q.crossingTime_eq_parameter _ _ hf,
    q.crossingTime_eq_parameter _ _ hg,p.crossingTime_eq_parameter _ _ (rev_cross hg),
    p.crossingTime_eq_parameter _ _ (rev_cross hf),← partner_time A hg,← partner_time A hf]
  exact unitInterval.symm_lt_symm.symm

theorem partner_twice (A : Chart U) : Matches (read (partner (partner A))) (read A) := by
  constructor
  · intro e f h
    rw [partner_sign _ h,partner_sign _ (rev_cross h),revE_revE,revE_revE,Bool.not_not]
  · intro e f g hf hg _
    rw [partner_order _ hf hg,partner_order _ (rev_cross hg) (rev_cross hf),
      revE_revE,revE_revE,revE_revE]

end Db666.ThetaSym

import TShape

/-!
# The simple closed curve of a T shape

Starting at the common vertex, follow the first spoke to its crossing,
traverse the opposite side between the crossings, and return along the
second spoke. Uniqueness of contact applies both at the common vertex
and at the transverse corners.
-/

open Set
open scoped unitInterval

namespace Db666.ThetaT

open D2Geometry SphereReduction Theta2610Encoder R3 D2Plane

variable {U : Drawing} (A : Chart U)

private theorem only_joint {e f : Edge} {s t u v : I} (ne : e ≠ f)
    (st : s ≠ t) (uv : u ≠ v) (join : A.path e t = A.path f u)
    (x y : I) (eq : (A.path e ∘ chordTime s t) x = (A.path f ∘ chordTime u v) y) :
    x = 1 ∧ y = 0 := by
  have time := (Concrete.parameters U).kTime_iff (Concrete.exactArcs U) ne
  have atEnd := (time t).mp ⟨u,A.path_eq.mp join.symm⟩
  have same := ((time (chordTime s t x)).mp
    ⟨chordTime u v y,A.path_eq.mp eq.symm⟩).trans atEnd.symm
  have other := (A.injective f) (eq.symm.trans ((congrArg (A.path e) same).trans join))
  exact ⟨chordTime_injective st (same.trans (chordTime_one s t).symm),
         chordTime_injective uv (other.trans (chordTime_zero u v).symm)⟩

private theorem shape_loop {e f g : Edge} {s t u v w z : I}
    (ef : e ≠ f) (fg : f ≠ g) (ge : g ≠ e) (st : s ≠ t) (uv : u ≠ v) (wz : w ≠ z)
    (j : A.path e t = A.path f u) (k : A.path f v = A.path g w)
    (l : A.path g z = A.path e s) :
    ∃ γ : ℝ → Plane, Continuous γ ∧ Function.Periodic γ 1 ∧ InjOn γ (Ico 0 1) ∧
      range γ = A.path e '' uIcc s t ∪ A.path f '' uIcc u v ∪ A.path g '' uIcc w z := by
  obtain ⟨γ,ct,per,inj,img⟩ := triangle_loop
    (A.path e ∘ chordTime s t) (A.path f ∘ chordTime u v) (A.path g ∘ chordTime w z)
    ((A.continuous e).comp (chordTime_continuous ..))
    ((A.continuous f).comp (chordTime_continuous ..))
    ((A.continuous g).comp (chordTime_continuous ..))
    ((A.injective e).comp (chordTime_injective st))
    ((A.injective f).comp (chordTime_injective uv))
    ((A.injective g).comp (chordTime_injective wz))
    (by simpa only [Function.comp_apply,chordTime_zero,chordTime_one] using j)
    (by simpa only [Function.comp_apply,chordTime_zero,chordTime_one] using k)
    (by simpa only [Function.comp_apply,chordTime_zero,chordTime_one] using l)
    (only_joint A ef st uv j) (only_joint A fg uv wz k) (only_joint A ge wz st l)
  exact ⟨γ,ct,per,inj,by simpa only [range_comp,chordTime_range] using img⟩

private theorem spoke_nontrivial (u : Fin 17) {e r : Edge} (h : Cross e r) :
    terminalTime theta2610SimpleGraph u e ≠ param U e r := by
  rw [param_eq U h]
  rcases terminalTime_end theta2610SimpleGraph u e with a | b
  · rw [a]
    exact ((Concrete.parameters U).crossingParameter_ne_zero e r h).symm
  · rw [b]
    exact ((Concrete.parameters U).crossingParameter_ne_one e r h).symm

private theorem param_join {e f : Edge} (h : Cross e f) :
    A.path e (param U e f) = A.path f (param U f e) := by
  rw [param_eq U h,param_eq U ((theta2610SimpleGraph.mustCross_symm f e).trans h)]
  exact A.crossing_center h

private theorem spoke_piece (u : Fin 17) (e r : Edge) :
    (spoke u e r).piece A = A.path e '' uIcc (terminalTime theta2610SimpleGraph u e)
      (param U e r) := by
  simp only [Side.piece, spoke, Side.axis, Side.start, Side.finish, decide_eq_true_eq]
  rfl

theorem outline_jordan {t : Shape} (ht : t.Good) :
    ∃ γ : ℝ → Plane, Continuous γ ∧ Function.Periodic γ 1 ∧ InjOn γ (Ico 0 1) ∧
      range γ = t.outline A := by
  obtain ⟨ab,au,bu,ar,br⟩ := ht
  have ne {e f : Edge} (h : Cross e f) : e ≠ f := by
    rintro rfl
    exact Bool.false_ne_true ((theta2610SimpleGraph.mustCross_irrefl e).symm.trans h)
  have base : param U t.r t.a ≠ param U t.r t.b := by
    have ra := (theta2610SimpleGraph.mustCross_symm t.r t.a).trans ar
    have rb := (theta2610SimpleGraph.mustCross_symm t.r t.b).trans br
    rw [param_eq U ra, param_eq U rb]
    exact mt ((Concrete.parameters U).crossingParameter_injective t.r t.a t.b ra rb) ab.ne
  have apex : A.path t.b (terminalTime theta2610SimpleGraph t.u t.b) =
      A.path t.a (terminalTime theta2610SimpleGraph t.u t.a) :=
    A.path_eq.mpr ((terminal_pos (Concrete.parameters U) bu).trans (terminal_pos (Concrete.parameters U) au).symm)
  obtain ⟨γ,ct,per,inj,img⟩ := shape_loop A (ne ar) (ne br).symm ab.ne'
    (spoke_nontrivial (U := U) t.u ar) base (spoke_nontrivial (U := U) t.u br).symm
    (param_join A ar) (param_join A br).symm apex
  refine ⟨γ,ct,per,inj,?_⟩
  rw [img, uIcc_comm (param U t.b t.r), ← spoke_piece, ← spoke_piece]
  ext x
  simp only [Shape.outline, Shape.sides, List.mem_cons, List.not_mem_nil, or_false,
    mem_ofPred_eq, mem_union]
  simp only [or_and_right, exists_or, exists_eq_left]
  change _ ↔ _ ∨ _ ∨ x ∈ A.path t.r '' uIcc (param U t.r t.a) (param U t.r t.b)
  tauto

end Db666.ThetaT

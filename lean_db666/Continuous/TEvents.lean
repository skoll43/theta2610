import TShape

/-!
# Crossing times strictly between a source and a target

All rows that start at the apex of the triangle must use the same
initial germ on their residual edge. We choose its parameter before
every crossing on that edge, independently of the target of the row.
-/

open Set
open scoped unitInterval

namespace Db666.ThetaT

open D2Geometry SphereReduction Theta2610Encoder R3

variable {U : Drawing} {t : Shape} {e f g : Edge} {s : Side} {stop : Option Edge}

theorem param_interior (U : Drawing) (h : Cross e f) : param U e f ∈ Ioo (0 : I) 1 := by
  rw [param_eq U h]
  exact (Concrete.parameters U).crossingParameter_interior _ _ h

theorem param_inj (he : Cross e f) (hg : Cross e g)
    (eq : param U e f = param U e g) : f = g := by
  rw [param_eq U he,param_eq U hg] at eq
  exact (Concrete.parameters U).crossingParameter_injective _ _ _ he hg eq

theorem param_real (U : Drawing) (h : Cross e f) : (param U e f : ℝ) = time U e f := by
  rw [param_eq U h]
  exact ((Concrete.parameters U).crossingTime_eq_parameter _ _ h).symm

private theorem before_all (U : Drawing) (e : Edge) (fs : List Edge) :
    ∃ i : I, i ∈ Ioo (0 : I) 1 ∧ ∀ f ∈ fs, Cross e f → i < param U e f := by
  induction fs with
  | nil =>
    obtain ⟨x,h,k⟩ := exists_between (show (0 : I) < 1 from zero_lt_one)
    exact ⟨x,⟨h,k⟩,by simp⟩
  | cons f fs ih =>
    obtain ⟨x,hx,h⟩ := ih
    by_cases hc : Cross e f
    · obtain ⟨y,hy,k⟩ := exists_between (lt_min hx.1 (param_interior U hc).1)
      obtain ⟨yx,yf⟩ := lt_min_iff.mp k
      refine ⟨y,⟨hy,yx.trans hx.2⟩,?_⟩
      intro g mem hg
      rcases List.mem_cons.mp mem with rfl|m
      · exact yf
      · exact yx.trans (h g m hg)
    · refine ⟨x,hx,?_⟩
      intro g mem hg
      rcases List.mem_cons.mp mem with rfl|m
      · contradiction
      · exact h g m hg

noncomputable def early (U : Drawing) (e : Edge) : I :=
  (before_all U e (List.finRange 18)).choose

theorem early_spec (U : Drawing) (e : Edge) :
    early U e ∈ Ioo (0 : I) 1 ∧ ∀ f, Cross e f → early U e < param U e f :=
  let ex := (before_all U e (List.finRange 18)).choose_spec
  ⟨ex.1,fun f => ex.2 f (List.mem_finRange f)⟩

noncomputable def sourceTime (U : Drawing) (t : Shape) (e : Edge) : I :=
  if (theta2610Endpoints e).1 = t.u then early U e else 0

theorem source_before (U : Drawing) (t : Shape) (h : Cross e f) :
    sourceTime U t e < param U e f := by
  unfold sourceTime
  split
  · exact (early_spec U e).2 f h
  · exact (param_interior U h).1

theorem source_lt_stop (U : Drawing) (h : t.Target e stop) :
    sourceTime U t e < stopTime U e stop := by
  cases stop with
  | some f => exact source_before U t h.2
  | none =>
    simp only [stopTime,sourceTime]
    split
    · exact (early_spec U e).1.2
    · exact zero_lt_one

theorem axes_distinct (ht : t.Good) : (t.sides.map Side.axis).Nodup := by
  have ne {a b : Edge} (h : Cross a b) : a ≠ b := by
    rintro rfl
    exact Bool.false_ne_true ((theta2610SimpleGraph.mustCross_irrefl _).symm.trans h)
  change [t.a,t.b,t.r].Nodup
  simp [ht.1.ne,ne ht.2.2.2.1,ne ht.2.2.2.2]

theorem axis_outside (he : t.Outside e) (hs : s ∈ t.sides) : s.axis ≠ e := by
  simp only [Shape.sides,List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl|rfl|rfl
  · exact he.1.symm
  · exact he.2.1.symm
  · exact he.2.2.symm

theorem used_cross (hs : s ∈ t.used e) : Cross e s.axis := (List.mem_filter.mp hs).2

theorem used_valid (ht : t.Good) (he : t.Outside e) (endpt : t.Target e stop)
    (hs : s ∈ t.used e) : Valid e stop s := by
  have mem := (List.mem_filter.mp hs).1
  have h := used_cross hs
  have rev := (theta2610SimpleGraph.mustCross_symm s.axis e).trans h
  refine ⟨?_,?_⟩
  · simp only [Shape.sides,List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl
    · exact ⟨rev,ht.2.2.2.1,he.2.2⟩
    · exact ⟨rev,ht.2.2.2.2,he.2.2⟩
    · exact ⟨rev,(theta2610SimpleGraph.mustCross_symm _ _).trans ht.2.2.2.1,
        (theta2610SimpleGraph.mustCross_symm _ _).trans ht.2.2.2.2,he.1.symm,he.2.1.symm⟩
  · rintro f rfl
    exact ⟨h,endpt.2,axis_outside endpt.1 mem⟩

theorem before_target (U : Drawing) (hs : s ∈ t.used e) (endpt : t.Target e stop) :
    (∀ f, stop = some f → time U e s.axis < time U e f) ↔
      param U e s.axis < stopTime U e stop := by
  cases stop with
  | none => simp [stopTime,(param_interior U (used_cross hs)).2]
  | some f =>
    simp only [Option.some.injEq,forall_eq',stopTime]
    rw [← param_real U (used_cross hs),← param_real U endpt.2]
    rfl

open scoped Classical in
noncomputable def events (U : Drawing) (t : Shape) (e : Edge) (stop : Option Edge) : List I :=
  (((t.used e).filter fun s => decide (meets U e stop s)).map Side.axis).map (param U e)

theorem events_length (U : Drawing) (t : Shape) (e : Edge) (stop : Option Edge) :
    (events U t e stop).length = count U e stop (t.used e) := by
  simp only [events,count,List.length_map]

theorem event_iff {x : I} (endpt : t.Target e stop) :
    x ∈ events U t e stop ↔ ∃ s ∈ t.used e, inside U e s ∧ x = param U e s.axis ∧
      x < stopTime U e stop := by
  unfold events
  rw [List.map_map]
  simp only [List.mem_map,Function.comp_apply,List.mem_filter,decide_eq_true_eq]
  constructor
  · rintro ⟨s,⟨hs,hi,pre⟩,rfl⟩
    exact ⟨s,hs,hi,rfl,(before_target U hs endpt).mp pre⟩
  · rintro ⟨s,hs,hi,rfl,lt⟩
    exact ⟨s,⟨hs,hi,(before_target U hs endpt).mpr lt⟩,rfl⟩

theorem events_nodup (U : Drawing) (ht : t.Good) (e : Edge) (stop : Option Edge) :
    (events U t e stop).Nodup := by
  classical
  let xs := (t.used e).filter fun s => decide (meets U e stop s)
  have sub : xs.Sublist t.sides := List.filter_sublist.trans List.filter_sublist
  have hc {f : Edge} (h : f ∈ xs.map Side.axis) : Cross e f := by
    obtain ⟨s,hs,rfl⟩ := List.mem_map.mp h
    exact used_cross (List.mem_filter.mp hs).1
  exact ((axes_distinct ht).sublist (sub.map Side.axis)).map_on
    fun _ hf _ hg => param_inj (hc hf) (hc hg)

end Db666.ThetaT

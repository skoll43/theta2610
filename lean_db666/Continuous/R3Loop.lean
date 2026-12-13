import D2SimplePath
import Mathlib.Topology.Instances.AddCircle.Real

/-!
# Three embedded arcs give a simple closed curve

Concatenate the first two arcs and then the third. At the last join
the only possible repeated value is at the identified endpoints. The
half-open parameter interval therefore gives one representative for each
point, and the closed path descends to the unit circle.
-/

open Set
open scoped unitInterval

namespace Db666.R3

variable {X : Type} [TopologicalSpace X]

private theorem trans_inj {x y z : X} (f : Path x y) (g : Path y z)
    (fi : Function.Injective f) (gi : Function.Injective g) (s : Set I)
    (meet : ∀ u v, f u = g v → v = 0 ∨ (v = 1 ∧ 1 ∉ s)) :
    InjOn (f.trans g) s := by
  have apart (t : I) (ht : t ∈ s) (later : ¬(t : ℝ) ≤ 1/2)
      (u v : I) (hv : (v : ℝ) = 2 * t - 1) (eq : f u = g v) : False := by
    rcases meet u v eq with rfl | ⟨rfl, missing⟩
    · change (0 : ℝ) = 2 * t - 1 at hv
      linarith
    · change (1 : ℝ) = 2 * t - 1 at hv
      have one : t = 1 := Subtype.ext (show (t : ℝ) = 1 by linarith)
      exact missing (one ▸ ht)
  intro a ha b hb eq
  rw [Path.trans_apply,Path.trans_apply] at eq
  split_ifs at eq
  · have same := congrArg Subtype.val (fi eq)
    dsimp only at same
    exact Subtype.ext (by linarith)
  · exact (apart b hb (by assumption) _ _ rfl eq).elim
  · exact (apart a ha (by assumption) _ _ rfl eq.symm).elim
  · have same := congrArg Subtype.val (gi eq)
    dsimp only at same
    exact Subtype.ext (by linarith)

private theorem circle_repr (x : UnitAddCircle) :
    ∃ t ∈ Ico (0 : ℝ) 1, (t : UnitAddCircle) = x := by
  have cover := AddCircle.coe_image_Ico_eq (1 : ℝ) 0
  rw [zero_add] at cover
  exact (show x ∈ ((↑) : ℝ → UnitAddCircle) '' Ico 0 1 by rw [cover]; exact mem_univ _)

theorem path_circle {x : X} (w : Path x x) (simple : InjOn w (Ico 0 1)) :
    ∃ c : UnitAddCircle → X, Continuous c ∧ Function.Injective c ∧ range c = range w := by
  let c : UnitAddCircle → X := AddCircle.liftIco (1 : ℝ) 0 w.extend
  have agree {t : ℝ} (h : t ∈ Ico (0 : ℝ) 1) :
      c (t : UnitAddCircle) = w ⟨t,Ico_subset_Icc_self h⟩ :=
    (AddCircle.liftIco_zero_coe_apply h).trans (w.extend_apply _)
  refine ⟨c, AddCircle.liftIco_zero_continuous (w.extend_zero.trans w.extend_one.symm)
    w.continuous_extend.continuousOn, ?_, ?_⟩
  · intro a b eq
    obtain ⟨s,hs,rfl⟩ := circle_repr a
    obtain ⟨t,ht,rfl⟩ := circle_repr b
    rw [agree hs,agree ht] at eq
    have same : s = t := congrArg Subtype.val (simple (show (⟨s,Ico_subset_Icc_self hs⟩ : I)
      ∈ Ico 0 1 from ⟨hs.1,hs.2⟩) ⟨ht.1,ht.2⟩ eq)
    rw [same]
  · ext p
    constructor
    · rintro ⟨a,rfl⟩
      obtain ⟨s,hs,rfl⟩ := circle_repr a
      exact ⟨_,(agree hs).symm⟩
    · rintro ⟨t,rfl⟩
      rcases t.2.2.eq_or_lt with one | lt
      · have endpt : t = 1 := Subtype.ext one
        rw [endpt,w.target]
        exact ⟨((0 : ℝ) : UnitAddCircle), (agree ⟨le_rfl,zero_lt_one⟩).trans w.source⟩
      · exact ⟨((t : ℝ) : UnitAddCircle), agree ⟨t.2.1, lt⟩⟩

section Triangle

variable (f g h : I → X) (cf : Continuous f) (cg : Continuous g) (ch : Continuous h)
    (fi : Function.Injective f) (gi : Function.Injective g) (hi : Function.Injective h)
    (fg : f 1 = g 0) (gh : g 1 = h 0) (hf : h 1 = f 0)
    (onlyFG : ∀ u v, f u = g v → u = 1 ∧ v = 0)
    (onlyGH : ∀ u v, g u = h v → u = 1 ∧ v = 0)
    (onlyHF : ∀ u v, h u = f v → u = 1 ∧ v = 0)
include cf cg ch fi gi hi fg gh hf onlyFG onlyGH onlyHF

theorem triangle_path :
    ∃ w : Path (f 0) (f 0), InjOn w (Ico 0 1) ∧ range w = range f ∪ range g ∪ range h := by
  let F : Path (f 0) (g 0) := ⟨⟨f,cf⟩,rfl,fg⟩
  let G : Path (g 0) (h 0) := ⟨⟨g,cg⟩,rfl,gh⟩
  let H : Path (h 0) (f 0) := ⟨⟨h,ch⟩,rfl,hf⟩
  have inj : Function.Injective (F.trans G) := injOn_univ.mp (trans_inj F G fi gi univ
    fun u v eq => .inl (onlyFG u v eq).2)
  refine ⟨(F.trans G).trans H, trans_inj _ _ inj hi _ ?_, ?_⟩
  · intro u v eq
    have mem : h v ∈ range (F.trans G) := ⟨u,eq⟩
    rw [Path.trans_range] at mem
    rcases mem with ⟨t,ft⟩ | ⟨t,gt⟩
    · exact .inr ⟨(onlyHF v t ft.symm).1, fun bad => lt_irrefl _ bad.2⟩
    · exact .inl (onlyGH t v gt).2
  · rw [Path.trans_range,Path.trans_range]
    rfl

theorem triangle_circle :
    ∃ c : UnitAddCircle → X, Continuous c ∧ Function.Injective c ∧
      range c = range f ∪ range g ∪ range h := by
  obtain ⟨w, simple, cover⟩ := triangle_path f g h cf cg ch fi gi hi fg gh hf onlyFG onlyGH onlyHF
  obtain ⟨c,ct,inj,eq⟩ := path_circle w simple
  exact ⟨c,ct,inj,eq.trans cover⟩

theorem triangle_loop :
    ∃ γ : ℝ → X, Continuous γ ∧ Function.Periodic γ 1 ∧ InjOn γ (Ico 0 1) ∧
      range γ = range f ∪ range g ∪ range h := by
  obtain ⟨c,ct,inj,cover⟩ := triangle_circle f g h cf cg ch fi gi hi fg gh hf onlyFG onlyGH onlyHF
  let wrap := ((↑) : ℝ → UnitAddCircle)
  have onto : Function.Surjective wrap := QuotientAddGroup.mk_surjective
  have once : InjOn wrap (Ico 0 1) := by
    simpa only [zero_add] using AddCircle.injOn_coe_Ico (1 : ℝ) 0
  exact ⟨c ∘ wrap, ct.comp (AddCircle.continuous_mk' _),
    fun t => congrArg c (AddCircle.coe_add_period (1 : ℝ) t),
    fun _ hx _ hy eq => once hx hy (inj eq), (onto.range_comp c).trans cover⟩

theorem triangle_homeomorph [T2Space X] :
    Nonempty (UnitAddCircle ≃ₜ ↥(range f ∪ range g ∪ range h)) := by
  obtain ⟨c,ct,inj,cover⟩ := triangle_circle f g h cf cg ch fi gi hi fg gh hf onlyFG onlyGH onlyHF
  rw [← cover]
  have continuous : Continuous (Equiv.ofInjective c inj) :=
    ct.subtype_mk fun a => mem_range_self a
  exact ⟨continuous.homeoOfEquivCompactToT2⟩

end Triangle

end Db666.R3

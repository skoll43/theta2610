import D2RetimedTurn
import D2CrossingArms

/-!
# Two branches on the same crossed edge

Pull both branches back to edge parameters. Their common start separates
the two ranges by the intermediate value theorem. Each initial image thus
lies on the corresponding half-gap of the marked system.
-/

open Set Filter Topology
open scoped unitInterval

namespace Db666.D2Geometry.PlaneFamily

open D2Plane ContinuousCrossingOrder

private theorem opposite_sides {a b : I → I} {t : I}
    (ca : Continuous a) (cb : Continuous b) (at₀ : a 0 = t) (bt₀ : b 0 = t)
    (only : ∀ x y, a x = b y → x = 0 ∧ y = 0) :
    ((∀ x, t ≤ a x) ∧ (∀ y, b y ≤ t)) ∨ ((∀ x, a x ≤ t) ∧ (∀ y, t ≤ b y)) := by
  have shared (x y z : I) (ha : z ∈ uIcc t (a x)) (hb : z ∈ uIcc t (b y)) : z = t := by
    rw [← at₀] at ha
    rw [← bt₀] at hb
    obtain ⟨u, _, hu⟩ := intermediate_value_uIcc ca.continuousOn ha
    obtain ⟨v, _, hv⟩ := intermediate_value_uIcc cb.continuousOn hb
    obtain ⟨rfl, _⟩ := only u v (hu.trans hv.symm)
    exact hu.symm.trans at₀
  have below (x y : I) : a x ≤ t ∨ b y ≤ t := by
    by_contra! both
    have lt := lt_min both.1 both.2
    exact lt.ne' (shared x y _ (mem_uIcc.mpr (.inl ⟨lt.le, min_le_left _ _⟩))
      (mem_uIcc.mpr (.inl ⟨lt.le, min_le_right _ _⟩)))
  have above (x y : I) : t ≤ a x ∨ t ≤ b y := by
    by_contra! both
    have lt := max_lt both.1 both.2
    exact lt.ne (shared x y _ (mem_uIcc.mpr (.inr ⟨le_max_left _ _, lt.le⟩))
      (mem_uIcc.mpr (.inr ⟨le_max_right _ _, lt.le⟩)))
  have na : a 1 ≠ t := fun eq => one_ne_zero (only 1 0 (eq.trans bt₀.symm)).1
  have nb : b 1 ≠ t := fun eq => one_ne_zero (only 0 1 (at₀.trans eq.symm)).2
  rcases lt_or_gt_of_ne na with left | right
  · have hi (y : I) := (above 1 y).resolve_left left.not_ge
    exact .inr ⟨fun x => (below x 1).resolve_right ((hi 1).lt_of_ne nb.symm).not_ge, hi⟩
  · have lo (y : I) := (below 1 y).resolve_left right.not_ge
    exact .inl ⟨fun x => (above x 1).resolve_right ((lo 1).lt_of_ne nb).not_ge, lo⟩

variable {S : S2JordanSchoenfliesModel} {G : SimpleGraphFin}
variable [TopologicalSpace S.Point] {T : TopologicalS2Thrackle S G}
variable {P : ParameterizedEdges T}
variable (A : PlaneFamily P)

private theorem pull_back (e : Fin G.numEdges) {f : I → Plane}
    (cf : Continuous f) (sub : range f ⊆ range (A.path e)) :
    ∃ a : I → I, Continuous a ∧ ∀ x, A.path e (a x) = f x := by
  choose a eq using fun x => sub (mem_range_self x)
  refine ⟨a, ?_, eq⟩
  apply ((A.continuous e).isClosedEmbedding (A.injective e)).isEmbedding.continuous_iff.mpr
  exact cf.congr (fun x => (eq x).symm)

private theorem shared_arm (h : ExactArcs T) (e d : Fin G.numEdges)
    (hc : G.mustCross e d = true) (out : Bool) {f : I → Plane} {a : I → I}
    (ca : Continuous a) (eq : ∀ x, A.path e (a x) = f x)
    (zero : a 0 = P.crossingParameter e d hc)
    (dir : ∀ x, if out then a 0 ≤ a x else a x ≤ a 0) :
    SharedStart f ((A.crossingArm h e d hc out).path A.path) := by
  let i := A.crossingArm h e d hc out
  obtain ⟨edge, start, side, _⟩ := A.crossingArm_spec h e d hc out
  have root : i.time 0 = a 0 := i.time_zero.trans (start.trans zero.symm)
  have tip : if out then i.time 0 < i.time 1 else i.time 1 < i.time 0 := by
    have inner := i.time_open (t := 1) one_ne_zero
    change i.side = !out at side
    rw [i.time_zero, ArcSystem.Arm.start, side]
    cases out
    · exact inner.2
    · exact inner.1
  have near : ∀ᶠ x in 𝓝 (0 : I), a x ∈ uIcc (i.time 0) (i.time 1) := by
    rw [root] at tip ⊢
    split at tip
    · rename_i b
      filter_upwards [(ca.tendsto 0).eventually_lt_const tip] with x hx
      exact mem_uIcc.mpr (.inl ⟨by simpa only [ite_eq_left b] using dir x, hx.le⟩)
    · rename_i b
      filter_upwards [(ca.tendsto 0).eventually_const_lt tip] with x hx
      exact mem_uIcc.mpr (.inr ⟨hx.le, by simpa only [ite_eq_right b] using dir x⟩)
  change SharedStart f (i.path A.path)
  change i.gap.e = e at edge
  refine ⟨?_, (A.injective i.gap.e).comp i.time_injective, ?_⟩
  · rw [ArcSystem.Arm.path, edge, root, eq]
  filter_upwards [near] with x hx
  obtain ⟨u, _, hu⟩ := intermediate_value_uIcc i.time_continuous.continuousOn hx
  exact ⟨u, by rw [ArcSystem.Arm.path, edge, hu, eq]⟩

theorem axis_pair (h : ExactArcs T) (e d : Fin G.numEdges) (hc : G.mustCross e d = true)
    {f g : I → Plane} (cf : Continuous f) (cg : Continuous g) (fork : Fork f g)
    (root : f 0 = A.path e (P.crossingParameter e d hc))
    (sf : range f ⊆ range (A.path e)) (sg : range g ⊆ range (A.path e)) :
    ∃ b : Bool, SharedStart f ((A.crossingArm h e d hc b).path A.path) ∧
      SharedStart g ((A.crossingArm h e d hc (!b)).path A.path) := by
  obtain ⟨a, ca, ea⟩ := A.pull_back e cf sf
  obtain ⟨b, cb, eb⟩ := A.pull_back e cg sg
  have at₀ := A.injective e ((ea 0).trans root)
  have bt₀ := A.injective e ((eb 0).trans (fork.1.symm.trans root))
  have only (x y : I) (eq : a x = b y) : x = 0 ∧ y = 0 :=
    fork.2 x y (by rw [← ea, ← eb, eq])
  have af := fun out => A.shared_arm h e d hc out ca ea at₀
  have bg := fun out => A.shared_arm h e d hc out cb eb bt₀
  rcases opposite_sides ca cb at₀ bt₀ only with ⟨right, left⟩ | ⟨left, right⟩
  · rw [← at₀] at right
    rw [← bt₀] at left
    exact ⟨true, af true right, bg false left⟩
  · rw [← at₀] at left
    rw [← bt₀] at right
    exact ⟨false, af false left, bg true right⟩

end Db666.D2Geometry.PlaneFamily

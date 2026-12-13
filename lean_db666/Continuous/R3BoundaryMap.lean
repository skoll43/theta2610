import R3Loop

/-!
# Prescribing a map between two three-sided boundaries

The common parameter on each side prescribes the entire map, including
at the three vertices. Use compactness to descend these prescriptions
from the disjoint union of three intervals to the given boundaries.
-/

open Set
open scoped unitInterval

namespace Db666.R3

structure ThreeSides (X : Type) [TopologicalSpace X] where
  f : I → X
  g : I → X
  h : I → X
  cf : Continuous f
  cg : Continuous g
  ch : Continuous h
  fi : Function.Injective f
  gi : Function.Injective g
  hi : Function.Injective h
  fg : f 1 = g 0
  gh : g 1 = h 0
  hf : h 1 = f 0
  onlyFG : ∀ u v, f u = g v → u = 1 ∧ v = 0
  onlyGH : ∀ u v, g u = h v → u = 1 ∧ v = 0
  onlyHF : ∀ u v, h u = f v → u = 1 ∧ v = 0

namespace ThreeSides

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (T : ThreeSides X)
    (S : ThreeSides Y)

abbrev carrier : Set X := range T.f ∪ range T.g ∪ range T.h

theorem mem_f (u : I) : T.f u ∈ T.carrier := .inl (.inl (mem_range_self _))
theorem mem_g (u : I) : T.g u ∈ T.carrier := .inl (.inr (mem_range_self _))
theorem mem_h (u : I) : T.h u ∈ T.carrier := .inr (mem_range_self _)

theorem circle [T2Space X] : Nonempty (UnitAddCircle ≃ₜ ↥T.carrier) :=
  triangle_homeomorph T.f T.g T.h T.cf T.cg T.ch T.fi T.gi T.hi T.fg T.gh T.hf
    T.onlyFG T.onlyGH T.onlyHF

private def trace : I ⊕ I ⊕ I → ↥T.carrier :=
  Sum.elim (fun u => ⟨T.f u, T.mem_f u⟩)
    (Sum.elim (fun u => ⟨T.g u, T.mem_g u⟩) (fun u => ⟨T.h u, T.mem_h u⟩))

private theorem trace_continuous : Continuous T.trace :=
  (T.cf.subtype_mk T.mem_f).sumElim
    ((T.cg.subtype_mk T.mem_g).sumElim (T.ch.subtype_mk T.mem_h))

private theorem trace_onto : Function.Surjective T.trace := by
  rintro ⟨_, (⟨u,rfl⟩ | ⟨u,rfl⟩) | ⟨u,rfl⟩⟩
  · exact ⟨.inl u,rfl⟩
  · exact ⟨.inr (.inl u),rfl⟩
  · exact ⟨.inr (.inr u),rfl⟩

/-- The only identifications in the parameter space are the three
pairs of endpoints, independently of the chosen boundary. -/
private theorem trace_equal {a b : I ⊕ I ⊕ I} (eq : T.trace a = T.trace b) :
    S.trace a = S.trace b := by
  have same := congrArg Subtype.val eq
  apply Subtype.ext
  rcases a with u | u | u <;> rcases b with v | v | v
  · exact congrArg S.f (T.fi same)
  · obtain ⟨rfl,rfl⟩ := T.onlyFG u v same
    exact S.fg
  · obtain ⟨rfl,rfl⟩ := T.onlyHF v u same.symm
    exact S.hf.symm
  · obtain ⟨rfl,rfl⟩ := T.onlyFG v u same.symm
    exact S.fg.symm
  · exact congrArg S.g (T.gi same)
  · obtain ⟨rfl,rfl⟩ := T.onlyGH u v same
    exact S.gh
  · obtain ⟨rfl,rfl⟩ := T.onlyHF u v same
    exact S.hf
  · obtain ⟨rfl,rfl⟩ := T.onlyGH v u same.symm
    exact S.gh.symm
  · exact congrArg S.h (T.hi same)

private theorem descend [T2Space X] :
    ∃ F : ↥T.carrier → ↥S.carrier, Continuous F ∧ ∀ a, F (T.trace a) = S.trace a := by
  obtain ⟨pick, rep⟩ := T.trace_onto.hasRightInverse
  have eq (a) : S.trace (pick (T.trace a)) = S.trace a := T.trace_equal S (rep _)
  refine ⟨S.trace ∘ pick, ?_, eq⟩
  have quotientMap := T.trace_continuous.isClosedMap.isQuotientMap T.trace_continuous T.trace_onto
  exact quotientMap.continuous_iff.mpr (S.trace_continuous.congr fun a => (eq a).symm)

/-- The correspondence preserves each side with its given parameter. -/
theorem matching [T2Space X] [T2Space Y] :
    ∃ e : ↥T.carrier ≃ₜ ↥S.carrier,
      (∀ u, (e ⟨T.f u, T.mem_f u⟩).val = S.f u) ∧
      (∀ u, (e ⟨T.g u, T.mem_g u⟩).val = S.g u) ∧
      (∀ u, (e ⟨T.h u, T.mem_h u⟩).val = S.h u) := by
  obtain ⟨F, cF, hf⟩ := T.descend S
  obtain ⟨G, cG, hg⟩ := S.descend T
  have left : Function.LeftInverse G F := by
    intro x
    obtain ⟨a,rfl⟩ := T.trace_onto x
    rw [hf, hg]
  have right : Function.RightInverse G F := by
    intro y
    obtain ⟨a,rfl⟩ := S.trace_onto y
    rw [hg, hf]
  exact ⟨⟨⟨F,G,left,right⟩,cF,cG⟩, fun u => congrArg Subtype.val (hf (.inl u)),
    fun u => congrArg Subtype.val (hf (.inr (.inl u))),
    fun u => congrArg Subtype.val (hf (.inr (.inr u)))⟩

end ThreeSides

end Db666.R3

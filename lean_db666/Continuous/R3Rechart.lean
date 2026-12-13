import R3Replacement

/-!
# Reading the same sphere drawing in another chart

Changing the chart leaves the edge parameters and their marked mesh
unchanged. Transport a half-gap on this mesh and compare it with the
half-gap chosen in the second chart. Equality of turns is needed only
for tripods supported on the given drawing.
-/

open Set
open scoped unitInterval

namespace Db666.R3

open D2Geometry D2Plane SphereReduction Theta2610Encoder

variable {U : Drawing}

private theorem rechart_crossing (A B : Chart U) (L : Plane → Plane)
    (eq : ∀ e s, B.path e s = L (A.path e s))
    (e f : Edge) (hf : Cross e f) (out : Bool) :
    SharedStart
      (L ∘ (A.crossingArm (Concrete.exactArcs U) e f hf out).path A.path)
      ((B.crossingArm (Concrete.exactArcs U) e f hf out).path B.path) := by
  let ex := Concrete.exactArcs U
  let i := A.crossingArm ex e f hf out
  let j := B.crossingArm ex e f hf out
  let k : (B.system ex).Arm := ⟨⟨i.gap.e, i.gap.a, i.gap.b, i.gap.seq⟩, i.side⟩
  have ma : L ∘ i.path A.path = k.path B.path :=
    funext fun s => (eq i.gap.e (i.time s)).symm
  have a := A.crossingArm_spec ex e f hf out
  have b := B.crossingArm_spec ex e f hf out
  change SharedStart (L ∘ i.path A.path) (j.path B.path)
  rw [ma]
  exact Patch.arm_shared k j (a.2.1.trans b.2.1.symm) (a.2.2.1.trans b.2.2.1.symm)
    (congrArg B.path (a.1.trans b.1.symm)).eventuallyEq

private theorem rechart_terminal (A B : Chart U) (L : Plane → Plane)
    (eq : ∀ e s, B.path e s = L (A.path e s)) (v : Fin 17) (e : Edge) :
    ((B.system (Concrete.exactArcs U)).terminalArm v e).path B.path =
      L ∘ ((A.system (Concrete.exactArcs U)).terminalArm v e).path A.path := by
  funext s
  erw [Function.comp_apply, ArcSystem.Arm.path, ArcSystem.Arm.path,
    ArcSystem.terminalArm_edge, ArcSystem.terminalArm_edge,
    ArcSystem.terminal_time_eq (B.system (Concrete.exactArcs U))
      (A.system (Concrete.exactArcs U)) rfl]
  exact eq e _

theorem rechart_turns (A B : Chart U) (L : Plane → Plane)
    (eq : ∀ e s, B.path e s = L (A.path e s))
    (tr : ∀ {f g h : I → Plane}, (∀ s, f s ∈ drawing A) →
      (∀ s, g s ∈ drawing A) → (∀ s, h s ∈ drawing A) →
      ∀ a : Tripod f g h, ∃ b : Tripod (L ∘ f) (L ∘ g) (L ∘ h), b.turn = a.turn)
    (pole : Oriented A) : Oriented B ∧ Matches (read A) (read B) := by
  let ex := Concrete.exactArcs U
  have on (i : (A.system ex).Arm) (s : I) : i.path (A.system ex).f s ∈ drawing A :=
    mem_iUnion.mpr ⟨i.gap.e, i.time s, rfl⟩
  refine ⟨?_, ?_, fun _ _ _ _ _ _ => rfl⟩
  · obtain ⟨a, pos⟩ := pole
    obtain ⟨b, same⟩ := tr (on _) (on _) (on _) a
    unfold Oriented ArcSystem.PoleTurn
    erw [rechart_terminal A B L eq, rechart_terminal A B L eq, rechart_terminal A B L eq]
    exact ⟨b, pos.trans_eq same.symm⟩
  · intro e f hf
    have rev := (theta2610SimpleGraph.mustCross_symm f e).trans hf
    have a := A.crossing_tripod ex e f hf false 0 1 2 (by decide) (by decide)
    have b := B.crossing_tripod ex e f hf false 0 1 2 (by decide) (by decide)
    obtain ⟨c, same⟩ := tr (on _) (on _) (on _) a
    have turns : a.turn = b.turn := same.symm.trans (c.same_initial b
      (rechart_crossing A B L eq e f hf true) (rechart_crossing A B L eq f e rev true)
      (rechart_crossing A B L eq e f hf false))
    change A.turnSign ex e f = B.turnSign ex e f
    unfold PlaneFamily.turnSign
    rw [dite_eq_left hf, dite_eq_left hf]
    exact Bool.eq_iff_iff.mpr (by rw [decide_eq_true_iff, decide_eq_true_iff, turns])

end Db666.R3

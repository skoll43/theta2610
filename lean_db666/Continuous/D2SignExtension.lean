import D2BankContact
import D2Alternates

/-!
Extend incoming bank signs for a single fixed cut. A contact specifies
the residual edge first and its cut arm second. Reversing this pair
complements the sign. Pairs with no such contact keep their base values.
The chart and signs here may depend on the cut.
-/

namespace Db666.D2Geometry

open D2Incidence ContinuousCrossingOrder D2Orientation

variable {S : S2JordanSchoenfliesModel} {G : SimpleGraphFin}
variable [TopologicalSpace S.Point] {T : TopologicalS2Thrackle S G}
variable {P : ParameterizedEdges T} {c : Cut G}

theorem Straight.extend_signs (A : Straight P c) (exactArcs : ExactArcs T)
    (s : BankContact A → Bool) (base : Fin G.numEdges → Fin G.numEdges → Bool)
    (hb : ∀ e f, G.mustCross e f = true → base e f = !(base f e)) :
    ∃ sign : Fin G.numEdges → Fin G.numEdges → Bool,
      (∀ e f, G.mustCross e f = true → sign e f = !(sign f e)) ∧
      (∀ e f, c.Residual e → c.Residual f → sign e f = base e f) ∧
      ∀ i : BankContact A, along i.forward (sign i.e i.arm) = s i := by
  classical
  let hit (e f : Fin G.numEdges) := ∃ i : BankContact A, i.e = e ∧ i.arm = f
  have off {e f : Fin G.numEdges} (hf : c.Residual f) : ¬ hit e f := by
    rintro ⟨i, _, rfl⟩
    exact i.on_cut.elim hf.1 hf.2
  have asymm {e f : Fin G.numEdges} (h : hit e f) : ¬ hit f e := by
    obtain ⟨i, rfl, _⟩ := h
    exact off i.residual
  let stored (i : BankContact A) := along i.forward (s i)
  let sign (e f : Fin G.numEdges) :=
    if h : hit e f then stored h.choose
    else if h : hit f e then !(stored h.choose)
    else base e f
  refine ⟨sign, ?_, ?_, ?_⟩
  · intro e f hc
    by_cases h : hit e f
    · simp only [sign, dite_eq_left h, dite_eq_right (asymm h), Bool.not_not]
    by_cases k : hit f e
    · simp only [sign, dite_eq_right h, dite_eq_left k]
    simpa only [sign, dite_eq_right h, dite_eq_right k] using hb e f hc
  · intro e f he hf
    simp only [sign, dite_eq_right (off hf), dite_eq_right (off he)]
  · intro i
    have h : hit i.e i.arm := ⟨i, rfl, rfl⟩
    have eq : h.choose = i := BankContact.same exactArcs h.choose_spec.1 h.choose_spec.2
    unfold sign
    rw [dite_eq_left h, eq]
    cases dir : i.forward <;> simp [stored, along, dir]

/-- The signs on this cut are forced by the incoming branches when
each crossing visits both sides of the horizontal axis. -/
theorem Straight.local_signs (A : Straight P c) (exactArcs : ExactArcs T)
    (alt : ∀ i : BankContact A, Alternates (A.φ ∘ P.edgePath i.e) i.t)
    (base : Fin G.numEdges → Fin G.numEdges → Bool)
    (hb : ∀ e f, G.mustCross e f = true → base e f = !(base f e)) :
    ∃ sign : Fin G.numEdges → Fin G.numEdges → Bool,
      (∀ e f, G.mustCross e f = true → sign e f = !(sign f e)) ∧
      (∀ e f, c.Residual e → c.Residual f → sign e f = base e f) ∧
      ∀ i : BankContact A, Switch (A.φ ∘ P.edgePath i.e) i.t
        (along i.forward (sign i.e i.arm)) := by
  have branch (i : BankContact A) : ∃ s, Switch (A.φ ∘ P.edgePath i.e) i.t s :=
    (switch_of_alternates (A.radial i.e i.residual i.t (i.on_path exactArcs))
      i.pos i.interior (i.mid exactArcs) (alt i)).exists
  obtain ⟨sign, antisymm, residual, oriented⟩ :=
    A.extend_signs exactArcs (fun i => (branch i).choose) base hb
  refine ⟨sign, antisymm, residual, fun i => ?_⟩
  rw [oriented i]
  exact (branch i).choose_spec

end Db666.D2Geometry

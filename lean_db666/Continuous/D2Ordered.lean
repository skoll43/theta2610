import D2Locations
import D2BankOrder

/-!
All interior contacts of one drawing are indexed at once. The same
rectangle which cuts the edges and marks all ports preserves every strict
comparison of positions along the oriented horizontal path.
-/

open Set Filter Topology
open scoped unitInterval

namespace Db666.D2Geometry

open D2Incidence D2Plane ContinuousCrossingOrder

variable {S : S2JordanSchoenfliesModel} {G : SimpleGraphFin}
variable [TopologicalSpace S.Point] {T : TopologicalS2Thrackle S G}
variable {P : ParameterizedEdges T} {c : Cut G}

structure BankContact (A : Straight P c) where
  e : Fin G.numEdges
  t : I
  x : ℝ
  residual : c.Residual e
  interior : x ∈ Ioo (-1 : ℝ) 0 ∪ Ioo 0 1
  pos : A.φ (P.edgePath e t) = ((x, (0 : ℝ)) : Plane)

variable {A : Straight P c}

theorem BankContact.on_path (i : BankContact A) (exactArcs : ExactArcs T) :
    c.OnPath T (P.edgePath i.e i.t) := by
  rcases i.interior with h | h
  · exact .inl ((A.along_first exactArcs _).mpr ⟨_, Ioo_subset_Icc_self h, i.pos⟩)
  · exact .inr ((A.along_second exactArcs _).mpr ⟨_, Ioo_subset_Icc_self h, i.pos⟩)

/-- No enumeration, ordering, or bound on the number of ports is input. -/
theorem Straight.finite_contacts (A : Straight P c) (exactArcs : ExactArcs T) :
    Finite (BankContact A) := by
  let E := {e // c.Residual e}
  let times (e : E) := {t : I | c.OnPath T (P.edgePath e.val t)}
  have fin (e : E) : (times e).Finite := by
    obtain ⟨p, q, h, _⟩ := c.encounters T e.property
    apply (((finite_singleton q).insert p).preimage (P.injective e.val).injOn).subset
    intro t ht
    exact (h _).mp ⟨(range_iff P exactArcs e.val _).mp ⟨t, rfl⟩, ht⟩
  let _ : ∀ e, Finite ↥(times e) := fun e => (fin e).to_subtype
  let index (i : BankContact A) : (e : E) × ↥(times e) :=
    ⟨⟨i.e, i.residual⟩, ⟨i.t, i.on_path exactArcs⟩⟩
  apply Finite.of_injective index
  intro i j h
  have he : i.e = j.e := congrArg (fun k => k.1.val) h
  have ht : i.t = j.t := congrArg (fun k => k.2.val) h
  cases i with
  | mk e t x re hx px =>
    cases j with
    | mk f u y rf hy py =>
      change e = f at he
      change t = u at ht
      subst f u
      obtain rfl : x = y := congrArg Prod.fst (OnePoint.coe_injective (px.symm.trans py))
      rfl

def Ordered (A : Straight P c) (r : ℝ) : Prop :=
  let g (i : BankContact A) := A.φ ∘ P.edgePath i.e
  ∀ i j : BankContact A, i.x < j.x →
    ∀ a b l d, Piece (height ∘ g i) r i.t a b → Piece (height ∘ g j) r j.t l d →
    ∀ z ∈ Icc a b, height (g i z) = r →
    ∀ w ∈ Icc l d, height (g j w) = r →
    ∃ q₁ q₂, q₁ < q₂ ∧ BankPort i.x r q₁ (g i z) ∧ BankPort j.x r q₂ (g j w)

theorem Straight.ordered (A : Straight P c) (exactArcs : ExactArcs T) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), Ordered A r := by
  let _ := A.finite_contacts exactArcs
  exact bank_order (fun i : BankContact A => A.φ ∘ P.edgePath i.e)
    BankContact.t BankContact.x
    (fun i => (A.φ.continuous.comp (P.edgePath i.e).continuous).continuousAt)
    BankContact.pos BankContact.interior
    (fun i => radial_rise (A.radial i.e i.residual i.t (i.on_path exactArcs)))

/-- D2-01 with an explicit straightening and local direction hypotheses.
The comparison on a lower bank is read in reverse in the boundary word.
Signs and rotation compatibility with that word remain separate obligations. -/
theorem Straight.ordered_cut (A : Straight P c) (exactArcs : ExactArcs T) (fit : A.Fits) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ r, 0 < r → r ≤ δ →
      CutDisk P c A.φ r ∧ Marked A r ∧ Ordered A r := by
  have all := ((A.chart exactArcs).small_cuts exactArcs).and
    ((A.marked exactArcs fit).and (A.ordered exactArcs))
  obtain ⟨δ, hd, h⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp all
  exact ⟨δ, hd, fun _ hr hr' => h ⟨hr, hr'⟩⟩

end Db666.D2Geometry

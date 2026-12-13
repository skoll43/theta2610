import D2TimeOrder

/-!
The contacts on the two open arms of the straightened path correspond
bijectively to crossing pairs consisting of a cut edge and a residual
edge. The residual edge retains its stored parametrization.
-/

open Set
open scoped unitInterval

namespace Db666.D2Geometry

open D2Incidence ContinuousCrossingOrder

variable {S : S2JordanSchoenfliesModel} {G : SimpleGraphFin}
variable [TopologicalSpace S.Point] {T : TopologicalS2Thrackle S G}
variable {P : ParameterizedEdges T} {c : Cut G} {A : Straight P c}

namespace BankContact

noncomputable def arm (i : BankContact A) : Fin G.numEdges :=
  if i.x < 0 then c.e1 else c.e2

/-- True when the stored direction agrees with the traversal v₁ → u → v₂. -/
noncomputable def forward (i : BankContact A) : Bool :=
  if i.x < 0 then D2Orientation.forward (G.endpoints c.e1) (c.v1, c.u)
  else D2Orientation.forward (G.endpoints c.e2) (c.u, c.v2)

theorem on_cut (i : BankContact A) : i.arm = c.e1 ∨ i.arm = c.e2 := by
  unfold arm
  split
  · exact .inl rfl
  · exact .inr rfl

private theorem arm_crossing (i : BankContact A) (exactArcs : ExactArcs T) :
    G.mustCross i.arm i.e = true ∧
      S.crossesTransverselyAt (T.edgeArc i.e) (T.edgeArc i.arm) (P.edgePath i.e i.t) := by
  rcases i.interior with h | h
  · rw [arm, ite_eq_left h.2]
    exact i.first_crossing exactArcs h.2
  · rw [arm, ite_eq_right h.1.not_gt]
    exact i.second_crossing exactArcs h.1

theorem mustCross (i : BankContact A) (exactArcs : ExactArcs T) :
    G.mustCross i.arm i.e = true :=
  (i.arm_crossing exactArcs).1

theorem transverse (i : BankContact A) (exactArcs : ExactArcs T) :
    S.crossesTransverselyAt (T.edgeArc i.e) (T.edgeArc i.arm) (P.edgePath i.e i.t) :=
  (i.arm_crossing exactArcs).2

theorem time_eq (i : BankContact A) (exactArcs : ExactArcs T) :
    i.t = P.crossingParameter i.e i.arm
      ((G.mustCross_symm i.e i.arm).trans (i.mustCross exactArcs)) :=
  P.crossing_parameter_unique _ _ ((G.mustCross_symm i.e i.arm).trans (i.mustCross exactArcs))
    _ _ (i.transverse exactArcs) (P.crossingParameter_spec _ _ _)

theorem mid (i : BankContact A) (exactArcs : ExactArcs T) : 0 < i.t ∧ i.t < 1 := by
  rw [i.time_eq exactArcs]
  exact P.crossingParameter_interior _ _ _

/-- Edge indices determine the time on the residual edge and hence also
the horizontal coordinate of the contact. -/
theorem same {i j : BankContact A} (exactArcs : ExactArcs T)
    (he : i.e = j.e) (ha : i.arm = j.arm) : i = j := by
  have hj := j.transverse exactArcs
  rw [← he, ← ha] at hj
  have ht : i.t = j.t := P.crossing_parameter_unique i.e i.arm
    ((G.mustCross_symm i.e i.arm).trans (i.mustCross exactArcs)) _ _ (i.transverse exactArcs) hj
  have hx : i.x = j.x := by
    have pos := i.pos
    rw [he, ht, j.pos] at pos
    exact congrArg Prod.fst (OnePoint.coe_injective pos.symm)
  cases i
  cases j
  simp_all only

theorem exists_of_crossing (A : Straight P c) (exactArcs : ExactArcs T)
    {e f : Fin G.numEdges} (h : e = c.e1 ∨ e = c.e2)
    (hf : c.Residual f) (hc : G.mustCross e f = true) :
    ∃ i : BankContact A, i.arm = e ∧ i.e = f := by
  obtain ⟨t, ht⟩ := P.exists_crossing_parameter f e ((G.mustCross_symm f e).trans hc)
  rcases h with rfl | rfl
  · obtain ⟨x, hx, pos⟩ := A.first_interior exactArcs ht
    exact ⟨⟨f, t, x, hf, .inl hx, pos⟩, ite_eq_left hx.2, rfl⟩
  · obtain ⟨x, hx, pos⟩ := A.second_interior exactArcs ht
    exact ⟨⟨f, t, x, hf, .inr hx, pos⟩, ite_eq_right hx.1.not_gt, rfl⟩

theorem existsUnique_of_crossing (A : Straight P c) (exactArcs : ExactArcs T)
    {e f : Fin G.numEdges} (h : e = c.e1 ∨ e = c.e2)
    (hf : c.Residual f) (hc : G.mustCross e f = true) :
    ∃! i : BankContact A, i.arm = e ∧ i.e = f := by
  obtain ⟨i, hi, hi'⟩ := exists_of_crossing A exactArcs h hf hc
  exact ⟨i, ⟨hi, hi'⟩, fun j hj =>
    same exactArcs (hj.2.trans hi'.symm) (hj.1.trans hi.symm)⟩

end BankContact
end Db666.D2Geometry

import D2Ordered
import Db666Verify.D2Orientation

/-!
Compare the order literals of the encoder with the coordinates of contacts
on a straightened cut. Reversing a stored edge changes its crossing time
from t to 1 − t. The two resulting orders agree with those of the ports on
every rectangle satisfying Ordered, measured from left to right.
-/

open Set
open scoped unitInterval

namespace Db666.D2Geometry

open D2Incidence D2Plane ContinuousCrossingOrder D2Orientation

variable {S : S2JordanSchoenfliesModel} [TopologicalSpace S.Point]

section Contacts
variable {G : SimpleGraphFin} {T : TopologicalS2Thrackle S G}
variable {P : ParameterizedEdges T} {c : Cut G} {A : Straight P c}

namespace BankContact

private theorem crossing (i : BankContact A) (exactArcs : ExactArcs T)
    {e : Fin G.numEdges} {v w : Fin G.numVerts} (ne : i.e ≠ e) (ends : Ends G e v w)
    (on : OnEdge T e (P.edgePath i.e i.t))
    (left : P.edgePath i.e i.t ≠ T.vertexPos v) (right : P.edgePath i.e i.t ≠ T.vertexPos w) :
    G.mustCross e i.e = true ∧
      S.crossesTransverselyAt (T.edgeArc i.e) (T.edgeArc e) (P.edgePath i.e i.t) := by
  obtain ⟨p, contact⟩ := contact_exists T ne ends
  have eq := (contact.unique _).mp ⟨(range_iff P exactArcs _ _).mp ⟨i.t, rfl⟩, on⟩
  subst p
  have cross := contact.crossing.mpr
    ⟨fun h => left (contact.hub.mpr h), fun h => right (contact.corner.mpr h)⟩
  refine ⟨?_, cross⟩
  cases h : G.mustCross e i.e with
  | true => rfl
  | false => exact False.elim (T.adj_no_interior_intersection _ _ _ ne.symm h
      (S.transverse_in_interior _ _ _ ((S.transverse_symm _ _ _).mp cross)))

private theorem ne_vertex (i : BankContact A) {v : Fin G.numVerts} {x : ℝ}
    (hv : A.φ (T.vertexPos v) = ((x, (0 : ℝ)) : Plane)) (ne : i.x ≠ x) :
    P.edgePath i.e i.t ≠ T.vertexPos v := by
  intro eq
  exact ne (congrArg Prod.fst (OnePoint.coe_injective
    (i.pos.symm.trans ((congrArg A.φ eq).trans hv))))

theorem first_crossing (i : BankContact A) (exactArcs : ExactArcs T) (hi : i.x < 0) :
    G.mustCross c.e1 i.e = true ∧
      S.crossesTransverselyAt (T.edgeArc i.e) (T.edgeArc c.e1) (P.edgePath i.e i.t) := by
  have hx : i.x ∈ Ioo (-1 : ℝ) 0 := i.interior.resolve_right fun h => hi.asymm h.1
  exact i.crossing exactArcs i.residual.1 c.ends1
    ((A.along_first exactArcs _).mpr ⟨_, Ioo_subset_Icc_self hx, i.pos⟩)
    (i.ne_vertex A.vertices.2.1 hi.ne) (i.ne_vertex A.vertices.1 hx.1.ne')

theorem second_crossing (i : BankContact A) (exactArcs : ExactArcs T) (hi : 0 < i.x) :
    G.mustCross c.e2 i.e = true ∧
      S.crossesTransverselyAt (T.edgeArc i.e) (T.edgeArc c.e2) (P.edgePath i.e i.t) := by
  have hx : i.x ∈ Ioo (0 : ℝ) 1 := i.interior.resolve_left fun h => hi.asymm h.2
  exact i.crossing exactArcs i.residual.2 c.ends2
    ((A.along_second exactArcs _).mpr ⟨_, Ioo_subset_Icc_self hx, i.pos⟩)
    (i.ne_vertex A.vertices.2.1 hi.ne') (i.ne_vertex A.vertices.2.2 hx.2.ne)

theorem x_ne (i j : BankContact A) (exactArcs : ExactArcs T) (hne : i.e ≠ j.e) :
    i.x ≠ j.x := by
  intro eq
  have same : P.edgePath i.e i.t = P.edgePath j.e j.t :=
    A.φ.injective (i.pos.trans (by rw [eq, j.pos]))
  have triple {e : Fin G.numEdges} (ni : i.e ≠ e) (nj : j.e ≠ e)
      (hi : S.crossesTransverselyAt (T.edgeArc i.e) (T.edgeArc e) (P.edgePath i.e i.t))
      (hj : S.crossesTransverselyAt (T.edgeArc j.e) (T.edgeArc e) (P.edgePath j.e j.t)) :
      False := by
    rw [← same] at hj
    have both := S.transverse_in_interior _ _ _ hi
    exact T.no_triple_crossing _ _ _ _ hne ni nj both.1
      (S.transverse_in_interior _ _ _ hj).1 both.2
  rcases i.interior with h | h
  · exact triple i.residual.1 j.residual.1 (i.first_crossing exactArcs h.2).2
      (j.first_crossing exactArcs (eq ▸ h.2)).2
  · exact triple i.residual.2 j.residual.2 (i.second_crossing exactArcs h.1).2
      (j.second_crossing exactArcs (eq ▸ h.1)).2

/-- Compute the horizontal coordinate from the time of the crossing on
the stored cut edge. The offset is −1 on the first arm, 0 on the second. -/
theorem oriented_time (i : BankContact A) {e : Fin G.numEdges} {v w : Fin G.numVerts}
    (ends : Ends G e v w) (offset : ℝ)
    (axis : ∀ t : I, A.φ (orientedPath P e v w ends t) =
      (((t : ℝ) + offset, (0 : ℝ)) : Plane))
    (mc : G.mustCross e i.e = true)
    (cross : S.crossesTransverselyAt (T.edgeArc i.e) (T.edgeArc e) (P.edgePath i.e i.t)) :
    (if forward (G.endpoints e) (v, w) then P.crossingTime e i.e
      else 1 - P.crossingTime e i.e) + offset = i.x := by
  let t := P.crossingParameter e i.e mc
  have h := S.transverse_in_interior _ _ _ (P.crossingParameter_spec e i.e mc)
  have h' := S.transverse_in_interior _ _ _ cross
  have same : P.edgePath e t = P.edgePath i.e i.t :=
    T.disjoint_unique_intersection _ _ _ _ mc h.1 h.2 h'.2 h'.1
  have coord (s : I) (eq : orientedPath P e v w ends s = P.edgePath e t) :
      (s : ℝ) + offset = i.x := by
    have img := axis s
    rw [eq, same, i.pos] at img
    exact congrArg Prod.fst (OnePoint.coe_injective img.symm)
  rw [P.crossingTime_eq_parameter _ _ mc]
  by_cases dir : G.endpoints e = (v, w)
  · simpa only [forward, dir, decide_true, ite_true] using
      coord t (by simp [orientedPath, dir])
  · simpa [forward, dir] using
      coord (unitInterval.symm t) (by simp [orientedPath, dir, Path.symm_apply])

end BankContact
end Contacts

open Theta2610Encoder KSignedSum

variable {T : TopologicalS2Thrackle S theta2610SimpleGraph}
variable {P : ParameterizedEdges T} {c : Cut theta2610SimpleGraph} {A : Straight P c}
variable {sign : Edge → Edge → Bool}
variable {antisymm : ∀ e f, theta2610SimpleGraph.mustCross e f = true → sign e f = !sign f e}
variable {a : Assign}

namespace BankContact

private theorem ordAlong_iff (i j : BankContact A)
    (keep : Agrees 1939 (primaryAssign (P.toCrossingPattern sign antisymm)) a)
    {e : Edge} (sig : Bool) (offset : ℝ)
    (ci : theta2610SimpleGraph.mustCross e i.e = true)
    (cj : theta2610SimpleGraph.mustCross e j.e = true) (hne : i.e ≠ j.e)
    (hi : (if sig then P.crossingTime e i.e else 1 - P.crossingTime e i.e) + offset = i.x)
    (hj : (if sig then P.crossingTime e j.e else 1 - P.crossingTime e j.e) + offset = j.x) :
    (ordAlong e sig i.e j.e).eval a = true ↔ i.x < j.x := by
  rw [← hi, ← hj, add_lt_add_iff_right]
  cases sig
  · change (orderLiteral e j.e i.e).eval a = true ↔
      1 - P.crossingTime e i.e < 1 - P.crossingTime e j.e
    rw [order_eval keep cj ci hne.symm, sub_lt_sub_iff_left]
    exact decide_eq_true_iff
  · change (orderLiteral e i.e j.e).eval a = true ↔
      P.crossingTime e i.e < P.crossingTime e j.e
    rw [order_eval keep ci cj hne]
    exact decide_eq_true_iff

theorem ordAlong_first (i j : BankContact A) (exactArcs : ExactArcs T)
    (keep : Agrees 1939 (primaryAssign (P.toCrossingPattern sign antisymm)) a)
    (hi : i.x < 0) (hj : j.x < 0) (hne : i.e ≠ j.e) :
    (ordAlong c.e1 (sig1 c.e1 c.v1 c.u) i.e j.e).eval a = true ↔ i.x < j.x := by
  obtain ⟨ci, pi⟩ := i.first_crossing exactArcs hi
  obtain ⟨cj, pj⟩ := j.first_crossing exactArcs hj
  have axis : ∀ t : I, A.φ (orientedPath P c.e1 c.v1 c.u c.ends1.symm t) =
      (((t : ℝ) + -1, (0 : ℝ)) : Plane) := by simpa only [sub_eq_add_neg] using A.first
  exact i.ordAlong_iff j keep _ (-1) ci cj hne
    (i.oriented_time c.ends1.symm _ axis ci pi) (j.oriented_time c.ends1.symm _ axis cj pj)

theorem ordAlong_second (i j : BankContact A) (exactArcs : ExactArcs T)
    (keep : Agrees 1939 (primaryAssign (P.toCrossingPattern sign antisymm)) a)
    (hi : 0 < i.x) (hj : 0 < j.x) (hne : i.e ≠ j.e) :
    (ordAlong c.e2 (sig2 c.e2 c.u c.v2) i.e j.e).eval a = true ↔ i.x < j.x := by
  obtain ⟨ci, pi⟩ := i.second_crossing exactArcs hi
  obtain ⟨cj, pj⟩ := j.second_crossing exactArcs hj
  have axis : ∀ t : I, A.φ (orientedPath P c.e2 c.u c.v2 c.ends2 t) =
      (((t : ℝ) + 0, (0 : ℝ)) : Plane) := by simpa only [add_zero] using A.second
  exact i.ordAlong_iff j keep _ 0 ci cj hne
    (i.oriented_time c.ends2 _ axis ci pi) (j.oriented_time c.ends2 _ axis cj pj)

end BankContact

/-- Both choices of port at each contact give the same strict horizontal
order. Whenever the two contacts are on the same arm, this order is
exactly the value of the corresponding stored comparison literal. -/
theorem Ordered.ordAlong {r : ℝ} (ordered : Ordered A r) (i j : BankContact A)
    (exactArcs : ExactArcs T)
    (keep : Agrees 1939 (primaryAssign (P.toCrossingPattern sign antisymm)) a)
    (hne : i.e ≠ j.e) {a₁ b₁ a₂ b₂ z w : I}
    (pi : Piece (height ∘ A.φ ∘ P.edgePath i.e) r i.t a₁ b₁)
    (pj : Piece (height ∘ A.φ ∘ P.edgePath j.e) r j.t a₂ b₂)
    (hz : z ∈ Icc a₁ b₁) (ez : height (A.φ (P.edgePath i.e z)) = r)
    (hw : w ∈ Icc a₂ b₂) (ew : height (A.φ (P.edgePath j.e w)) = r) :
    ∃ q₁ q₂, BankPort i.x r q₁ (A.φ (P.edgePath i.e z)) ∧
      BankPort j.x r q₂ (A.φ (P.edgePath j.e w)) ∧ q₁ ≠ q₂ ∧
      (i.x < j.x ↔ q₁ < q₂) ∧
      (i.x < 0 → j.x < 0 →
        ((D2Orientation.ordAlong c.e1 (sig1 c.e1 c.v1 c.u) i.e j.e).eval a = true ↔ q₁ < q₂)) ∧
      (0 < i.x → 0 < j.x →
        ((D2Orientation.ordAlong c.e2 (sig2 c.e2 c.u c.v2) i.e j.e).eval a = true ↔ q₁ < q₂)) := by
  obtain ⟨q₁, q₂, p₁, p₂, ne, cmp⟩ :
      ∃ q₁ q₂, BankPort i.x r q₁ (A.φ (P.edgePath i.e z)) ∧
        BankPort j.x r q₂ (A.φ (P.edgePath j.e w)) ∧ q₁ ≠ q₂ ∧ (i.x < j.x ↔ q₁ < q₂) := by
    rcases lt_or_gt_of_ne (i.x_ne j exactArcs hne) with h | h
    · obtain ⟨_, _, lt, p, q⟩ := ordered i j h _ _ _ _ pi pj z hz ez w hw ew
      exact ⟨_, _, p, q, lt.ne, iff_of_true h lt⟩
    · obtain ⟨_, _, lt, q, p⟩ := ordered j i h _ _ _ _ pj pi w hw ew z hz ez
      exact ⟨_, _, p, q, lt.ne', iff_of_false h.not_gt lt.not_gt⟩
  exact ⟨q₁, q₂, p₁, p₂, ne, cmp,
    fun hi hj => (i.ordAlong_first j exactArcs keep hi hj hne).trans cmp,
    fun hi hj => (i.ordAlong_second j exactArcs keep hi hj hne).trans cmp⟩

end Db666.D2Geometry

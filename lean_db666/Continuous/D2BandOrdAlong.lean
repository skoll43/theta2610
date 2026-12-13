import D2BandOrder
import D2Prefix

/-!
# Reading order literals along the polygonal spine

The two arms use the first and second halves of the cut parameter.
The orientation bit chooses whether to reverse the stored crossing
parameter before this rescaling. The comparison is along the spine
from the first vertex through the hub to the second vertex.
-/

open Set Filter Topology
open scoped unitInterval

namespace Db666.D2Geometry

open D2Incidence D2Plane ContinuousCrossingOrder D2Orientation
open Theta2610Encoder KSignedSum

variable {S : S2JordanSchoenfliesModel} [TopologicalSpace S.Point]
variable {T : TopologicalS2Thrackle S theta2610SimpleGraph}
variable {P : ParameterizedEdges T} {c : Cut theta2610SimpleGraph}
variable {e f : Fin theta2610SimpleGraph.numEdges}

def bandForward (c : Cut theta2610SimpleGraph) (e : Fin theta2610SimpleGraph.numEdges) : Bool :=
  if e = c.e1 then sig1 e c.v1 c.u else sig2 e c.u c.v2

private noncomputable def halfTime (k t : I) : I :=
  ⟨((t : ℝ) + k) / 2, by constructor <;> linarith [t.2.1, t.2.2, k.2.1, k.2.2]⟩

private theorem half_mono (k : I) : StrictMono (halfTime k) := by
  intro u v huv
  exact div_lt_div_of_pos_right (add_lt_add_left (show (u : ℝ) < v from huv) _) zero_lt_two

private theorem first_half {X : Type} [TopologicalSpace X] {x y z : X}
    (p : Path x y) (q : Path y z) (t : I) : (p.trans q) (halfTime 0 t) = p t := by
  have h : (halfTime 0 t : ℝ) ≤ 1 / 2 := by simp [halfTime]; linarith [t.2.2]
  have eq := Path.extend_trans_of_le_half p q h
  rw [Path.extend_apply _ (halfTime 0 t).2,
    show 2 * (halfTime 0 t : ℝ) = t by simp [halfTime]; ring, Path.extend_apply _ t.2] at eq
  exact eq

private theorem second_half {X : Type} [TopologicalSpace X] {x y z : X}
    (p : Path x y) (q : Path y z) (t : I) : (p.trans q) (halfTime 1 t) = q t := by
  have h : 1 / 2 ≤ (halfTime 1 t : ℝ) := by simp [halfTime]; linarith [t.2.1]
  have eq := Path.extend_trans_of_half_le p q h
  rw [Path.extend_apply _ (halfTime 1 t).2,
    show 2 * (halfTime 1 t : ℝ) - 1 = t by simp [halfTime]; ring, Path.extend_apply _ t.2] at eq
  exact eq

noncomputable def bandTime (c : Cut theta2610SimpleGraph)
    (e : Fin theta2610SimpleGraph.numEdges) (t : I) : I :=
  halfTime (if e = c.e1 then 0 else 1) (if bandForward c e then t else unitInterval.symm t)

theorem bandTime_injective (c : Cut theta2610SimpleGraph) (e : Fin theta2610SimpleGraph.numEdges) :
    Function.Injective (bandTime c e) := by
  intro t u eq
  have same := (half_mono _).injective eq
  cases h : bandForward c e <;> simp [h] at same <;> exact same

private theorem orient_time (P : ParameterizedEdges T) {v w}
    (ends : Ends theta2610SimpleGraph e v w) (t : I) :
    orientedPath P e v w ends
      (if forward (theta2610SimpleGraph.endpoints e) (v, w) then t else unitInterval.symm t) =
      P.edgePath e t := by
  by_cases dir : theta2610SimpleGraph.endpoints e = (v, w) <;>
    simp [orientedPath, forward, dir, Path.symm_apply]

namespace PlanarDrawing

variable (D : PlanarDrawing P)

theorem spine_arm (he : e = c.e1 ∨ e = c.e2) (t : I) :
    D.spine c (bandTime c e t) = D.path e t := by
  apply OnePoint.coe_injective
  rw [D.spine_coe, ← D.realize]
  apply congrArg D.ψ
  rw [cutPath, bandTime, bandForward]
  rcases he with rfl | rfl
  · rw [ite_eq_left rfl, ite_eq_left rfl, first_half]
    exact orient_time P c.ends1.symm t
  · rw [ite_eq_right c.distinct.symm, ite_eq_right c.distinct.symm, second_half]
    exact orient_time P c.ends2 t

theorem spine_crossing (he : e = c.e1 ∨ e = c.e2)
    (cf : theta2610SimpleGraph.mustCross f e = true)
    (ef : theta2610SimpleGraph.mustCross e f = true) :
    D.path f (P.crossingParameter f e cf) =
      D.spine c (bandTime c e (P.crossingParameter e f ef)) := by
  have hf := S.transverse_in_interior _ _ _ (P.crossingParameter_spec f e cf)
  have hh := S.transverse_in_interior _ _ _ (P.crossingParameter_spec e f ef)
  rw [D.spine_arm he, ← D.proj_edge, ← D.proj_edge]
  exact congrArg D.proj (T.disjoint_unique_intersection f e _ _ cf hf.1 hf.2 hh.2 hh.1)

private theorem bandTime_literal (c : Cut theta2610SimpleGraph) {e f g : Edge}
    {F : Frames theta2610SimpleGraph} {fn : Assign}
    (keep : Agrees 1939 (primaryAssign (P.toCrossingPattern F.sign F.antisymm)) fn)
    (ef : theta2610SimpleGraph.mustCross e f = true)
    (eg : theta2610SimpleGraph.mustCross e g = true) (ne : f ≠ g) :
    bandTime c e (P.crossingParameter e f ef) < bandTime c e (P.crossingParameter e g eg) ↔
      (ordAlong e (bandForward c e) f g).eval fn = true := by
  unfold bandTime
  rw [(half_mono _).lt_iff_lt]
  cases dir : bandForward c e
  · simp only [Bool.false_eq_true, ite_false, unitInterval.symm_lt_symm, ordAlong]
    rw [order_eval keep eg ef ne.symm]
    change _ ↔ decide (P.crossingTime e g < P.crossingTime e f) = true
    rw [decide_eq_true_eq, P.crossingTime_eq_parameter e g eg, P.crossingTime_eq_parameter e f ef]
    rfl
  · simp only [ite_true, ordAlong]
    rw [order_eval keep ef eg ne]
    change _ ↔ decide (P.crossingTime e f < P.crossingTime e g) = true
    rw [decide_eq_true_eq, P.crossingTime_eq_parameter e f ef, P.crossingTime_eq_parameter e g eg]
    rfl

def BandOrderReadings (c : Cut theta2610SimpleGraph) (F : Frames theta2610SimpleGraph)
    (r : ℝ) : Prop :=
  ∀ e f g : Edge, c.Residual f → c.Residual g → (e = c.e1 ∨ e = c.e2) → f ≠ g →
    ∀ (cf : theta2610SimpleGraph.mustCross f e = true)
      (cg : theta2610SimpleGraph.mustCross g e = true) a b l d,
    Piece (D.band c ∘ P.edgePath f) r (P.crossingParameter f e cf) a b →
    Piece (D.band c ∘ P.edgePath g) r (P.crossingParameter g e cg) l d →
    ∀ z ∈ Icc a b, ∀ y ∈ Icc l d, ∀ i j : I,
    dist (D.path f z) (D.spine c i) ≤ r → dist (D.path g y) (D.spine c j) ≤ r →
    i ≠ j ∧ ∀ fn, Agrees 1939 (primaryAssign (P.toCrossingPattern F.sign F.antisymm)) fn →
      (i < j ↔ (ordAlong e (bandForward c e) f g).eval fn = true)

theorem band_ordAlong (exactArcs : ExactArcs T) (c : Cut theta2610SimpleGraph)
    (F : Frames theta2610SimpleGraph) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), D.BandOrderReadings c F r := by
  filter_upwards [D.band_order exactArcs c] with r order
  intro e f g hf hg he ne cf cg a b l d p q z hz y hy i j di dj
  have ef := (theta2610SimpleGraph.mustCross_symm e f).trans cf
  have eg := (theta2610SimpleGraph.mustCross_symm e g).trans cg
  have first := D.spine_crossing he cf ef
  have second := D.spine_crossing he cg eg
  let s := bandTime c e (P.crossingParameter e f ef)
  let w := bandTime c e (P.crossingParameter e g eg)
  have distinct : s ≠ w := fun eq =>
    ne (P.crossingParameter_injective e f g ef eg (bandTime_injective c e eq))
  have compare : i ≠ j ∧ (i < j ↔ s < w) := by
    rcases lt_or_gt_of_ne distinct with lt | gt
    · have h := order f g hf hg _ _ s w first second lt a b l d p q z hz y hy i j di dj
      exact ⟨h.ne, iff_of_true h lt⟩
    · have h := order g f hg hf _ _ w s second first gt l d a b q p y hy z hz j i dj di
      exact ⟨h.ne', iff_of_false h.not_gt gt.not_gt⟩
  exact ⟨compare.1, fun _ keep => compare.2.trans (bandTime_literal c keep ef eg ne)⟩

end PlanarDrawing
end Db666.D2Geometry

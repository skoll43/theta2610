import D2ThetaRead
import Db666Verify.Theta2610KD

/-!
Register the real crossing parameters in the original natural-number
interface. The entire Boolean pattern, including comparisons at unused
indices, is preserved. This permits reuse of the trace theorem with the
same primary assignment. The geometric readings of the auxiliary trace
operations are still a hypothesis of that theorem.
-/

namespace Db666.D2Geometry

open D2Incidence ContinuousCrossingOrder Theta2610Encoder KSignedSum KDTrace

variable {S : S2JordanSchoenfliesModel} [TopologicalSpace S.Point]

section Rank
variable {G : SimpleGraphFin} {T : TopologicalS2Thrackle S G}

noncomputable def timeRank (P : ParameterizedEdges T) (e x : Fin G.numEdges) : ℕ :=
  ((Finset.univ.image (P.crossingTime e)).filter (· < P.crossingTime e x)).card

theorem timeRank_lt (P : ParameterizedEdges T) (e x y : Fin G.numEdges) :
    timeRank P e x < timeRank P e y ↔ P.crossingTime e x < P.crossingTime e y := by
  constructor
  · intro lt
    by_contra! ge
    apply lt.not_ge
    apply Finset.card_le_card
    intro z hz
    obtain ⟨mem, earlier⟩ := Finset.mem_filter.mp hz
    exact Finset.mem_filter.mpr ⟨mem, earlier.trans_le ge⟩
  · intro lt
    apply Finset.card_lt_card
    refine (Finset.ssubset_iff_of_subset ?_).mpr ⟨P.crossingTime e x, ?_, ?_⟩
    · intro z hz
      obtain ⟨mem, earlier⟩ := Finset.mem_filter.mp hz
      exact Finset.mem_filter.mpr ⟨mem, earlier.trans lt⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem (P.crossingTime e) (Finset.mem_univ x),lt⟩
    · simp

noncomputable def orderData (P : ParameterizedEdges T) (F : Frames G) :
    EdgeOrderAndSignData S G T where
  crossParam := timeRank P
  crossSign := F.sign
  crossSign_antisymm := F.antisymm
  crossParam_inj e x y hx hy eq := by
    apply P.crossingTime_injective e x y hx hy
    apply le_antisymm
    · exact le_of_not_gt fun h => eq.not_gt ((timeRank_lt P e y x).mpr h)
    · exact le_of_not_gt fun h => eq.not_lt ((timeRank_lt P e x y).mpr h)

theorem pattern_eq (P : ParameterizedEdges T) (F : Frames G) :
    T.toCrossingPattern (orderData P F) = P.toCrossingPattern F.sign F.antisymm := by
  rw [TopologicalS2Thrackle.toCrossingPattern, ParameterizedEdges.toCrossingPattern,
    CrossingPattern.mk.injEq]
  refine ⟨rfl,?_,rfl,rfl⟩
  funext e x y
  exact decide_eq_decide.mpr (timeRank_lt P e x y)

end Rank

variable {T : TopologicalS2Thrackle S theta2610SimpleGraph} {P : ParameterizedEdges T}

/-- The actual auxiliary extension preserves the simultaneous sign and
order readings from the continuous charts, provided its trace is valid
and its remaining geometric operations have been justified. -/
theorem oriented_prefix (hrot : theta2610RotOf T = .rot1) (exactArcs : ExactArcs T)
    (F : Frames theta2610SimpleGraph) (charts : ∀ c, Straight P c)
    (frames : ∀ c, Compatible F (charts c))
    (stars : ∀ c, StarDirections (thetaRotations T) (charts c))
    (ss : List Step) (hv : valid 1939 ss = true)
    (hr : readings T (P.toCrossingPattern F.sign F.antisymm) 1939
      (primaryAssign (P.toCrossingPattern F.sign F.antisymm)) orderCNF ss) :
    let primary := primaryAssign (P.toCrossingPattern F.sign F.antisymm)
    let full := run 1939 primary ss
    Agrees 1939 primary full ∧ (orderCNF ++ emitTrace 1939 ss).eval full = true ∧
    ∃ (M : ℝ) (hm : 0 < M) (δ : ℝ), 0 < δ ∧
      ∀ r, 0 < r → r ≤ δ → ∀ c,
        OrientedCut (thetaRotations T) ((charts c).scale M hm) r F.sign ∧
        LiteralReadings ((charts c).scale M hm) r full := by
  have ext := topological_order_K_D2 T (orderData P F) ss hv
  rw [pattern_eq] at ext
  obtain ⟨agree,sat⟩ := ext hr
  obtain ⟨_,_,M,hm,δ,hd,all⟩ := theta_oriented hrot exactArcs F charts frames stars
  refine ⟨agree,sat,M,hm,δ,hd,?_⟩
  intro r hp hu c
  obtain ⟨cut,reads⟩ := all r hp hu c
  exact ⟨cut,reads _ agree⟩

end Db666.D2Geometry

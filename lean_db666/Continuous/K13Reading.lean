import K13Times

/-!
# Projected claw ports on a two-arm metric band

An encounter fixes the crossing rank. The side of the outgoing piece
chooses the bank. The first arm is traversed towards the pole, reversing
both the rank and the bank. The omitted arm is represented by its unique
terminal port at the pole.
-/

open scoped unitInterval

namespace Db666.K13

open Theta2610Encoder D2Incidence D2Geometry ContinuousCrossingOrder KSignedSum

def contactSpot (p : Bool) (pat : Pattern) (g : Edge) (k : Arm) (out : Bool) : Spot :=
  ⟨k, if hf : theta2610SimpleGraph.mustCross (spoke p k) g = true then
    .bank (portRank p pat k g hf)
      (D2Intervals.queryBank out (D2Orientation.along (outward p) (pat.sgn g (spoke p k))))
  else .corner⟩

variable {p : Bool} {g : Edge} {i j k : Arm} {lt : i < j}

theorem contactSpot_bank (pat : Pattern) (out : Bool)
    (hf : theta2610SimpleGraph.mustCross (spoke p k) g = true) :
    contactSpot p pat g k out = ⟨k, .bank (portRank p pat k g hf)
      (D2Intervals.queryBank out (D2Orientation.along (outward p) (pat.sgn g (spoke p k))))⟩ := by
  rw [contactSpot, dite_eq_left hf]

theorem contactSpot_corner (pat : Pattern) (out : Bool)
    (hn : ¬theta2610SimpleGraph.mustCross (spoke p k) g = true) :
    contactSpot p pat g k out = ⟨k, .corner⟩ := by
  rw [contactSpot, dite_eq_right hn]

theorem first_forward (p : Bool) (i j : Arm) (lt : i < j) :
    bandForward (twoCut p i j lt) (spoke p i) = !outward p := by
  unfold bandForward
  refine Eq.trans (ite_eq_left rfl) ?_
  change D2Orientation.sig1 (spoke p i) (tip p i) (hub p) = !outward p
  clear lt j
  revert p i
  decide

theorem second_forward (p : Bool) (i j : Arm) (lt : i < j) :
    bandForward (twoCut p i j lt) (spoke p j) = outward p := by
  unfold bandForward
  refine Eq.trans (ite_eq_right (twoCut p i j lt).distinct.symm) ?_
  change D2Orientation.sig2 (spoke p j) (hub p) (tip p j) = outward p
  clear lt i
  revert p j
  decide

theorem reverse_portRank (pat : Pattern)
    (hf : theta2610SimpleGraph.mustCross (spoke p k) g = true) :
    D2Orientation.rankAlong pat (spoke p k) (!outward p) g hf =
      (portRank p pat k g hf).rev.castLE (by decide) := by
  apply Fin.ext
  have size := bank_length p k
  have bound := (D2Orientation.rank pat (spoke p k) g hf).isLt
  unfold D2Orientation.rankAlong portRank
  cases outward p <;> simp only [Bool.not_true, Bool.not_false, Bool.false_eq_true,
    ↓reduceIte, Fin.val_castLE, Fin.val_rev, Fin.val_cast] <;> omega

private theorem no_cross_corner (hg : isSpoke p g = false)
    (hn : ¬theta2610SimpleGraph.mustCross g (spoke p k) = true) :
    g ∈ corner p k := by
  revert p g k
  decide

private theorem corner_index (m : Bool) (hg : g ∈ corner p k) :
    (D2Corners.cornerListCW (D2ThetaRotation.rotation m (tip p k)) (spoke p k)).idxOf g = 0 := by
  rw [tip_corner]
  have lt := List.idxOf_lt_length_iff.mpr hg
  rw [corner_length] at lt
  omega

private theorem reverse_query (out direction sign : Bool) :
    D2Intervals.queryBank out (D2Orientation.along (!direction) sign) =
      !D2Intervals.queryBank out (D2Orientation.along direction sign) := by
  cases out <;> cases direction <;> cases sign <;> rfl

variable {S : S2JordanSchoenfliesModel} [TopologicalSpace S.Point]
variable {T : TopologicalS2Thrackle S theta2610SimpleGraph} {P : ParameterizedEdges T}
variable {D : PlanarDrawing P} {C : CrossBlocks D} {r : ℝ}

private theorem endBank_hit (P : ParameterizedEdges T) (p : Bool) (g : Edge) (k : Arm)
    (out sign : Bool) :
    endBank (hitTime P p g k) out sign =
      if theta2610SimpleGraph.mustCross g (spoke p k) = true then
        some (D2Intervals.queryBank out sign) else none := by
  by_cases hc : theta2610SimpleGraph.mustCross g (spoke p k) = true
  · rw [hitTime_cross P hc, endBank, ite_eq_right (not_or.mpr ⟨P.crossingParameter_ne_zero _ _ hc,
      P.crossingParameter_ne_one _ _ hc⟩), ite_eq_left hc]
    rfl
  · rw [hitTime, dite_eq_right hc, ite_eq_right hc, endBank]
    split_ifs <;> simp_all

theorem hub_position (H : ChordBoundary C (twoCut p i j lt) r)
    (pole : (extractTheta2610PoleBits T).1 = false)
    {X : BandPortAt D (twoCut p i j lt) r}
    (q : Spot) (left : q.k ≠ i) (right : q.k ≠ j) (edge : X.f = spoke p q.k)
    (term : X.Term (hub p)) : H.p X = project i j q := by
  have top : X.f ∈ (BandPortAt.sectors T (twoCut p i j lt)).1 ↔ i < q.k ∧ q.k < j := by
    rw [edge, BandPortAt.sectors, thetaRotations]
    simp only [pole]
    exact spoke_top p i j q.k lt left right
  rw [((H.read C.bandPrimary (fun _ _ => rfl)).2 X).hub term, project,
    ite_eq_right left, ite_eq_right right, hubPosition]
  split
  · exact (ite_eq_left (top.mp (by assumption))).symm
  · exact (ite_eq_right (mt top.mpr (by assumption))).symm

private theorem first_mark (C : CrossBlocks D) (lt : i < j) (hg : isSpoke p g = false)
    (out : Bool) :
    (⟨endBank (hitTime P p g i) out
      ((D2Orientation.sgnAlong g (spoke p i)
        (bandForward (twoCut p i j lt) (spoke p i))).eval C.bandPrimary),
      firstRank C (twoCut p i j lt) g⟩ : D2Intervals.Port 18) =
    (contactSpot p (P.toCrossingPattern C.frames.sign C.frames.antisymm) g i out).mark.first := by
  let pat := P.toCrossingPattern C.frames.sign C.frames.antisymm
  have keep : Agrees 1939 (primaryAssign pat) C.bandPrimary := fun _ _ => rfl
  rw [endBank_hit,first_forward]
  by_cases hc : theta2610SimpleGraph.mustCross g (spoke p i) = true
  · have hf := (theta2610SimpleGraph.mustCross_symm (spoke p i) g).trans hc
    rw [ite_eq_left hc, D2Orientation.sgnAlong_eval keep _ hf, reverse_query,
      contactSpot_bank _ _ hf]
    have hr : firstRank C (twoCut p i j lt) g =
        D2Orientation.rankAlong pat (spoke p i)
          (bandForward (twoCut p i j lt) (spoke p i)) g hf :=
      firstRank_cross C hc
    rw [hr,first_forward,reverse_portRank]
    rfl
  · have hf : ¬theta2610SimpleGraph.mustCross (spoke p i) g = true :=
      fun eq => hc ((theta2610SimpleGraph.mustCross_symm _ _).trans eq)
    have mem := no_cross_corner hg hc
    rw [ite_eq_right hc,contactSpot_corner _ _ hf,
      firstRank_corner C (c := twoCut p i j lt) ((corner_iff _ _ _).mp mem).1]
    have zero : BandPortAt.cv₁ T (twoCut p i j lt) g = 0 :=
      Fin.ext (corner_index (extractTheta2610PoleBits T).1 mem)
    rw [zero]
    rfl

private theorem second_mark (C : CrossBlocks D) (lt : i < j) (hg : isSpoke p g = false)
    (out : Bool) :
    (⟨endBank (hitTime P p g j) out
      ((D2Orientation.sgnAlong g (spoke p j)
        (bandForward (twoCut p i j lt) (spoke p j))).eval C.bandPrimary),
      secondRank C (twoCut p i j lt) g⟩ : D2Intervals.Port 18) =
    (contactSpot p (P.toCrossingPattern C.frames.sign C.frames.antisymm) g j out).mark.second := by
  let pat := P.toCrossingPattern C.frames.sign C.frames.antisymm
  have keep : Agrees 1939 (primaryAssign pat) C.bandPrimary := fun _ _ => rfl
  rw [endBank_hit,second_forward]
  by_cases hc : theta2610SimpleGraph.mustCross g (spoke p j) = true
  · have hf := (theta2610SimpleGraph.mustCross_symm (spoke p j) g).trans hc
    rw [ite_eq_left hc, D2Orientation.sgnAlong_eval keep _ hf, contactSpot_bank _ _ hf]
    have hr : secondRank C (twoCut p i j lt) g =
        D2Orientation.rankAlong pat (spoke p j)
          (bandForward (twoCut p i j lt) (spoke p j)) g hf :=
      secondRank_cross C hc
    rw [hr,second_forward]
    rfl
  · have hf : ¬theta2610SimpleGraph.mustCross (spoke p j) g = true :=
      fun eq => hc ((theta2610SimpleGraph.mustCross_symm _ _).trans eq)
    have mem := no_cross_corner hg hc
    rw [ite_eq_right hc,contactSpot_corner _ _ hf,
      secondRank_corner C (c := twoCut p i j lt) ((corner_iff _ _ _).mp mem).1]
    have zero : BandPortAt.cv₂ T (twoCut p i j lt) g = 0 :=
      Fin.ext (corner_index (extractTheta2610PoleBits T).1 mem)
    rw [zero]
    rfl

/-- This applies to either chord endpoint and to a query on either
retained arm. The direction is read from the original edge parameter. -/
theorem contact_position (H : ChordBoundary C (twoCut p i j lt) r) (ex : ExactArcs T)
    {X : BandPortAt D (twoCut p i j lt) r}
    (hg : isSpoke p g = false) (arm : k = i ∨ k = j)
    (edge : X.f = g) (time : X.t = hitTime P p g k) :
    H.p X = project i j (contactSpot p (P.toCrossingPattern C.frames.sign C.frames.antisymm)
      g k (decide (X.t < X.z))) := by
  let pat := P.toCrossingPattern C.frames.sign C.frames.antisymm
  let out := decide (X.t < X.z)
  have dir : if out then X.t < X.z else X.z < X.t := by
    unfold out
    split
    · exact of_decide_eq_true (by assumption)
    · exact (lt_or_gt_of_ne X.contact_ne).resolve_left
        (fun h => (by assumption : ¬decide (X.t < X.z) = true) (decide_eq_true h))
  have pos := (H.read C.bandPrimary (fun _ _ => rfl)).2 X
  have free := (isSpoke_false_iff p g).mp hg
  rcases arm with rfl | rfl
  · have fix : project k j (contactSpot p pat g k out) =
        D2Intervals.position .e1 (contactSpot p pat g k out).mark.first := ite_eq_left rfl
    refine Eq.trans ?_ fix.symm
    exact (first_position ex free (hitTime_contact P hg k) edge time dir pos).trans
      (congrArg (D2Intervals.position .e1) (first_mark C lt hg out))
  · have fix : project i k (contactSpot p pat g k out) =
        D2Intervals.position .e2 (contactSpot p pat g k out).mark.second :=
      (ite_eq_right lt.ne').trans (ite_eq_left rfl)
    refine Eq.trans ?_ fix.symm
    exact (second_position ex free (hitTime_contact P hg k) edge time dir pos).trans
      (congrArg (D2Intervals.position .e2) (second_mark C lt hg out))

end Db666.K13

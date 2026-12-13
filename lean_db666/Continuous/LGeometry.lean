import SymRepresentative

/-!
# Reading both three-spoke laws before compiling any clauses

For a chosen chart we retain the common side assignment for all its
chords. This allows us to instantiate the two laws on a sparse set of
equations without reducing the hash table used by the full compiler.
-/

namespace Db666.ThetaT.LBatch

open D2Geometry ContinuousCrossingOrder K13 Theta2610Encoder

variable {S : S2JordanSchoenfliesModel} [TopologicalSpace S.Point]
variable {T : TopologicalS2Thrackle S theta2610SimpleGraph} {P : ParameterizedEdges T}

private theorem both_oriented (A : PlaneFamily P) (h : ExactArcs T) (alt : A.Alternating h)
    (ori : (extractTheta2610PoleBits T).1 = false) (poles : (A.system h).TurnPoles false) :
    ∃ s, Both (A.continuousPrimary h alt) s := by
  obtain ⟨R,rep,E,paths,_,⟨C⟩⟩ := A.regularize h alt zero_lt_one
  have actual : (A.system h).TurnPoles (extractTheta2610PoleBits T).1 := ori.symm ▸ poles
  have turns : E.Poles :=
    ⟨A.order_of_turn h rep paths actual.1,A.order_of_turn h rep paths actual.2⟩
  obtain ⟨_,_,_,_,_,marks⟩ := C.common_cuts R.exact turns
  obtain ⟨L⟩ := marked_chord_table R.exact marks
  rw [A.continuousPrimary_eq h alt rep paths C]
  exact ⟨K13.sides L,fun p => ⟨pair_law L ori p,leg_law L ori p⟩⟩

private theorem both_first (A : PlaneFamily P) (h : ExactArcs T) (alt : A.Alternating h)
    (first : (A.system h).PoleTurn false 0 0 2 8) :
    ∃ s, Both (A.continuousPrimary h alt) s := by
  obtain ⟨poles,_⟩ := A.prefix_of_first h alt first
  cases ori : (extractTheta2610PoleBits T).1 with
  | false => exact both_oriented A h alt ori poles
  | true =>
    have rev : (extractTheta2610PoleBits (reversed T)).1 = false := by
      rw [reversed_first,ori]; rfl
    exact both_oriented A.reverseDarts h alt rev poles

theorem chart_both {U : SphereReduction.Drawing} {A : R3.Chart U} (ori : R3.Oriented A) :
    ∃ s, Both (primaryAssign (R3.read A)) s :=
  both_first A (Concrete.exactArcs U) (Concrete.alternating A) ori

end Db666.ThetaT.LBatch

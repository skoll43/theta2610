import KPairRead
import KPairBounds

/-!
# K2. The geometric pair generates exactly the executable gates and terms
-/

namespace Db666.D2Geometry.KChord

open ContinuousCrossingOrder Theta2610Encoder KCompare KIntersection

variable {S : S2JordanSchoenfliesModel} [TopologicalSpace S.Point]
variable {T : TopologicalS2Thrackle S theta2610SimpleGraph} {P : ParameterizedEdges T}
variable {D : PlanarDrawing P} {e : Edge} {r : ℝ}
variable (L M : KChord D e r) (C : CrossBlocks D)

def input : PairInput := ⟨e, L.first.label, L.last.label, M.first.label, M.last.label⟩

theorem input_valid : (L.input M).Valid :=
  ⟨L.first.valid, L.last.valid, M.first.valid, M.last.valid⟩

theorem input_left (i : Bool) : (L.input M).left i = (L.pick i).label := by
  cases i <;> rfl

theorem input_right (i : Bool) : (L.input M).right i = (M.pick i).label := by
  cases i <;> rfl

theorem pair_atSlot (first : Nat) (s : Slot) :
    (L.pair M C ((L.input M).andId first)).crossings s = (L.input M).atSlot first s := by
  rw [pair_crossings, PairInput.atSlot, input_left, input_right]
  rfl

theorem pair_gates (first : Nat) :
    (L.pair M C ((L.input M).andId first)).gates = (L.input M).gates first := by
  rw [Pair.gates, PairInput.gates, funext (L.pair_atSlot M C first)]

theorem pair_terms (first : Nat) :
    (L.pair M C ((L.input M).andId first)).terms = (L.input M).terms first := by
  rw [Pair.terms, PairInput.terms, funext (L.pair_atSlot M C first)]

end Db666.D2Geometry.KChord

import KKey
import D2SlotCycle

/-!
# K §2.4. The four stretches in the order of the stored edge

Crossings are ranked by their actual parameters on the cut edge.
Each corner uses the clockwise index in its own rotation. Comparing
these data with the 72 positions preserves both orders.
-/

open scoped unitInterval

namespace Db666.D2Geometry.KPortAt

open ContinuousCrossingOrder D2Orientation Theta2610Encoder

variable {S : S2JordanSchoenfliesModel} [TopologicalSpace S.Point]
variable {T : TopologicalS2Thrackle S theta2610SimpleGraph} {P : ParameterizedEdges T}
variable {D : PlanarDrawing P} {e : Edge} {r : ℝ}
variable (x y z : KPortAt D e r) (C : CrossBlocks D)

theorem code_injective : Function.Injective (fun w : KPortAt D e r => w.code C) := by
  intro u v eq
  exact label_injective (KCompare.port_injective _ _ _ u.valid v.valid eq)

private noncomputable def bankRank (hx : theta2610SimpleGraph.mustCross e x.f = true) :
    Fin 18 := rankAlong (P.toCrossingPattern C.frames.sign C.frames.antisymm) e true x.f hx

private theorem rank_order (hx : theta2610SimpleGraph.mustCross e x.f = true)
    (hy : theta2610SimpleGraph.mustCross e y.f = true) :
    x.i < y.i ↔ (x.bankRank C hx).val < (y.bankRank C hy).val := by
  let pat := P.toCrossingPattern C.frames.sign C.frames.antisymm
  change x.i < y.i ↔ rank pat e x.f hx < rank pat e y.f hy
  rw [← rank_iff pat hx hy]
  refine Iff.trans ?_ (P.crossOrder_eq_time _ _ _ _ _).symm
  rw [P.crossingTime_eq_parameter e x.f hx, P.crossingTime_eq_parameter e y.f hy,
    ← P.kTime_cross x.ne.symm hx, ← P.kTime_cross y.ne.symm hy]
  rfl

private theorem placement :
    (∃ j : Fin 18, x.key C = ⟨0, false, j.val⟩ ∧ x.code C = .tail j) ∨
    (∃ j : Fin 18, x.key C = ⟨1, true, j.val⟩ ∧ x.code C = .head j) ∨
    (∃ hx : theta2610SimpleGraph.mustCross e x.f = true,
      x.key C = ⟨x.i, x.sideBank C, 0⟩ ∧ x.code C = .bank (x.bankRank C hx) (x.sideBank C)) := by
  have head : KCompare.touches x.f (KCompare.head e) = true ↔ x.i = 1 :=
    (KCompare.touches_iff ..).trans (P.kTime_one_iff x.ne.symm).symm
  rcases (unitInterval.nonneg' (t := x.i)).eq_or_lt with hx | lo
  · have no : ¬theta2610SimpleGraph.mustCross e x.f = true :=
      fun h => (x.crosses.mpr h).1.ne hx
    have ht : ¬KCompare.touches x.f (KCompare.head e) = true :=
      mt head.mp (fun eq => zero_ne_one (hx.trans eq))
    refine .inl ⟨KCompare.cornerIndex (extractTheta2610PoleBits T).1 e (KCompare.tail e) x.f, ?_, ?_⟩
    · simp [key, ← hx, KCompare.cornerIndex]; rfl
    · simp [code, KCompare.port, label, no, KCompare.cornerPort, ht]
  rcases (unitInterval.le_one' (t := x.i)).eq_or_lt with hx | hi
  · have no : ¬theta2610SimpleGraph.mustCross e x.f = true :=
      fun h => (x.crosses.mpr h).2.ne hx
    refine .inr (.inl ⟨KCompare.cornerIndex (extractTheta2610PoleBits T).1 e (KCompare.head e) x.f, ?_, ?_⟩)
    · simp [key, hx, KCompare.cornerIndex]; rfl
    · simp [code, KCompare.port, label, no, KCompare.cornerPort, head.mpr hx]
  have cross := x.crosses.mp ⟨lo, hi⟩
  refine .inr (.inr ⟨cross, by simp [key, lo.ne', hi.ne], ?_⟩)
  unfold code KCompare.port
  split
  case isFalse h => exact (h cross).elim
  rfl

theorem key_lt : (x.key C).lt (y.key C) ↔ (x.code C).slot.val < (y.code C).slot.val := by
  rcases x.placement C with ⟨i, kx, cx⟩ | ⟨i, kx, cx⟩ | ⟨hx, kx, cx⟩ <;>
    rcases y.placement C with ⟨j, ky, cy⟩ | ⟨j, ky, cy⟩ | ⟨hy, ky, cy⟩ <;>
    rw [kx, cx, ky, cy]
  · simp [PortKey.lt, KPortOrder.Port.slot]
  · simp [PortKey.lt, KPortOrder.Port.slot]
    omega
  · obtain ⟨lo, _⟩ := y.crosses.mpr hy
    cases y.sideBank C <;>
      simp [PortKey.lt, KPortOrder.Port.slot, lo.not_gt] <;> omega
  · simp [PortKey.lt, KPortOrder.Port.slot]
    omega
  · simp [PortKey.lt, KPortOrder.Port.slot]
  · obtain ⟨_, hi⟩ := y.crosses.mpr hy
    cases y.sideBank C <;>
      simp [PortKey.lt, KPortOrder.Port.slot, hi.not_gt] <;> omega
  · obtain ⟨lo, _⟩ := x.crosses.mpr hx
    cases x.sideBank C <;>
      simp [PortKey.lt, KPortOrder.Port.slot, lo] <;> omega
  · obtain ⟨_, hi⟩ := x.crosses.mpr hx
    cases x.sideBank C <;>
      simp [PortKey.lt, KPortOrder.Port.slot, hi] <;> omega
  · cases x.sideBank C <;> cases y.sideBank C <;>
      simp [PortKey.lt, KPortOrder.Port.slot, x.rank_order y C hx hy, y.rank_order x C hy hx] <;>
      omega

theorem key_injective : Function.Injective (fun w : KPortAt D e r => w.key C) := by
  intro u v eq
  change u.key C = v.key C at eq
  have le {a b : KPortAt D e r} (same : a.key C = b.key C) :
      (a.code C).slot.val ≤ (b.code C).slot.val := by
    apply le_of_not_gt
    rw [← b.key_lt a C, same]
    exact fun h => PortKey.lt_asymm h h
  apply code_injective C
  exact by_contra fun ne =>
    KPortOrder.slot_ne ne (Fin.ext (le_antisymm (le eq) (le eq.symm)))

theorem key_cw_iff :
    (x.key C).cw (y.key C) (z.key C) ↔
      cwStrictBetween 72 (x.code C).slot.val (y.code C).slot.val (z.code C).slot.val = true := by
  rw [PortKey.cw, x.key_lt y C, y.key_lt z C, z.key_lt x C]
  exact (PortKey.cwStrictBetween_iff (x.code C).slot (y.code C).slot (z.code C).slot).symm

theorem key_cw (_xy : x ≠ y) (_yz : y ≠ z) (_zx : z ≠ x) :
    (x.key C).cw (y.key C) (z.key C) ↔
      cwStrictBetween 72 (x.code C).slot.val (y.code C).slot.val (z.code C).slot.val = true :=
  x.key_cw_iff y z C

end Db666.D2Geometry.KPortAt

import D2PortKey
import Db666Verify.D2Boundary

/-!
The eight padded stretches each have eighteen positions. The arithmetic
layout starts at stretch 6. Rebasing by 36 puts stretch 0 first and
leaves the order inside each stretch unchanged.
-/

namespace Db666.D2Geometry.PortKey

open D2Boundary

def padded (k : PortKey) (p : Fin 144) : Prop :=
  p.val / 18 = (k.slot.val + 2) % 8

noncomputable def pack (x : PortKey) (i : Fin 18) : Fin 144 :=
  ⟨(x.slot.val + 2) % 8 * 18 + i.val, by omega⟩

theorem padded_pack (x : PortKey) (i : Fin 18) : x.padded (x.pack i) := by
  simp only [padded, pack]
  omega

theorem pack_lt_pack {x y : PortKey} (h : x.slot = y.slot) (i j : Fin 18) :
    x.pack i < y.pack j ↔ i < j := by
  simp only [pack, h, Fin.mk_lt_mk, Nat.add_lt_add_iff_left]
  rfl

theorem padded_slot {x : PortKey} {i : Fin 144} (h : x.padded i) :
    (rotate 36 i).val / 18 = x.slot.val := by
  unfold padded at h
  change (if 36 ≤ i.val then i.val - 36 else i.val + 144 - 36) / 18 = x.slot.val
  split <;> omega

private theorem same_stretch {x y : PortKey} {i j : Fin 144}
    (hx : x.padded i) (hy : y.padded j) (eq : x.slot = y.slot) :
    rotate 36 i < rotate 36 j ↔ i < j := by
  unfold padded at hx hy
  rw [eq] at hx
  change (if 36 ≤ i.val then i.val - 36 else i.val + 144 - 36) <
    (if 36 ≤ j.val then j.val - 36 else j.val + 144 - 36) ↔ i.val < j.val
  split_ifs <;> omega

/-- The distance test is strict even when some of the three slots coincide. -/
theorem cwStrictBetween_iff {n : ℕ} (x y z : Fin n) :
    cwStrictBetween n x.val y.val z.val = true ↔
      (x < y ∧ y < z) ∨ (y < z ∧ z < x) ∨ (z < x ∧ x < y) := by
  simp only [cwStrictBetween, ← rotate_val x y, ← rotate_val x z, rotate,
    Bool.and_eq_true, decide_eq_true_eq, Fin.lt_def]
  split_ifs <;> omega

variable {α : Type} {k : α → PortKey} {p : α → Fin 144}
variable (h : ∀ x, (k x).padded (p x)) (valid : ∀ x, (k x).Valid)
variable (order : ∀ x y, (k x).slot = (k y).slot → ((k x).lt (k y) ↔ p x < p y))

include h valid order

theorem padded_lt (x y : α) :
    (k x).lt (k y) ↔ rotate 36 (p x) < rotate 36 (p y) := by
  have hx := padded_slot (h x)
  have hy := padded_slot (h y)
  rcases _root_.lt_trichotomy (k x).slot (k y).slot with lt | eq | gt
  · exact iff_of_true (slot_lt (valid x) (valid y) lt) (by omega)
  · exact (order x y eq).trans (same_stretch (h x) (h y) eq).symm
  · exact iff_of_false (lt_asymm (slot_lt (valid y) (valid x) gt)) (by omega)

theorem padded_cw (x y z : α) :
    (k x).cw (k y) (k z) ↔ cwStrictBetween 144 (p x).val (p y).val (p z).val = true := by
  rw [← cwStrictBetween_rotate (36 : Fin 144) (p x) (p y) (p z),
    cwStrictBetween_iff, cw, padded_lt h valid order x y,
    padded_lt h valid order y z, padded_lt h valid order z x]

theorem padded_inj (inj : Function.Injective k) : Function.Injective p := by
  intro x y eq
  apply inj
  rcases lt_trichotomy (k x) (k y) with lt | same | gt
  · exact False.elim (((padded_lt h valid order x y).mp lt).ne (congrArg (rotate 36) eq))
  · exact same
  · exact False.elim (((padded_lt h valid order y x).mp gt).ne (congrArg (rotate 36) eq.symm))

end Db666.D2Geometry.PortKey

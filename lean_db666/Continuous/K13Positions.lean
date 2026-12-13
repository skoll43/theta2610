import Db666Verify.D2Orientation

/-!
# K₁,₃. Nine stretches of the slit boundary on Θ(2,6,10)

Each successive arm in clockwise order contributes a bank of fourteen
crossings directed away from the pole, one corner at the tip, and the
same crossings in reverse order on the returning bank.
-/

namespace Db666.K13

inductive Mark where
  | bank (rank : Fin 14) (left : Bool)
  | corner
  deriving DecidableEq

structure Spot where
  k : Fin 3
  mark : Mark
  deriving DecidableEq

def Mark.index : Mark → Fin 29
  | .bank i true => ⟨i.val, by omega⟩
  | .corner => 14
  | .bank i false => ⟨28 - i.val, by omega⟩

def Mark.part : Mark → Fin 3
  | .bank _ true => 0
  | .corner => 1
  | .bank _ false => 2

def Mark.offset : Mark → Fin 14
  | .bank i true => i
  | .corner => 0
  | .bank i false => i.rev

def Mark.read (n : Fin 29) : Mark :=
  if h : n.val < 14 then .bank ⟨n.val,h⟩ true
  else if h₁ : n.val = 14 then .corner
  else .bank ⟨28 - n.val, by omega⟩ false

theorem Mark.read_index (x : Mark) : read x.index = x := by
  rcases x with ⟨i,_ | _⟩ | _ <;> simp [Mark.index, Mark.read] <;> grind

theorem Mark.index_read (n : Fin 29) : (Mark.read n).index = n := by
  apply Fin.ext
  unfold read
  split
  · rfl
  · split <;> simp [index] <;> omega

def Spot.slot (s : Spot) : Fin 87 :=
  ⟨29 * s.k.val + s.mark.index.val, by omega⟩

def Spot.stretch (s : Spot) : Fin 9 :=
  ⟨3 * s.k.val + s.mark.part.val, by omega⟩

def Spot.read (n : Fin 87) : Spot :=
  ⟨⟨n.val / 29, by omega⟩, Mark.read ⟨n.val % 29, by omega⟩⟩

theorem Spot.read_slot (s : Spot) : read s.slot = s := by
  have k : (⟨s.slot.val / 29, by omega⟩ : Fin 3) = s.k := by
    apply Fin.ext
    simp only [slot]
    omega
  have n : (⟨s.slot.val % 29, by omega⟩ : Fin 29) = s.mark.index := by
    apply Fin.ext
    simp only [slot]
    omega
  rw [read,k,n,Mark.read_index]

theorem Spot.slot_read (n : Fin 87) : (read n).slot = n := by
  apply Fin.ext
  simp only [slot,read,Mark.index_read]
  omega

theorem Spot.slot_injective : Function.Injective slot :=
  fun s t eq => (read_slot s).symm.trans ((congrArg read eq).trans (read_slot t))

theorem Spot.arm_lt {s t : Spot} (lt : s.k < t.k) : s.slot.val < t.slot.val := by
  simp only [slot]
  omega

theorem Spot.same_arm {s t : Spot} (eq : s.k = t.k) :
    s.slot.val < t.slot.val ↔ s.mark.index.val < t.mark.index.val := by
  simp only [slot,eq,Nat.add_lt_add_iff_left]

theorem Spot.order (s t : Spot) :
    s.slot.val < t.slot.val ↔ s.stretch < t.stretch ∨
      s.stretch = t.stretch ∧ s.mark.offset < t.mark.offset := by
  rcases s with ⟨k,⟨i,_ | _⟩ | _⟩ <;> rcases t with ⟨l,⟨j,_ | _⟩ | _⟩ <;>
    simp only [slot,stretch,Mark.part,Mark.index,Mark.offset,Fin.lt_def,Fin.ext_iff,
      Fin.val_rev,Fin.val_zero,Fin.val_one] <;> omega

/-- A comparison between different crossings on a bank uses the
outward ranks. On the returning bank their order reverses. -/
theorem Mark.bank_order (i j : Fin 14) (hi : i ≠ j) (a b : Bool) :
    KPortOrder.bankOrder a b (decide (i.val < j.val)) =
      decide ((bank i a).index.val < (bank j b).index.val) := by
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_eq]
  cases a <;> cases b <;> simp [KPortOrder.bankOrder,index] <;> omega

def inArc (x y q : Spot) : Bool :=
  cwStrictBetween 87 x.slot.val q.slot.val y.slot.val

theorem inArc_eq (x y q : Spot) (lt : x.k < y.k) :
    inArc x y q = decide (x.slot.val < q.slot.val ∧ q.slot.val < y.slot.val) :=
  KPortOrder.cwStrictBetween_of_lt x.slot q.slot y.slot (Spot.arm_lt lt)

end Db666.K13

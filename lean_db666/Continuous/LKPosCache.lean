import KFamily
import LSpan

/-!
# Kernel reduction of K comparison lookups

Each new cache entry uses one field of a natural number. A zero field
defers to the initial cache. Large IDs fall back to a functional update.
The compressed and original lookups agree at every key, with no size
assumption on the input cursor or validity assumption on the labels.
-/

namespace Db666.ThetaT.LBatch.KPos

open Theta2610Encoder KCompare

abbrev Key := Label × Label

def labelIndex (p : Label) : Nat :=
  if p.2 = KCompare.tail p.1 then 2 * p.1.val
  else if p.2 = KCompare.head p.1 then 2 * p.1.val + 1
  else 36 + 17 * p.1.val + p.2.val

theorem label_bound (p : Label) : labelIndex p < 342 := by
  have : p.1.val < 18 := p.1.isLt
  unfold labelIndex
  split_ifs <;> omega

theorem label_inj : Function.Injective labelIndex := by
  rintro ⟨a,i⟩ ⟨b,j⟩
  have : a.val < 18 := a.isLt
  have : b.val < 18 := b.isLt
  simp only [labelIndex,Prod.mk.injEq]
  split_ifs <;> intro eq <;> have ab : a = b := Fin.ext (by omega)
  all_goals subst b; exact ⟨rfl,by grind⟩

def addr (k : Key) : Nat :=
  let x := labelIndex k.1
  let y := labelIndex k.2
  if x < 36 ∧ y < 36 then 36 * x + y else 1296 + 342 * x + y

theorem addr_inj : Function.Injective addr := by
  intro a b h
  have := label_bound a.2
  have := label_bound b.2
  apply Prod.ext <;> apply label_inj
  all_goals dsimp only [addr] at h; split_ifs at h <;> omega

def field (bits i : Nat) := (bits >>> (16*i)) % 2^16

private theorem field_put (bits i j v : Nat) (small : v < 2^16) (empty : field bits i = 0) :
    field (bits ||| (v <<< (16*i))) j = if j = i then v else field bits j := by
  apply Nat.eq_of_testBit_eq
  intro k
  have clean := congrArg (fun n => Nat.testBit n k) empty
  simp only [field,Nat.testBit_mod_two_pow,Nat.testBit_shiftRight,Nat.zero_testBit] at clean
  by_cases lt : k < 16
  · simp only [field,Nat.testBit_mod_two_pow,Nat.testBit_shiftRight,
      Nat.testBit_or,Nat.testBit_shiftLeft,decide_eq_true lt,Bool.true_and]
    rcases lt_trichotomy j i with lo | rfl | hi
    · rw [ite_eq_right lo.ne, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]
      simp [lt,show ¬ 16*j + k ≥ 16*i by omega]
    · simp [lt] at clean
      simp [clean]
    · have hv : v.testBit (16*j + k - 16*i) = false :=
        Nat.testBit_lt_two_pow (small.trans_le
          (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)))
      rw [ite_eq_right hi.ne',Nat.testBit_mod_two_pow,Nat.testBit_shiftRight]
      simp [lt,hv]
  · have hv : v.testBit k = false := Nat.testBit_lt_two_pow
      (small.trans_le (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)))
    split <;> simp only [field,Nat.testBit_mod_two_pow,decide_eq_false lt,Bool.false_and,hv]

structure Packed where
  next : Nat
  bits : Nat
  base : Key → Option Nat

namespace Packed

def start (st : PortState) : Packed := ⟨st.next,0,st.cache⟩

def cache (s : Packed) (k : Key) : Option Nat :=
  let d := field s.bits (addr k)
  if d = 0 then s.base k else some (d - 1)

def read (s : Packed) : PortState := ⟨s.next,s.cache⟩

theorem read_start (st : PortState) : (start st).read = st := by
  refine congrArg (PortState.mk st.next) ?_
  funext j
  simp [start,cache,field]

def put (s : Packed) (k : Key) : Packed :=
  if s.next + 1 < 2^16 then
    ⟨s.next+1,s.bits ||| ((s.next+1) <<< (16 * addr k)),s.base⟩
  else ⟨s.next+1, s.bits, fun j => if j = k then some s.next else s.base j⟩

theorem read_put (s : Packed) (k : Key) (empty : s.cache k = none) :
    (s.put k).read = ⟨s.next+1,fun j => if j = k then some s.next else s.cache j⟩ := by
  have zero : field s.bits (addr k) = 0 := by
    by_contra h
    simp [cache,h] at empty
  unfold put
  split
  · rename_i small
    refine congrArg (PortState.mk (s.next + 1)) ?_
    funext j
    simp only [cache,field_put _ _ _ _ small zero,addr_inj.eq_iff]
    by_cases h : j = k <;> simp [h]
  · refine congrArg (PortState.mk (s.next + 1)) ?_
    funext j
    by_cases h : j = k <;> simp [cache,h,zero]

end Packed

end Db666.ThetaT.LBatch.KPos

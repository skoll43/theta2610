import BPair

/-! The frontier after deleting block 26. Both lists are separated from the
deleted cube, so the resulting cover is exact on all Boolean assignments. -/

namespace Db666.ThetaT.LBatch.C26

def remaining : List Item := W.remaining.filter (fun p => p.1 != 97 && p.1 != 117)

def blocks : List Clause := B.blocks.erase B.pair

set_option maxRecDepth 65536
set_option maxHeartbeats 40000000

theorem partition :
    remaining.length = 169 ∧ (remaining.map Prod.fst).Nodup ∧
    97 ∉ remaining.map Prod.fst ∧ 117 ∉ remaining.map Prod.fst ∧
    remaining = W.remaining.filter (fun p => p != B.left97 && p != B.right117) := by
  decide +kernel

theorem removed :
    W.remaining.filter (fun p => p.1 == 97 || p.1 == 117) = [B.left97, B.right117] := by
  decide +kernel

theorem original :
    theta2610IndexedLeaves293.filter (fun p => (p.1 != 97 && p.1 != 117) && B.keep p) =
      remaining := by
  rw [remaining, ← B.original.1, List.filter_filter]

theorem excluded_count : theta2610IndexedLeaves293.length - remaining.length = 124 := by
  decide +kernel

theorem block_partition : blocks.length = 63 ∧ blocks.Nodup ∧ B.pair ∉ blocks :=
  ⟨B.pair_location.2.2.2, List.Nodup.erase B.pair B.sizes.2.2.1,
    B.sizes.2.2.1.not_mem_erase⟩

theorem separate : (blocks.all (B.clash B.pair)) = true ∧
    (remaining.all fun p => B.clash B.pair p.2) = true := by
  decide +kernel

theorem split_leaves (a : Assign) :
    (∃ p ∈ W.remaining, cubeSat a p.2 = true) ↔
      cubeSat a B.pair = true ∨ ∃ p ∈ remaining, cubeSat a p.2 = true := by
  rw [B.pair_iff a]
  constructor
  · rintro ⟨p, mem, h⟩
    by_cases l : p = B.left97
    · exact .inl (.inl (l ▸ h))
    by_cases r : p = B.right117
    · exact .inl (.inr (r ▸ h))
    right
    rw [partition.2.2.2.2]
    exact ⟨p, List.mem_filter.mpr ⟨mem, by simp [l, r]⟩, h⟩
  · rintro ((l | r) | ⟨p, hp, sat⟩)
    · exact ⟨_, B.pair_location.1, l⟩
    · exact ⟨_, B.pair_location.2.1, r⟩
    · exact ⟨_, (List.mem_filter.mp hp).1, sat⟩

theorem narrow {a : Assign} (prev : ∃ p ∈ W.remaining, cubeSat a p.2 = true)
    (bad : ¬ cubeSat a B.shared = true) :
    (∃ p ∈ remaining, cubeSat a p.2 = true) ∧ B.Covers blocks a :=
  ⟨((split_leaves a).mp prev).resolve_left (fun hit => bad (B.share hit)),
    B.after_pair (B.forward prev) bad⟩

def Exact (cs : List Clause) : Prop :=
  ∀ a : Assign, B.Covers cs a ↔ ∃ p ∈ remaining, cubeSat a p.2 = true

theorem exact_cover : Exact blocks := by
  intro a
  constructor
  · rintro ⟨c, hc, sat⟩
    have prev := B.backward ⟨c, List.mem_of_mem_erase hc, sat⟩
    exact ((split_leaves a).mp prev).resolve_left fun hit =>
      B.clash_sound (List.all_eq_true.mp separate.1 c hc) hit sat
  · rintro ⟨p, hp, sat⟩
    obtain ⟨c, hc, holds⟩ := B.forward ⟨p, (List.mem_filter.mp hp).1, sat⟩
    have ne : c ≠ B.pair := fun eq =>
      B.clash_sound (List.all_eq_true.mp separate.2 p hp) (eq ▸ holds) sat
    exact ⟨c, (List.mem_erase_of_ne ne).mpr hc, holds⟩

/-- Reinserting the deleted cube gives a cover of the previous frontier. -/
theorem restore {cs : List Clause} (h : Exact cs) : B.Exact (B.pair :: cs) := by
  intro a
  rw [split_leaves a, ← h a]
  simp [B.Covers]

/-- Minimal among lists of cubes with the same union on all assignments. -/
theorem optimal : Exact blocks ∧ blocks.length = 63 ∧
    ∀ cs : List Clause, Exact cs → 63 ≤ cs.length :=
  ⟨exact_cover, block_partition.1, fun cs h =>
    Nat.le_of_succ_le_succ (B.optimal.2.2 (B.pair :: cs) (restore h))⟩

end Db666.ThetaT.LBatch.C26

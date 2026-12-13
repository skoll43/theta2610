import R3Count
import R3Flip
import Db666Verify.Db666GlobalRefutation

/-!
# Termination with fixed crossing signs and rotations

Count inversions on the least edge of every independent triple. Blocked
inversions count too. A flip can unblock a different triple, but cannot
change its distinguished comparison.
-/

namespace Db666.R3

open Theta2610Encoder

def inversions (P : Pattern) : List Triple :=
  triples.filter fun t => !(P.crossOrder t.a t.b t.c)

def potential (P : Pattern) := (inversions P).length

def Step (P Q : Pattern) : Prop :=
  ∃ t : Triple, ∃ ht : t.Valid, Free P t ∧ P.crossOrder t.a t.b t.c = false ∧ Q = flip P t ht

/-- The actual first 132 primary bits, in the order used by the encoder. -/
def signs (P : Pattern) : SgnVec := fun i => primaryAssign P (i.val + 1)

variable {P Q : Pattern}

theorem signs_eq (h : Q.sgn = P.sgn) : signs Q = signs P := by
  funext i
  have hi : i.val < signKeys.length := by rw [primary_counts.1]; exact i.isLt
  simp only [signs, primaryAssign, primaryKeys, List.getElem?_append_left hi]
  cases eq : signKeys[i.val]? with
  | none => rfl
  | some k =>
    obtain ⟨e,_,m⟩ := List.mem_flatMap.mp (List.mem_of_getElem? eq)
    obtain ⟨d,_,rfl⟩ := List.mem_map.mp m
    simp only [Option.map_some, keyValue, h]

theorem mem_inversions {t : Triple} :
    t ∈ inversions P ↔ t.Valid ∧ P.crossOrder t.a t.b t.c = false := by
  simp only [inversions, List.mem_filter, mem_triples, Bool.not_eq_true']

theorem potential_le (P : Pattern) : potential P ≤ 508 :=
  (List.length_filter_le _ triples).trans_eq triples_length

theorem remove_inversion {t : Triple} (ht : t.Valid) (hf : Free P t)
    (bad : P.crossOrder t.a t.b t.c = false) :
    inversions (flip P t ht) = (inversions P).erase t := by
  have out : t ∉ inversions (flip P t ht) := by
    rw [mem_inversions, flip_main P t ht hf t ht, ite_eq_left rfl, bad]
    simp
  calc
    _ = (inversions (flip P t ht)).erase t := (List.erase_of_not_mem out).symm
    _ = _ := by
      rw [inversions, inversions, List.erase_filter, List.erase_filter]
      apply List.filter_congr
      intro u hu
      obtain ⟨ne,mem⟩ := triples_nodup.mem_erase_iff.mp hu
      rw [flip_main P t ht hf u ((mem_triples u).mp mem),ite_eq_right ne]

theorem Step.drop (step : Step P Q) : potential Q + 1 = potential P := by
  obtain ⟨t,ht,hf,bad,rfl⟩ := step
  have mem := (mem_inversions (P := P)).mpr ⟨ht,bad⟩
  rw [potential, remove_inversion ht hf bad, List.length_erase_of_mem mem, potential]
  exact Nat.sub_add_cancel (List.length_pos_of_mem mem)

theorem Step.preserved (step : Step P Q) :
    Q.sgn = P.sgn ∧ Q.rot = P.rot ∧ Q.rotInv = P.rotInv := by
  obtain ⟨t,ht,_,_,rfl⟩ := step
  exact ⟨flip_sgn .., flip_rot .., flip_rotInv ..⟩

theorem normal_iff_sink (P : Pattern) : Normal P ↔ isR3Sink Step P := by
  constructor
  · rintro norm ⟨Q,t,ht,hf,wrong,_⟩
    exact Bool.noConfusion (wrong.symm.trans (norm t ht hf))
  · intro sink t ht hf
    cases bad : P.crossOrder t.a t.b t.c with
    | true => rfl
    | false => exact (sink ⟨_,t,ht,hf,bad,rfl⟩).elim

inductive Moves (P : Pattern) : ℕ → Pattern → Prop
  | start : Moves P 0 P
  | append {n : ℕ} {Q R : Pattern} : Moves P n Q → Step Q R → Moves P (n+1) R

variable {n : ℕ}

theorem Moves.balance (h : Moves P n Q) : potential Q + n = potential P := by
  induction h with
  | start => rfl
  | append _ step ih => rw [← ih, ← step.drop]; omega

theorem Moves.preserved (h : Moves P n Q) :
    Q.sgn = P.sgn ∧ Q.rot = P.rot ∧ Q.rotInv = P.rotInv := by
  induction h with
  | start => exact ⟨rfl,rfl,rfl⟩
  | append _ step ih =>
    obtain ⟨s,r,i⟩ := step.preserved
    exact ⟨s.trans ih.1,r.trans ih.2.1,i.trans ih.2.2⟩

theorem Moves.invariant (h : Moves P n Q) {F : Pattern → Prop}
    (init : F P) (closed : ∀ X Y, F X → Step X Y → F Y) : F Q := by
  induction h with
  | start => exact init
  | append _ step ih => exact closed _ _ ih step

/-- An oriented normal form is reachable in at most 508 flips. This
does not assume uniqueness of the terminal pattern. -/
theorem normalize (P : Pattern) :
    ∃ Q n, Moves P n Q ∧ n ≤ 508 ∧ Normal Q ∧ signs Q = signs P := by
  let reachable : Pattern → Prop := fun Q => ∃ n, Moves P n Q
  have closed (X Y : Pattern) (h : reachable X) (step : Step X Y) : reachable Y :=
    ⟨_,h.choose_spec.append step⟩
  obtain ⟨Q,⟨n,h⟩,sink,eq⟩ := exists_r3_sink_same_sgn reachable signs Step potential
    closed (fun _ _ _ step => signs_eq step.preserved.1)
    (fun _ _ _ step => (Nat.lt_succ_self _).trans_eq step.drop) P ⟨0,.start⟩
  exact ⟨Q,n,h,(Nat.le_add_left n (potential Q)).trans (h.balance.le.trans (potential_le P)),
    (normal_iff_sink Q).mpr sink,eq⟩

end Db666.R3

import D2SecondAllocation
import D2SecondOrder
import D2FirstBlocks

/-!
# D2-05. Compile second-arm queries together with the first-arm and base clauses

The three types of queries can be interleaved in the source. Their
schedules therefore share a lower bound after the chord fields.
Within a block the second-arm outputs must avoid all the variables used
by its base clauses. Later blocks start above every earlier clause.
-/

namespace Db666.D2Geometry

open Theta2610Encoder KSignedSum

structure SecondBlock where
  base : FirstBlock
  calls : SecondCache.Calls

namespace SecondBlock

def run (b : SecondBlock) (mirror : Bool) : SecondBatch :=
  SecondCache.run b.base.base.cut (secondIndex mirror b.base.base.cut) SecondCache.empty b.calls

def cnf (b : SecondBlock) (mirror : Bool) : CNF :=
  b.base.cnf mirror ++ (b.run mirror).cnf

private def layout (b : SecondBlock) (mirror : Bool) (base : CNF) (s : SecondBatch) : Bool :=
  b.base.ready mirror &&
    SecondCache.scheduled b.base.base.cut (secondIndex mirror b.base.base.cut) SecondCache.empty
      b.base.base.afterFields b.calls &&
    FirstBlock.avoids b.base.base.afterFields s.fresh base

def ready (b : SecondBlock) (mirror : Bool) : Bool :=
  layout b mirror (b.base.cnf mirror) (b.run mirror)

def before (b : SecondBlock) (mirror : Bool) (d : SecondBlock) : Bool :=
  MeetBlock.precedes (b.cnf mirror) d.base.base

/-- Share the computed base clauses between the two checks. -/
def check (mirror : Bool) : List SecondBlock → Bool
  | [] => true
  | b :: bs =>
    let base := b.base.cnf mirror
    let s := b.run mirror
    let clauses := base ++ s.cnf
    layout b mirror base s && bs.all (fun d => MeetBlock.precedes clauses d.base.base) &&
      check mirror bs

theorem ready_iff (b : SecondBlock) (mirror : Bool) :
    b.ready mirror = true ↔
      b.base.ready mirror = true ∧
      SecondCache.scheduled b.base.base.cut (secondIndex mirror b.base.base.cut) SecondCache.empty
        b.base.base.afterFields b.calls = true ∧
      ∀ k ∈ b.base.cnf mirror, ∀ l ∈ k, l.var ∉ (b.run mirror).fresh := by
  simp only [ready, layout, Bool.and_eq_true, FirstBlock.avoids_iff]
  constructor
  · rintro ⟨⟨valid, sch⟩, safe⟩
    refine ⟨valid, sch, fun k hk l hl mem => ?_⟩
    rcases safe k hk l hl with low | absent
    · exact low.not_ge (SecondCache.fresh_ge sch mem)
    · exact absent mem
  · rintro ⟨valid, sch, safe⟩
    exact ⟨⟨valid, sch⟩, fun k hk l hl => .inr (safe k hk l hl)⟩

theorem before_iff (b : SecondBlock) (mirror : Bool) (d : SecondBlock) :
    b.before mirror d = true ↔ ∀ k ∈ b.cnf mirror, ∀ l ∈ k, l.var < d.base.base.first := by
  simp [before, MeetBlock.precedes]

theorem check_cons (mirror : Bool) (b : SecondBlock) (bs : List SecondBlock) :
    check mirror (b :: bs) = true ↔
      (b.ready mirror = true ∧ ∀ d ∈ bs, b.before mirror d = true) ∧
        check mirror bs = true := by
  simp only [check, Bool.and_eq_true, List.all_eq_true, ready, before, cnf]

variable {mirror : Bool} {bs : List SecondBlock} {b : SecondBlock}

theorem block_ready_of_mem (checked : check mirror bs = true) (mem : b ∈ bs) :
    b.ready mirror = true := by
  induction bs with
  | nil => contradiction
  | cons d ds ih =>
    obtain ⟨⟨ok, _⟩, rest⟩ := (check_cons mirror d ds).mp checked
    rcases List.mem_cons.mp mem with eq | tail
    · exact eq.symm ▸ ok
    · exact ih rest tail

theorem first_ready_of_mem (checked : check mirror bs = true) (mem : b ∈ bs) :
    b.base.ready mirror = true :=
  ((ready_iff b mirror).mp (block_ready_of_mem checked mem)).1

theorem ready_of_mem (checked : check mirror bs = true) (mem : b ∈ bs) :
    b.base.base.ready = true :=
  ((FirstBlock.ready_iff b.base mirror).mp (first_ready_of_mem checked mem)).1

/-- Solving the second-arm clauses preserves both the first-arm
queries and the chord and membership rows in the same cut. -/
theorem extend (valid : b.ready mirror = true) (fn : Assign) :
    ∃ g : Assign, Agrees b.base.base.first fn g ∧ (b.cnf mirror).eval g = true := by
  obtain ⟨ok, sch, safe⟩ := (ready_iff b mirror).mp valid
  obtain ⟨a, keep, sat⟩ := FirstBlock.extend ok fn
  obtain ⟨g, agr, _, prev, next⟩ := SecondCache.run_preserves sch a (b.base.cnf mirror) safe sat
  have le : b.base.base.first ≤ b.base.base.afterFields := Nat.le_add_right _ _
  exact ⟨g, fun i hi => (agr i (hi.trans_le le)).trans (keep i hi),
    (append_iff ..).mpr ⟨prev, next⟩⟩

theorem compile (checked : check mirror bs = true) (fn : Assign) :
    ∃ g : Assign, (∀ i, (∀ b ∈ bs, i < b.base.base.first) → g i = fn i) ∧
      ∀ b ∈ bs, (b.cnf mirror).eval g = true := by
  induction bs generalizing fn with
  | nil => exact ⟨fn, fun _ _ => rfl, by simp⟩
  | cons b bs ih =>
    obtain ⟨⟨valid, prec⟩, tail⟩ := (check_cons mirror b bs).mp checked
    obtain ⟨a, agr, sat⟩ := extend valid fn
    obtain ⟨g, keep, rest⟩ := ih tail a
    refine ⟨g, fun i hi => ?_, fun d mem => ?_⟩
    · exact (keep i (fun e he => hi e (List.mem_cons_of_mem _ he))).trans
        (agr i (hi b List.mem_cons_self))
    · rcases List.mem_cons.mp mem with eq | h
      · subst d
        refine (EncoderCircuit.cnf_eval_congr g a (b.cnf mirror) ?_).trans sat
        exact fun k hk l hl => keep _ (fun e he =>
          (before_iff b mirror e).mp (prec e he) k hk l hl)
      · exact rest d h

/-- All cuts share one extension of the primary assignment. Clauses on
lower-numbered variables retain their original truth values. -/
theorem preserve (checked : check mirror bs = true) (fn : Assign) (old : CNF)
    (below : ∀ k ∈ old, ∀ l ∈ k, ∀ b ∈ bs, l.var < b.base.base.first)
    (sat : old.eval fn = true) :
    ∃ g : Assign, Agrees 1939 fn g ∧ old.eval g = true ∧
      ∀ b ∈ bs, (b.cnf mirror).eval g = true := by
  obtain ⟨g, keep, all⟩ := compile checked fn
  refine ⟨g, fun i hi => keep i (fun d hd => ?_), ?_, all⟩
  · exact hi.trans_le ((MeetBlock.ready_iff d.base.base).mp (ready_of_mem checked hd)).1
  · exact (EncoderCircuit.cnf_eval_congr g fn old
      (fun k hk l hl => keep _ (below k hk l hl))).trans sat

end SecondBlock
end Db666.D2Geometry

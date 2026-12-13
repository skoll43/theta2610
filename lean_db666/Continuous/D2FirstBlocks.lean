import D2FirstAllocation
import D2FirstOrder
import D2MeetCompilation

/-!
# D2-04. Compile first-arm queries together with chord and membership rows

Membership calls and first-arm calls can be interleaved in the source.
The two schedules therefore share a lower bound after the chord fields.
Within a block the first-arm outputs must avoid all the variables used
by its base clauses. Later blocks start above every earlier clause.
-/

namespace Db666.D2Geometry

open Theta2610Encoder KSignedSum

structure FirstBlock where
  base : MeetBlock
  calls : FirstCache.Calls

namespace FirstBlock

def run (b : FirstBlock) (mirror : Bool) : FirstBatch :=
  FirstCache.run b.base.cut (firstIndex mirror b.base.cut) FirstCache.empty b.calls

def cnf (b : FirstBlock) (mirror : Bool) : CNF :=
  b.base.cnf ++ (b.run mirror).cnf

/-- A scheduled allocation cannot touch an identifier below `start`.
Only the remaining literals need a lookup in the list of outputs. -/
def avoids (start : ℕ) (fresh : List ℕ) (base : CNF) : Bool :=
  base.all fun k => k.all fun l => decide (l.var < start) || !fresh.contains l.var

private def layout (b : FirstBlock) (mirror : Bool) (base : CNF) (s : FirstBatch) : Bool :=
  b.base.ready &&
    FirstCache.scheduled b.base.cut (firstIndex mirror b.base.cut) FirstCache.empty
      b.base.afterFields b.calls &&
    avoids b.base.afterFields s.fresh base

def ready (b : FirstBlock) (mirror : Bool) : Bool :=
  layout b mirror b.base.cnf (b.run mirror)

def before (b : FirstBlock) (mirror : Bool) (d : FirstBlock) : Bool :=
  MeetBlock.precedes (b.cnf mirror) d.base

/-- Evaluate each base CNF and each first-arm batch once per block. -/
def check (mirror : Bool) : List FirstBlock → Bool
  | [] => true
  | b :: bs =>
    let base := b.base.cnf
    let s := b.run mirror
    let clauses := base ++ s.cnf
    layout b mirror base s && bs.all (fun d => MeetBlock.precedes clauses d.base) &&
      check mirror bs

theorem avoids_iff (start : ℕ) (fresh : List ℕ) (base : CNF) :
    avoids start fresh base = true ↔
      ∀ k ∈ base, ∀ l ∈ k, l.var < start ∨ l.var ∉ fresh := by
  simp [avoids]

theorem ready_iff (b : FirstBlock) (mirror : Bool) :
    b.ready mirror = true ↔
      b.base.ready = true ∧
      FirstCache.scheduled b.base.cut (firstIndex mirror b.base.cut) FirstCache.empty
        b.base.afterFields b.calls = true ∧
      ∀ k ∈ b.base.cnf, ∀ l ∈ k, l.var ∉ (b.run mirror).fresh := by
  simp only [ready, layout, Bool.and_eq_true, avoids_iff]
  constructor
  · rintro ⟨⟨valid, sch⟩, safe⟩
    refine ⟨valid, sch, fun k hk l hl mem => ?_⟩
    rcases safe k hk l hl with low | absent
    · exact low.not_ge (FirstCache.fresh_ge sch mem)
    · exact absent mem
  · rintro ⟨valid, sch, safe⟩
    exact ⟨⟨valid, sch⟩, fun k hk l hl => .inr (safe k hk l hl)⟩

theorem before_iff (b : FirstBlock) (mirror : Bool) (d : FirstBlock) :
    b.before mirror d = true ↔ ∀ k ∈ b.cnf mirror, ∀ l ∈ k, l.var < d.base.first := by
  simp [before, MeetBlock.precedes]

theorem check_cons (mirror : Bool) (b : FirstBlock) (bs : List FirstBlock) :
    check mirror (b :: bs) = true ↔
      (b.ready mirror = true ∧ ∀ d ∈ bs, b.before mirror d = true) ∧
        check mirror bs = true := by
  simp only [check, Bool.and_eq_true, List.all_eq_true, ready, before, cnf]

variable {mirror : Bool} {bs : List FirstBlock} {b : FirstBlock}

theorem block_ready_of_mem (checked : check mirror bs = true) (mem : b ∈ bs) :
    b.ready mirror = true := by
  induction bs with
  | nil => contradiction
  | cons d ds ih =>
    obtain ⟨⟨ok, _⟩, rest⟩ := (check_cons mirror d ds).mp checked
    rcases List.mem_cons.mp mem with eq | tail
    · exact eq.symm ▸ ok
    · exact ih rest tail

theorem ready_of_mem (checked : check mirror bs = true) (mem : b ∈ bs) :
    b.base.ready = true :=
  ((ready_iff b mirror).mp (block_ready_of_mem checked mem)).1

/-- Solve the base clauses first. Extending on the first-arm outputs
preserves the base, including all intervening membership queries. -/
theorem extend (valid : b.ready mirror = true) (fn : Assign) :
    ∃ g : Assign, Agrees b.base.first fn g ∧ (b.cnf mirror).eval g = true := by
  obtain ⟨ok, sch, safe⟩ := (ready_iff b mirror).mp valid
  obtain ⟨a, keep, sat⟩ := MeetBlock.extend ok fn
  obtain ⟨g, agr, _, prev, next⟩ := FirstCache.run_preserves sch a b.base.cnf safe sat
  have le : b.base.first ≤ b.base.afterFields := Nat.le_add_right _ _
  exact ⟨g, fun i hi => (agr i (hi.trans_le le)).trans (keep i hi),
    (append_iff ..).mpr ⟨prev, next⟩⟩

theorem compile (checked : check mirror bs = true) (fn : Assign) :
    ∃ g : Assign, (∀ i, (∀ b ∈ bs, i < b.base.first) → g i = fn i) ∧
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
    (below : ∀ k ∈ old, ∀ l ∈ k, ∀ b ∈ bs, l.var < b.base.first)
    (sat : old.eval fn = true) :
    ∃ g : Assign, Agrees 1939 fn g ∧ old.eval g = true ∧
      ∀ b ∈ bs, (b.cnf mirror).eval g = true := by
  obtain ⟨g, keep, all⟩ := compile checked fn
  refine ⟨g, fun i hi => keep i (fun d hd => ?_), ?_, all⟩
  · exact hi.trans_le ((MeetBlock.ready_iff d.base).mp (ready_of_mem checked hd)).1
  · exact (EncoderCircuit.cnf_eval_congr g fn old
      (fun k hk l hl => keep _ (below k hk l hl))).trans sat

end FirstBlock
end Db666.D2Geometry

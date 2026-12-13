import D2MeetBatch

/-!
# D2-03. Freshness with gaps between calls

The cursor may advance beyond the previous step's next ID. This allows
the AND, XNOR and other operations of the actual caller to intervene.
The extension constructed here changes only the allocated XOR outputs.
-/

namespace Db666.D2Geometry

open D2Incidence Theta2610Encoder KSignedSum

namespace MeetCache

def Scheduled : MeetCache → ℕ → Calls → Prop
  | _, _, [] => True
  | h, start, (p,n) :: xs => start ≤ n ∧
    Scheduled (step h p n).cache (step h p n).next xs

variable {cache : MeetCache} {xs : Calls} {n start : ℕ}

theorem step_le (cache : MeetCache) (p : MeetInput) (n : ℕ) : n ≤ (step cache p n).next := by
  cases eq : cache p.key with
  | some b => rw [hit eq]
  | none => rw [miss eq]; exact p.le_next n

theorem step_below (cache : MeetCache) (p : MeetInput) (base : 1939 ≤ n) :
    ∀ k ∈ (step cache p n).cnf, ∀ l ∈ k, l.var < (step cache p n).next := by
  cases eq : cache p.key with
  | some b => simp [hit eq]
  | none => rw [miss eq]; exact p.cnf_below base

theorem step_extend (cache : MeetCache) (p : MeetInput) (base : 1939 ≤ n) (fn : Assign) :
    ∃ g : Assign, (∀ i, i ∉ allocated cache p n → g i = fn i) ∧
      (step cache p n).cnf.eval g = true := by
  cases eq : cache p.key with
  | some b => exact ⟨fn,fun _ _ => rfl,by rw [hit eq]; rfl⟩
  | none =>
    obtain ⟨g,keep,sat⟩ := p.gates_extend n base fn
    rw [miss eq]
    refine ⟨g,fun i hi => keep i ?_,sat⟩
    rw [allocated_iff] at hi
    exact or_iff_not_imp_left.mpr (fun h m => hi ⟨eq,m,not_not.mp h⟩)

theorem fresh_ge (sch : Scheduled cache start xs) {i : ℕ} (mem : i ∈ (run cache xs).fresh) :
    start ≤ i := by
  induction xs generalizing cache start with
  | nil => simp [run] at mem
  | cons x xs ih =>
    obtain ⟨p,n⟩ := x
    rw [Scheduled] at sch
    simp only [run,List.mem_append] at mem
    rcases mem with h | h
    · rw [(allocated_iff i).mp h |>.2.2]
      exact sch.1
    · exact sch.1.trans ((step_le cache p n).trans (ih sch.2 h))

theorem fresh_sorted (sch : Scheduled cache start xs) :
    (run cache xs).fresh.Pairwise (· < ·) := by
  induction xs generalizing cache start with
  | nil => exact List.Pairwise.nil
  | cons x xs ih =>
    obtain ⟨p,n⟩ := x
    rw [Scheduled] at sch
    simp only [run,allocated]
    split
    · rename_i lt
      exact List.pairwise_cons.mpr ⟨fun _ mem => lt.trans_le (fresh_ge sch.2 mem),ih sch.2⟩
    · exact ih sch.2

theorem run_extend (base : 1939 ≤ start) (sch : Scheduled cache start xs) (fn : Assign) :
    ∃ g : Assign, (∀ i, i ∉ (run cache xs).fresh → g i = fn i) ∧
      (run cache xs).cnf.eval g = true := by
  induction xs generalizing cache start fn with
  | nil => exact ⟨fn,fun _ _ => rfl,rfl⟩
  | cons x xs ih =>
    obtain ⟨p,n⟩ := x
    rw [Scheduled] at sch
    have lo := base.trans sch.1
    obtain ⟨a,agree,ok⟩ := step_extend cache p lo fn
    obtain ⟨g,keep,rest⟩ := ih (lo.trans (step_le cache p n)) sch.2 a
    refine ⟨g,?_,?_⟩
    · intro i hi
      simp only [run,List.mem_append,not_or] at hi
      exact (keep i hi.2).trans (agree i hi.1)
    · simp only [run,append_iff]
      refine ⟨?_,rest⟩
      refine (EncoderCircuit.cnf_eval_congr g a _ ?_).trans ok
      intro k hk l hl
      exact keep _ (fun mem => (step_below cache p lo k hk l hl).not_ge (fresh_ge sch.2 mem))

theorem run_preserves (base : 1939 ≤ start) (sch : Scheduled cache start xs)
    (fn : Assign) (old : CNF) (below : ∀ k ∈ old, ∀ l ∈ k, l.var < start)
    (sat : old.eval fn = true) :
    ∃ g : Assign, Agrees start fn g ∧ (∀ i, i ∉ (run cache xs).fresh → g i = fn i) ∧
      old.eval g = true ∧ (run cache xs).cnf.eval g = true := by
  obtain ⟨g,keep,ok⟩ := run_extend base sch fn
  have agr : Agrees start fn g :=
    fun i hi => keep i (fun mem => hi.not_ge (fresh_ge sch mem))
  exact ⟨g,agr,keep,(EncoderCircuit.cnf_eval_congr g fn old
    (fun k hk l hl => agr _ (below k hk l hl))).trans sat,ok⟩

end MeetCache
end Db666.D2Geometry

import D2MeetGates

/-!
# D2-03. The local cache of literals

The key is (g,f). A cache hit keeps the actual signed literal and the
cursor. No new variable or clause is needed, even after unrelated gates
have advanced the cursor.
-/

namespace Db666.D2Geometry

open D2Incidence Theta2610Encoder KSignedSum

abbrev MeetCache := Edge × Edge → Option Bit

structure MeetStep where
  out : Bit
  cache : MeetCache
  next : ℕ
  cnf : CNF

namespace MeetCache

def empty : MeetCache := fun _ => none

def step (cache : MeetCache) (p : MeetInput) (n : ℕ) : MeetStep :=
  match cache p.key with
  | some b => ⟨b, cache, n, []⟩
  | none => ⟨p.bit n, fun k => if k = p.key then some (p.bit n) else cache k,
      p.next n, p.cnf n⟩

variable {cache : MeetCache} {p : MeetInput} {b : Bit}

theorem hit (h : cache p.key = some b) (n : ℕ) :
    step cache p n = ⟨b,cache,n,[]⟩ := by simp [step,h]

theorem miss (h : cache p.key = none) (n : ℕ) :
    step cache p n = ⟨p.bit n,fun k => if k = p.key then some (p.bit n) else cache k,
      p.next n,p.cnf n⟩ := by simp [step,h]

theorem stores (cache : MeetCache) (p : MeetInput) (n : ℕ) :
    (step cache p n).cache p.key = some (step cache p n).out := by
  cases h : cache p.key <;> simp [step,h]

theorem other (cache : MeetCache) (p : MeetInput) (n : ℕ) {k : Edge × Edge} (h : k ≠ p.key) :
    (step cache p n).cache k = cache k := by
  cases eq : cache p.key <;> simp [step,eq,h]

theorem swap (cache : MeetCache) (p : MeetInput) (n : ℕ) :
    (step cache p n).cache (p.q.f,p.g) = cache (p.q.f,p.g) :=
  other cache p n (Ne.symm p.key_ne_swap)

theorem repeat_call (cache : MeetCache) (p : MeetInput) (n m : ℕ) :
    let s := step cache p n
    step s.cache p m = ⟨s.out,s.cache,m,[]⟩ :=
  hit (stores cache p n) m

/-- The invariant is local to one cut, with no equality imposed on
reversed keys. The assignment gives the meaning of stored literals. -/
def Good (c : Cut theta2610SimpleGraph) (fn : Assign) (cache : MeetCache) : Prop :=
  ∀ p : MeetInput, p.q.c = c → ∀ b, cache p.key = some b → b.eval fn = p.value fn

variable {c : Cut theta2610SimpleGraph} {fn : Assign}

theorem good_empty (c : Cut theta2610SimpleGraph) (fn : Assign) : Good c fn empty := by
  simp [Good,empty]

theorem step_iff (h : Good c fn cache) (hc : p.q.c = c) (n : ℕ) :
    (step cache p n).cnf.eval fn = true ↔ (step cache p n).out.eval fn = p.value fn := by
  cases eq : cache p.key with
  | none => rw [miss eq]; exact p.cnf_iff n fn
  | some b => rw [hit eq]; exact ⟨fun _ => h p hc b eq,fun _ => rfl⟩

theorem Good.step_ok (h : Good c fn cache) (hc : p.q.c = c) {n : ℕ}
    (ok : (step cache p n).out.eval fn = p.value fn) :
    Good c fn (step cache p n).cache := by
  intro q hq out found
  by_cases eq : q.key = p.key
  · obtain rfl := MeetInput.ext_key (hq.trans hc.symm) eq
    rw [stores] at found
    exact Option.some.inj found ▸ ok
  · rw [other cache p n eq] at found
    exact h q hq out found

end MeetCache
end Db666.D2Geometry

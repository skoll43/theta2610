import D2SecondCall

/-!
# D2-05. Local cache with signed keys

Only a call on two banks of distinct edges is stored. There each optional
literal is present and the key is exactly (f, t2_f, g, t_q). The cursor
passed to a hit can differ from the ID of its stored output.
-/

namespace Db666.D2Geometry

open D2Incidence Theta2610Encoder KSignedSum D2Orientation

abbrev SecondCache := SecondCall → Option ℕ

structure SecondStep where
  out : Bit
  cache : SecondCache
  next : ℕ
  cnf : CNF
  effective : ℕ

namespace SecondCache

def empty : SecondCache := fun _ => none

def step (h : SecondCache) (c : Cut theta2610SimpleGraph) (idx : Edge → Fin 18)
    (p : SecondCall) (n : ℕ) : SecondStep :=
  if p.gated then
    match h p with
    | some j => ⟨.lit ⟨j,true⟩, h, n, [], j⟩
    | none => ⟨p.bit c idx n, fun k => if k = p then some n else h k, n+1, p.cnf c n, n⟩
  else ⟨p.bit c idx n,h,n,[],n⟩

variable {h : SecondCache} {p : SecondCall} {j : ℕ}
variable (c : Cut theta2610SimpleGraph) (idx : Edge → Fin 18)

theorem hit (gate : p.gated = true) (old : h p = some j) (n : ℕ) :
    step h c idx p n = ⟨.lit ⟨j,true⟩,h,n,[],j⟩ := by simp [step,gate,old]

theorem miss (gate : p.gated = true) (new : h p = none) (n : ℕ) :
    step h c idx p n =
    ⟨p.bit c idx n,fun k => if k = p then some n else h k,n+1,p.cnf c n,n⟩ := by
  simp [step,gate,new]

theorem direct (h : SecondCache) (gate : p.gated = false) (n : ℕ) :
    step h c idx p n = ⟨p.bit c idx n,h,n,[],n⟩ := by simp [step,gate]

theorem output (h : SecondCache) (p : SecondCall) (n : ℕ) :
    (step h c idx p n).out = p.bit c idx (step h c idx p n).effective := by
  cases gate : p.gated with
  | false => rw [direct c idx h gate]
  | true =>
    cases old : h p with
    | none => rw [miss c idx gate old]
    | some j => rw [hit c idx gate old]; exact (p.gate c idx gate j).1.symm

theorem stores (h : SecondCache) (gate : p.gated = true) (n : ℕ) :
    (step h c idx p n).cache p = some (step h c idx p n).effective := by
  cases old : h p <;> simp [step,gate,old]

theorem other (h : SecondCache) (n : ℕ) {k : SecondCall} (ne : k ≠ p) :
    (step h c idx p n).cache k = h k := by
  cases gate : p.gated <;> cases old : h p <;> simp [step,gate,old,ne]

theorem repeat_call (h : SecondCache) (gate : p.gated = true) (n m : ℕ) :
    let s := step h c idx p n
    step s.cache c idx p m = ⟨s.out,s.cache,m,[],s.effective⟩ := by
  dsimp only
  rw [hit c idx gate (stores c idx h gate n),output,(p.gate c idx gate _).1]

def Good (c : Cut theta2610SimpleGraph) (fn : Assign) (h : SecondCache) : Prop :=
  ∀ p j, h p = some j → p.gated = true ∧ (p.cnf c j).eval fn = true

variable {c : Cut theta2610SimpleGraph} {fn : Assign}

theorem good_empty (c : Cut theta2610SimpleGraph) (fn : Assign) : Good c fn empty := by
  simp [Good,empty]

theorem step_iff (good : Good c fn h) (p : SecondCall) (n : ℕ) :
    (step h c idx p n).cnf.eval fn = true ↔
      (p.cnf c (step h c idx p n).effective).eval fn = true := by
  cases gate : p.gated with
  | false => simp [direct c idx h gate,(p.direct c idx gate n).1]
  | true =>
    cases old : h p with
    | none => rw [miss c idx gate old]
    | some j => rw [hit c idx gate old]; exact ⟨fun _ => (good p j old).2,fun _ => rfl⟩

theorem Good.update (good : Good c fn h) {n : ℕ}
    (sat : (step h c idx p n).cnf.eval fn = true) : Good c fn (step h c idx p n).cache := by
  intro k j fs
  by_cases ne : k ≠ p
  · rw [other c idx h n ne] at fs
    exact good _ _ fs
  obtain rfl := not_ne_iff.mp ne
  cases gate : k.gated with
  | false => rw [direct c idx h gate] at fs; rw [← gate]; exact good _ _ fs
  | true =>
    rw [stores c idx h gate] at fs
    exact ⟨rfl,Option.some.inj fs ▸ (step_iff idx good k n).mp sat⟩

end SecondCache
end Db666.D2Geometry

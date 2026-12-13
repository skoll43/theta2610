import K13Ops

/-!
# K₁,₃. Sharing definitions in the encoder

The cache is indexed by the whole symbolic expression. Reissuing a
definition gives it a fresh name and leaves its old clauses satisfied.
Signs on a reference never need a new variable.
-/

namespace Db666.K13

open KSignedSum EncoderCircuit

structure Pool where
  next : Nat
  cache : Std.HashMap E Nat

def Pool.start (n : Nat) : Pool := ⟨n, ∅⟩

def Pool.add (b : Pool) (e : E) : Pool := ⟨b.next + 1, b.cache.insert e b.next⟩

def Pool.named (b : Pool) (e : E) : Lit := ⟨b.cache[e]?.getD 0,true⟩

def Pool.lit (b : Pool) : E → Lit
  | .neg x => (b.lit x).neg
  | .input l => if l.var < 1939 then l else b.named (.input l)
  | e => b.named e

def Pool.Has (b : Pool) : E → Prop
  | .neg x => b.Has x
  | .input l => l.var < 1939 ∨ E.input l ∈ b.cache
  | e => e ∈ b.cache

def Pool.Sub (b d : Pool) : Prop := ∀ e ∈ b.cache, e ∈ d.cache

structure Pool.Valid (a : Assign) (s : Sides) (b : Pool) (fn : Assign) : Prop where
  base : 1939 ≤ b.next
  keep : Agrees 1939 a fn
  known : ∀ (e : E) (i : Nat), b.cache[e]? = some i → i < b.next ∧ fn i = e.eval a s

variable {a fn : Assign} {s : Sides} {b d : Pool} {e : E}

theorem Pool.start_valid {n : Nat} (base : 1939 ≤ n) (keep : Agrees 1939 a fn) :
    (start n).Valid a s fn :=
  ⟨base, keep, by simp [start]⟩

theorem Pool.sub_add (b : Pool) (e : E) : b.Sub (b.add e) := by
  intro x hx
  simp [add,hx]

theorem Pool.Has.mono (h : b.Has e) (sub : b.Sub d) : d.Has e := by
  induction e with
  | neg x ih => exact ih h
  | input l => exact Or.imp_right (sub _) h
  | _ => exact sub _ h

theorem Pool.Valid.read (v : b.Valid a s fn) (h : b.Has e) :
    (b.lit e).var < b.next ∧ (b.lit e).eval fn = e.eval a s := by
  have aux (x : E) (hx : x ∈ b.cache) :
      (b.named x).var < b.next ∧ (b.named x).eval fn = x.eval a s := by
    have eq : b.cache[x]? = some b.cache[x] :=
      Std.HashMap.getElem?_eq_some_iff.mpr ⟨hx,rfl⟩
    obtain ⟨lo,val⟩ := v.known x _ eq
    simp [named, eq, lo, Lit.eval, val]
  induction e with
  | neg x ih =>
    obtain ⟨lo,val⟩ := ih h
    exact ⟨lo, by rw [lit, lit_eval_neg, val, E.eval]⟩
  | input l =>
    rw [lit]
    split
    · rename_i small
      exact ⟨small.trans_le v.base, by rw [Lit.eval, v.keep _ small]; rfl⟩
    · rename_i bad
      exact aux _ ((show l.var < 1939 ∨ E.input l ∈ b.cache from h).resolve_left bad)
  | _ => exact aux _ h

def Below (n : Nat) (cs : CNF) : Prop := ∀ c ∈ cs, ∀ l ∈ c, l.var < n

theorem Below.stable {n : Nat} {cs : CNF} {g : Assign} (h : Below n cs)
    (same : Agrees n fn g) : cs.eval g = cs.eval fn :=
  cnf_eval_congr _ _ _ (fun c hc l hl => same _ (h c hc l hl))

structure Block where
  pool : Pool
  cnf : CNF

abbrev Code := Pool → Block

def skip : Code := fun b => ⟨b,[]⟩

def seqC (x y : Code) : Code := fun b =>
  let r := x b
  let t := y r.pool
  ⟨t.pool, r.cnf ++ t.cnf⟩

infixr:60 " ≫ₖ " => seqC

structure Safe (a : Assign) (s : Sides) (b : Pool) (r : Block) : Prop where
  le : b.next ≤ r.pool.next
  sub : b.Sub r.pool
  run : ∀ fn, b.Valid a s fn → Below r.pool.next r.cnf ∧
    ∃ g, Agrees b.next fn g ∧ r.pool.Valid a s g ∧ r.cnf.eval g = true

theorem safe_skip (a : Assign) (s : Sides) (b : Pool) : Safe a s b (skip b) :=
  ⟨le_rfl, fun _ h => h, fun fn h => ⟨by simp [skip,Below], fn, fun _ _ => rfl,h,rfl⟩⟩

theorem Safe.seq {x y : Code} (h : Safe a s b (x b))
    (j : Safe a s (x b).pool (y (x b).pool)) : Safe a s b ((x ≫ₖ y) b) := by
  refine ⟨h.le.trans j.le,fun e he => j.sub e (h.sub e he),?_⟩
  intro f hf
  obtain ⟨lo,g,one,vg,sat⟩ := h.run f hf
  obtain ⟨lo',t,two,vt,done⟩ := j.run g vg
  refine ⟨?_,t,fun i hi => (two i (hi.trans_le h.le)).trans (one i hi),vt,
    (append_iff ..).mpr ⟨(lo.stable two).trans sat,done⟩⟩
  intro c hc l hl
  rcases List.mem_append.mp hc with left | right
  · exact (lo c left l hl).trans_le j.le
  · exact lo' c right l hl

def write (fn : Assign) (i : Nat) (v : Bool) : Assign :=
  fun j => if j = i then v else fn j

theorem Pool.Valid.add (v : b.Valid a s fn) (e : E) :
    (b.add e).Valid a s (write fn b.next (e.eval a s)) := by
  refine ⟨v.base.trans (Nat.le_succ _),?_,?_⟩
  · intro i hi
    simp [write, (hi.trans_le v.base).ne,v.keep _ hi]
  intro x i hi
  rw [Pool.add, Std.HashMap.getElem?_insert] at hi
  split at hi
  · rename_i eq
    obtain rfl := eq_of_beq eq
    obtain rfl := Option.some.inj hi
    exact ⟨Nat.lt_succ_self _,by simp [write]⟩
  obtain ⟨lt,val⟩ := v.known x i hi
  exact ⟨Nat.lt_succ_of_lt lt,by simp [write,lt.ne,val]⟩

end Db666.K13

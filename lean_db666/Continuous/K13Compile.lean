import K13Pool

/-!
# K₁,₃. A compiler for signed expression trees

A request first obtains any missing inputs. A cache hit allocates nothing,
unless a new definition was explicitly requested. A side is an independent
variable whose witness is supplied by the geometric interpretation.
-/

namespace Db666.K13

open KSignedSum EncoderCircuit

def E.deps : E → List E
  | .xor x y | .conj x y => [x,y]
  | .bank x y z => [x,y,z]
  | _ => []

def define (e : E) (b : Pool) : CNF :=
  match e with
  | .xor x y => gateClauses ⟨.xorGate, b.lit x, b.lit y, b.next⟩
  | .conj x y => gateClauses ⟨.andGate, b.lit x, b.lit y, b.next⟩
  | .bank x y o => KPortOrder.bankCNF (b.lit x) (b.lit y) (b.lit o) ⟨b.next,true⟩
  | _ => []

def issue (e : E) : Code := fun b => ⟨b.add e, define e b⟩

def request (fresh : Bool) (e : E) (prep : Code) : Code := fun b =>
  if !fresh && b.cache.contains e then skip b else (prep ≫ₖ issue e) b

def fetch : E → Bool → Code
  | .input l, _ => if l.var < 1939 then skip else request false (.input l) skip
  | .neg x, f => fetch x f
  | .xor x y, f => request f (.xor x y) (fetch x false ≫ₖ fetch y false)
  | .conj x y, f => request f (.conj x y) (fetch x false ≫ₖ fetch y false)
  | .bank x y o, f => request f (.bank x y o)
      (fetch x false ≫ₖ fetch y false ≫ₖ fetch o false)
  | .side p g i j z, f => request f (.side p g i j z) skip

def obtainAll : List E → Code
  | [] => skip
  | e :: es => fetch e false ≫ₖ obtainAll es

def test (q : Equation) : Code := fun b => ⟨b, q.emit b.lit⟩

def instruction : Op → Code
  | .get e => fetch e false
  | .fresh e => fetch e true
  | .check q => obtainAll q.inputs ≫ₖ test q

def compile : List Op → Code
  | [] => skip
  | o :: os => instruction o ≫ₖ compile os

variable {a fn : Assign} {s : Sides} {b : Pool} {e : E}

private theorem define_below (v : b.Valid a s fn)
    (h : ∀ x ∈ e.deps, b.Has x) : Below (b.next + 1) (define e b) := by
  have lo (x) (hx : x ∈ e.deps) := (v.read (h x hx)).1
  cases e <;> simp only [E.deps, List.forall_mem_cons, List.not_mem_nil, false_implies] at lo
  all_goals simp [Below, define, gateClauses, pythonAnd, tseitinXor2, KPortOrder.bankCNF,
    Lit.neg]
  all_goals omega

private theorem define_sat (v : b.Valid a s fn)
    (h : ∀ x ∈ e.deps, b.Has x) :
    (define e b).eval (write fn b.next (e.eval a s)) = true := by
  have read (x) (hx : x ∈ e.deps) :
      (b.lit x).eval (write fn b.next (e.eval a s)) = x.eval a s := by
    obtain ⟨lo,val⟩ := v.read (h x hx)
    rw [← val, Lit.eval, Lit.eval, write, ite_eq_right lo.ne]
  cases e with
  | input | neg | side => rfl
  | xor x y | conj x y =>
    rw [define,gateClauses_iff]
    simp only [E.deps, List.forall_mem_cons] at read
    rw [read.1,read.2.1]
    simp [write,gateValue,E.eval]
  | bank x y z =>
    rw [define,KPortOrder.bankCNF_iff]
    simp only [E.deps, List.forall_mem_cons] at read
    rw [read.1,read.2.1,read.2.2.1]
    simp [Lit.eval,write,E.eval]

theorem safe_issue (a : Assign) (s : Sides)
    (h : ∀ x ∈ e.deps, b.Has x) : Safe a s b (issue e b) := by
  refine ⟨Nat.le_succ _,b.sub_add e,fun fn v => ⟨define_below v h,
    write fn b.next (e.eval a s), ?_,v.add e,define_sat v h⟩⟩
  intro i hi
  simp [write,hi.ne]

private theorem safe_request {prep : Code} (f : Bool)
    (prepOk : Safe a s b (prep b))
    (ready : ∀ x ∈ e.deps, (prep b).pool.Has x) :
    Safe a s b (request f e prep b) ∧ e ∈ (request f e prep b).pool.cache := by
  unfold request
  split
  · rename_i hit
    exact ⟨safe_skip ..,by simp at hit; exact hit.2⟩
  · exact ⟨Safe.seq (y := issue e) prepOk (safe_issue _ _ ready),Std.HashMap.mem_insert_self⟩

theorem safe_fetch (a : Assign) (s : Sides) (e : E) (f : Bool) (b : Pool) :
    Safe a s b (fetch e f b) ∧ (fetch e f b).pool.Has e := by
  induction e generalizing b f with
  | input l =>
    rw [fetch, Pool.Has]
    split
    · exact ⟨safe_skip ..,Or.inl (by assumption)⟩
    · have h := safe_request (e := .input l) false (prep := skip)
        (safe_skip a s b) (by simp [E.deps])
      exact ⟨h.1,Or.inr h.2⟩
  | neg x ih => exact ih f b
  | side p g i j z =>
    rw [fetch,Pool.Has] <;> try (intros; contradiction)
    exact safe_request f (prep := skip) (safe_skip a s b) (by simp [E.deps])
  | xor x y hx hy | conj x y hx hy =>
    obtain ⟨u,hu⟩ := hx false b
    obtain ⟨v,hv⟩ := hy false (fetch x false b).pool
    rw [fetch,Pool.Has] <;> try (intros; contradiction)
    refine safe_request f (prep := fetch x false ≫ₖ fetch y false)
      (u.seq (y := fetch y false) v) ?_
    simp only [E.deps,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
    exact ⟨hu.mono v.sub,hv⟩
  | bank x y o hx hy ho =>
    obtain ⟨u,hu⟩ := hx false b
    obtain ⟨v,hv⟩ := hy false (fetch x false b).pool
    obtain ⟨w,hw⟩ := ho false (fetch y false (fetch x false b).pool).pool
    rw [fetch,Pool.Has] <;> try (intros; contradiction)
    refine safe_request f (prep := fetch x false ≫ₖ fetch y false ≫ₖ fetch o false)
      (u.seq (y := fetch y false ≫ₖ fetch o false) (v.seq (y := fetch o false) w)) ?_
    simp only [E.deps,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
    exact ⟨(hu.mono v.sub).mono w.sub,hv.mono w.sub,hw⟩

theorem safe_all (a : Assign) (s : Sides) (es : List E) (b : Pool) :
    Safe a s b (obtainAll es b) ∧ ∀ x ∈ es, (obtainAll es b).pool.Has x := by
  induction es generalizing b with
  | nil => exact ⟨safe_skip ..,by simp⟩
  | cons e es ih =>
    obtain ⟨u,hu⟩ := safe_fetch a s e false b
    obtain ⟨v,hv⟩ := ih (fetch e false b).pool
    rw [obtainAll,List.forall_mem_cons]
    exact ⟨u.seq (y := obtainAll es) v,hu.mono v.sub,hv⟩

theorem safe_test {q : Equation} (h : q.Holds a s)
    (ready : ∀ x ∈ q.inputs, b.Has x) : Safe a s b (test q b) := by
  refine ⟨le_rfl,fun _ k => k,fun fn v => ?_⟩
  have read x hx := v.read (ready x hx)
  exact ⟨q.emit_below b.lit (fun x hx => (read x hx).1),fn,fun _ _ => rfl,v,
    (q.emit_iff b.lit (fun x hx => (read x hx).2)).mpr h⟩

theorem safe_instruction {op : Op} (h : op.Holds a s) (b : Pool) :
    Safe a s b (instruction op b) := by
  cases op with
  | get e => exact (safe_fetch a s e false b).1
  | fresh e => exact (safe_fetch a s e true b).1
  | check q =>
    obtain ⟨u,hu⟩ := safe_all a s q.inputs b
    exact u.seq (y := test q) (safe_test h hu)

theorem safe_compile {os : List Op} (h : ∀ o ∈ os, o.Holds a s) (b : Pool) :
    Safe a s b (compile os b) := by
  induction os generalizing b with
  | nil => exact safe_skip ..
  | cons o os ih =>
    rw [List.forall_mem_cons] at h
    exact (safe_instruction h.1 b).seq (y := compile os) (ih h.2 _)

end Db666.K13

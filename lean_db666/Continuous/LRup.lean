import Db666Verify.Theta2610CubeCover293

/-!
# A binary clause index for kernel reduction of RUP traces

The low bits of the local clause identifier select the path in the trie.
An entry at a node is read only when the remaining identifier is zero.
The soundness invariant is that every stored clause is satisfied.
It also applies when a proof step overwrites a clause identifier.
-/

namespace Db666.ThetaT.LRup

private inductive Trie where
  | empty
  | node (here : Option Clause) (left right : Trie)

namespace Trie

private def branch (put : Nat → Trie → Trie) (c : Clause) (k : Nat) (here : Option Clause)
    (left right : Trie) : Trie :=
  if k == 0 then .node (some c) left right
  else if k % 2 == 0 then .node here (put (k / 2) left) right
  else .node here left (put (k / 2) right)

private def put (c : Clause) : Nat → Nat → Trie → Trie
  | 0, _, t => t
  | n + 1, k, .empty => branch (put c n) c k none .empty .empty
  | n + 1, k, .node v l r => branch (put c n) c k v l r

private def insert (t : Trie) (id : Nat) (c : Clause) : Trie :=
  put c (id + 1) id t

private def get : Trie → Nat → Option Clause
  | .empty, _ => none
  | .node v l r, k =>
    if k == 0 then v
    else if k % 2 == 0 then get l (k / 2)
    else get r (k / 2)

private def Sat (a : Assign) : Trie → Prop
  | .empty => True
  | .node v l r => (∀ c, v = some c → c.eval a = true) ∧ Sat a l ∧ Sat a r

variable {a : Assign} {t : Trie} {c : Clause}

private theorem insert_sat (ht : t.Sat a) (id : Nat) (hc : c.eval a = true) :
    (t.insert id c).Sat a := by
  suffices aux : ∀ n k : Nat, ∀ b : Trie, b.Sat a → (put c n k b).Sat a from
    aux _ _ t ht
  intro n
  induction n with
  | zero => exact fun _ _ h => h
  | succ n ih =>
    intro k b hb
    have step (v : Option Clause) (l r : Trie) (ok : (node v l r).Sat a) :
        (branch (put c n) c k v l r).Sat a := by
      obtain ⟨hv, hl, hr⟩ := ok
      unfold branch
      split
      · exact ⟨fun d eq => Option.some.inj eq ▸ hc, hl, hr⟩
      split
      · exact ⟨hv, ih _ _ hl, hr⟩
      · exact ⟨hv, hl, ih _ _ hr⟩
    cases b with
    | empty => exact step none .empty .empty (by simp [Sat])
    | node v l r => exact step v l r hb

private theorem get_sat (ht : t.Sat a) {k : Nat} (h : t.get k = some c) :
    c.eval a = true := by
  induction t generalizing k with
  | empty => simp [get] at h
  | node v l r il ir =>
    obtain ⟨hv, hl, hr⟩ := ht
    rw [get] at h
    split at h
    · exact hv _ h
    split at h
    · exact il hl h
    · exact ir hr h

end Trie

private def index : ClauseDB → Trie
  | [] => .empty
  | (id, c) :: db => (index db).insert id c

private theorem index_sat {a : Assign} {db : ClauseDB} (h : dbEval a db = true) :
    (index db).Sat a := by
  induction db with
  | nil => trivial
  | cons p db ih =>
    obtain ⟨id, c⟩ := p
    simp only [dbEval, List.all_cons, Bool.and_eq_true] at h
    exact Trie.insert_sat (ih h.2) id h.1

/-- Opposite polarities occupy adjacent bit positions. -/
private def key (l : Lit) := 2 * l.var + (if l.pol then 1 else 0)

private theorem key_inj {x y : Lit} (h : key x = key y) : x = y := by
  rcases x with ⟨i,b⟩
  rcases y with ⟨j,d⟩
  cases b <;> cases d <;> simp [key] at * <;> omega

private def push (s : Nat) (u : Lit) := s ||| (1 <<< key u)

private def Marks (a : Assign) (s : Nat) : Prop :=
  ∀ u : Lit, s.testBit (key u) = true → u.eval a = true

private theorem push_sound {a : Assign} {s : Nat} (h : Marks a s) {u : Lit} (hu : u.eval a = true) :
    Marks a (push s u) := by
  intro l hl
  rw [push, Nat.testBit_or, Nat.one_shiftLeft, Nat.testBit_two_pow, Bool.or_eq_true] at hl
  rcases hl with old | eq
  · exact h l old
  · exact key_inj (of_decide_eq_true eq) ▸ hu

private def start : Clause → Nat
  | [] => 0
  | l :: c => push (start c) l.neg

private theorem start_sound {a : Assign} {c : Clause} (h : c.eval a ≠ true) : Marks a (start c) := by
  induction c with
  | nil => intro u hu; simp [start] at hu
  | cons l c ih =>
    simp only [Clause.eval, List.any_cons, ne_eq, Bool.or_eq_true, not_or] at h
    exact push_sound (ih h.2) (by rw [lit_eval_neg, Bool.not_eq_true']; exact Bool.eq_false_iff.mpr h.1)

private def remains (s : Nat) (u : Lit) : Bool := !s.testBit (key u.neg)

private theorem survives {a : Assign} {s : Nat} {c : Clause}
    (hc : c.eval a = true) (hs : Marks a s) :
    ∃ l ∈ c.filter (remains s), l.eval a = true := by
  obtain ⟨l,mem,good⟩ := List.any_eq_true.mp hc
  refine ⟨l,List.mem_filter.mpr ⟨mem,?_⟩,good⟩
  unfold remains
  rw [Bool.not_eq_true']
  apply Bool.eq_false_iff.mpr
  intro h
  have hl := hs l.neg h
  simp [lit_eval_neg,good] at hl

/-- Each hint either gives a conflict or adds one forced literal. -/
private def conflict (t : Trie) (units : Nat) : List Nat → Bool
  | [] => false
  | k :: hints =>
    match t.get k with
    | none => false
    | some c =>
      match c.filter (remains units) with
      | [] => true
      | [u] => conflict t (push units u) hints
      | _ => false

private theorem conflict_sound {t : Trie} {a : Assign} (ht : t.Sat a)
    (units : Nat) (hints : List Nat) (ok : conflict t units hints = true)
    (hu : Marks a units) : False := by
  induction hints generalizing units with
  | nil => contradiction
  | cons k hints ih =>
    rw [conflict] at ok
    cases get : t.get k with
    | none => simp [get] at ok
    | some c =>
      obtain ⟨l, mem, good⟩ := survives (Trie.get_sat ht get) hu
      rw [get] at ok
      cases left : c.filter (remains units) with
      | nil => exact List.not_mem_nil (left ▸ mem : l ∈ [])
      | cons u tail =>
        rw [left] at mem
        cases tail with
        | nil =>
          have eq : l = u := List.mem_singleton.mp mem
          apply ih (push units u) (by simpa only [left] using ok)
          exact push_sound hu (eq ▸ good)
        | cons _ _ => simp only [left, Bool.false_eq_true] at ok

private theorem consequence {t : Trie} {a : Assign} (ht : t.Sat a)
    {c : Clause} {hints : List Nat} (ok : conflict t (start c) hints = true) :
    c.eval a = true := by
  apply Decidable.byContradiction
  intro bad
  exact conflict_sound ht _ hints ok (start_sound bad)

private def run (t : Trie) : List LratStep → Bool
  | [] => false
  | .addRup id c hints :: rest =>
    conflict t (start c) hints && (c.isEmpty || run (t.insert id c) rest)
  | _ :: _ => false

private theorem run_sound {a : Assign} {t : Trie} (ht : t.Sat a)
    {steps : List LratStep} (ok : run t steps = true) : False := by
  induction steps generalizing t with
  | nil => contradiction
  | cons step steps ih =>
    cases step with
    | delete _ | addRat _ _ _ _ _ => contradiction
    | addRup id c hints =>
      rw [run, Bool.and_eq_true, Bool.or_eq_true] at ok
      have hc := consequence ht ok.1
      rcases ok.2 with empty | tail
      · rw [List.isEmpty_iff.mp empty] at hc
        contradiction
      exact ih (Trie.insert_sat ht id hc) tail

/-- Check RUP additions up to a verified empty clause. A missing hint,
a non-unit propagation, or a different step kind makes this check fail. -/
def check (db : ClauseDB) (steps : List LratStep) : Bool := run (index db) steps

theorem check_sound (db : ClauseDB) (steps : List LratStep) (ok : check db steps = true) :
    ∀ a, dbEval a db = true → False :=
  fun _ sat => run_sound (index_sat sat) ok

/-! A proof segment can finish before the empty clause. Keep a record of
all checked conclusions so a later segment can import just the ones it uses.
This check never accepts an unsupported step or skips a suffix. -/

private def derive (t : Trie) : List LratStep → Bool
  | [] => true
  | .addRup id c hints :: rest =>
    conflict t (start c) hints && derive (t.insert id c) rest
  | _ :: _ => false

def outputs : List LratStep → ClauseDB
  | [] => []
  | .addRup id c _ :: rest => (id,c) :: outputs rest
  | _ :: _ => []

private theorem derive_sat {t : Trie} {steps : List LratStep} {a : Assign}
    (ht : t.Sat a) (ok : derive t steps = true) : dbEval a (outputs steps) = true := by
  induction steps generalizing t with
  | nil => rfl
  | cons s steps ih =>
    cases s with
    | delete _ | addRat _ _ _ _ _ => contradiction
    | addRup id c hints =>
      rw [derive, Bool.and_eq_true] at ok
      have hc := consequence ht ok.1
      exact Bool.and_eq_true_iff.mpr ⟨hc,ih (Trie.insert_sat ht id hc) ok.2⟩

def segment (db : ClauseDB) (steps : List LratStep) : Bool := derive (index db) steps

theorem segment_sound {db : ClauseDB} {steps : List LratStep} {a : Assign}
    (ok : segment db steps = true) (sat : dbEval a db = true) :
    dbEval a (outputs steps) = true :=
  derive_sat (index_sat sat) ok

end Db666.ThetaT.LRup

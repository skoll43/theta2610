import Db666Verify.SatEncodingSoundness

/-!
Signed intersection counts in K2 and D2. This is the clause order of
`TKEncoder._encode_signed_sum_eq_diff`. A guard fires when all its literals
are false. A constant is never encoded by variable zero.
-/

namespace Db666.KSignedSum

inductive Bit where
  | const (b : Bool)
  | lit (l : Lit)

def Bit.eval (a : Assign) : Bit → Bool
  | .const b => b
  | .lit l => l.eval a

def Bit.neg : Bit → Bit
  | .const b => .const (!b)
  | .lit l => .lit l.neg

@[simp] theorem Bit.eval_neg (a : Assign) (b : Bit) :
    b.neg.eval a = !b.eval a := by
  cases b <;> simp [Bit.eval, Bit.neg, lit_eval_neg]

/-- Missing activation means the crossing is unconditional. -/
structure Term where
  act : Option Lit
  pos : Lit

def Term.active (a : Assign) (t : Term) : Bool :=
  match t.act with
  | none => true
  | some l => l.eval a

def Term.value (a : Assign) (t : Term) : Int :=
  if t.active a then (if t.pos.eval a then 1 else -1) else 0

/-- Fold constants in one disjunction, retaining the empty clause if all
    entries are false and dropping the clause if any entry is true. -/
def emit (g : Clause) : List Bit → CNF
  | [] => [g]
  | .const true :: _ => []
  | .const false :: bs => emit g bs
  | .lit l :: bs => emit (g ++ [l]) bs

theorem emit_eval (a : Assign) (g : Clause) (bs : List Bit) :
    (emit g bs).eval a = (g.eval a || bs.any (Bit.eval a)) := by
  induction bs generalizing g with
  | nil => simp [emit, CNF.eval]
  | cons b bs ih =>
    cases b with
    | const v =>
      cases v
      · simp [emit, Bit.eval, ih]
      · simp [emit, Bit.eval, CNF.eval]
    | lit l => simp [emit, ih, Bit.eval, Clause.eval, List.any_append, Bool.or_assoc]

/-- Outside -1, 0, 1 no difference of two bits is possible. -/
def rhs (g : Clause) (v : Int) (b₁ b₂ : Bit) : CNF :=
  if v = 1 then emit g [b₁] ++ emit g [b₂.neg]
  else if v = -1 then emit g [b₁.neg] ++ emit g [b₂]
  else if v = 0 then emit g [b₁.neg, b₂] ++ emit g [b₁, b₂.neg]
  else [g]

theorem append_iff (a : Assign) (f h : CNF) :
    (f ++ h).eval a = true ↔ f.eval a = true ∧ h.eval a = true := by
  simp [CNF.eval, List.all_append]

theorem rhs_iff (a : Assign) (g : Clause) (v : Int) (b₁ b₂ : Bit) :
    (rhs g v b₁ b₂).eval a = true ↔
      (g.eval a = false → (↑(b₁.eval a).toNat : Int) - ↑(b₂.eval a).toNat = v) := by
  have single : CNF.eval a [g] = g.eval a := by simp [CNF.eval]
  unfold rhs
  repeat' split
  all_goals
    simp only [append_iff, emit_eval, Bit.eval_neg, List.any_cons, List.any_nil, single] <;>
    cases g.eval a <;> cases b₁.eval a <;> cases b₂.eval a <;>
    simp [Bool.toNat] <;> omega

/-- The listed guard is all false exactly for the indicated signed value.
    Omit zero if activation is unconditional. -/
def choices (t : Term) : List (Clause × Int) :=
  match t.act with
  | none => [([t.pos], -1), ([t.pos.neg], 1)]
  | some l => [([l.neg, t.pos], -1), ([l], 0), ([l.neg, t.pos.neg], 1)]

/-- Every assignment selects exactly the effective value, including when
    several inputs are the same literal or complementary literals. -/
theorem choice_iff (a : Assign) (t : Term) (v : Int) :
    (∃ g, (g, v) ∈ choices t ∧ g.eval a = false) ↔ v = t.value a := by
  rcases t with ⟨_|l, p⟩
  · simp [choices, Term.value, Term.active, or_and_right, exists_or, and_assoc,
      Clause.eval, lit_eval_neg]
    cases p.eval a <;> simp
  · simp [choices, Term.value, Term.active, or_and_right, exists_or, and_assoc,
      Clause.eval, lit_eval_neg]
    by_cases hl : l.eval a = true <;> by_cases hp : p.eval a = true <;> simp_all

def rows : List Term → List (Clause × Int)
  | [] => [([], 0)]
  | t :: ts => (choices t).flatMap fun (g, v) =>
      (rows ts).map fun (h, w) => (g ++ h, v + w)

theorem row_iff (a : Assign) (ts : List Term) (s : Int) :
    (∃ g, (g, s) ∈ rows ts ∧ g.eval a = false) ↔ s = (ts.map (Term.value a)).sum := by
  induction ts generalizing s with
  | nil => simp [rows, Clause.eval, and_assoc]
  | cons t ts ih =>
    constructor
    · rintro ⟨g, hg, hfalse⟩
      obtain ⟨⟨p, v⟩, hp, h⟩ := List.mem_flatMap.mp hg
      obtain ⟨⟨q, w⟩, hq, he⟩ := List.mem_map.mp h
      change (p ++ q, v + w) = (g, s) at he
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
      have hf : p.eval a = false ∧ q.eval a = false := by
        simpa [Clause.eval, List.any_append] using hfalse
      rw [(choice_iff a t v).mp ⟨p, hp, hf.1⟩, (ih w).mp ⟨q, hq, hf.2⟩]
      simp
    · rintro rfl
      obtain ⟨p, hp, hfp⟩ := (choice_iff a t _).mpr rfl
      obtain ⟨q, hq, hfq⟩ := (ih _).mpr rfl
      refine ⟨p ++ q, List.mem_flatMap.mpr ⟨_, hp, List.mem_map.mpr ⟨_, hq, ?_⟩⟩, ?_⟩
      · simp
      · simp only [Clause.eval, List.any_append] at hfp hfq ⊢
        simp [hfp, hfq]

theorem blocks_iff {α : Type} (a : Assign) (xs : List α) (f : α → CNF) :
    CNF.eval a (xs.flatMap f) = true ↔ ∀ x ∈ xs, (f x).eval a = true := by
  induction xs with
  | nil => simp [CNF.eval]
  | cons x xs ih => simp only [List.flatMap_cons, append_iff, ih, List.forall_mem_cons]

/-- Direct enumeration, called on at most two terms by K, with an optional
    outer guard for chord–leg constraints in D2. -/
def direct (g : Clause) (ts : List Term) (b₁ b₂ : Bit) : CNF :=
  (rows ts).flatMap fun (h, v) => rhs (g ++ h) v b₁ b₂

theorem direct_iff (a : Assign) (g : Clause) (ts : List Term) (b₁ b₂ : Bit) :
    (direct g ts b₁ b₂).eval a = true ↔
      (g.eval a = false → (ts.map (Term.value a)).sum =
        (↑(b₁.eval a).toNat : Int) - ↑(b₂.eval a).toNat) := by
  rw [direct, blocks_iff]
  constructor
  · intro h hg
    obtain ⟨p, hp, hfp⟩ := (row_iff a ts _).mpr rfl
    apply Eq.symm
    apply (rhs_iff a (g ++ p) _ b₁ b₂).mp (h _ hp)
    simp only [Clause.eval, List.any_append] at hg hfp ⊢
    simp [hg, hfp]
  · rintro h ⟨p, v⟩ hp
    apply (rhs_iff a (g ++ p) v b₁ b₂).mpr
    intro hf
    have hf' : g.eval a = false ∧ p.eval a = false := by
      simpa [Clause.eval, List.any_append] using hf
    exact (h hf'.1).symm.trans ((row_iff a ts v).mp ⟨p, hp, hf'.2⟩).symm

end Db666.KSignedSum

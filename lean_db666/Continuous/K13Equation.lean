import K13Base

/-!
# K₁,₃. Guarded signed equations

The orientation product first discards constant factors, retaining
their combined sign. Each pair of live factors requests a positive XOR
gate and uses its complement as the product. The signed equation itself
consumes no additional variables.
-/

namespace Db666.K13

open KSignedSum D2Pair

/-- The requests and signed result of the encoder's three-factor fold. -/
def factors (δ ε : B) (σ : E) : List E × E :=
  match δ, ε with
  | .const b, .const c => ([], if b == c then σ else σ.neg)
  | .wire x, .const b | .const b, .wire x =>
    let u := E.xor x σ
    ([u], if b then u.neg else u)
  | .wire x, .wire y =>
    let u := E.xor x y
    let v := E.xor u.neg σ
    ([u, v], v.neg)

theorem factors_sign (a : Assign) (s : Sides) (δ ε : B) (σ : E) :
    sign ((factors δ ε σ).2.eval a s) =
      sign (δ.eval a s) * sign (ε.eval a s) * sign (σ.eval a s) := by
  rcases δ with ⟨_ | _⟩ | x <;> rcases ε with ⟨_ | _⟩ | y <;>
    simp [factors, B.eval, E.eval]
  all_goals try cases x.eval a s
  all_goals try cases y.eval a s
  all_goals cases σ.eval a s <;> rfl

def B.encode (l : E → Lit) : B → Bit
  | .const b => .const b
  | .wire e => .lit (l e)

namespace Equation

private def terms (l : E → Lit) : Option (E × E) → List Term
  | none => []
  | some (act, pos) => [⟨some (l act), l pos⟩]

def emit (l : E → Lit) (q : Equation) : CNF :=
  direct (q.guard.map l) (terms l q.term) (q.x.encode l) (q.y.encode l)

variable {a fn : Assign} {s : Sides} {n : ℕ}

private theorem guard_eval (l : E → Lit) (guard : List E)
    (read : ∀ e ∈ guard, (l e).eval fn = e.eval a s) :
    Clause.eval fn (guard.map l) = guard.any (E.eval a s) := by
  apply Bool.eq_iff_iff.mpr
  rw [Clause.eval, List.any_map, List.any_eq_true, List.any_eq_true]
  exact exists_congr fun e => and_congr_right fun he => by rw [Function.comp_apply, read e he]

private theorem bit_eval (l : E → Lit) (b : B)
    (read : ∀ e ∈ b.inputs, (l e).eval fn = e.eval a s) :
    (b.encode l).eval fn = b.eval a s := by
  cases b with
  | const => rfl
  | wire e => exact read e List.mem_cons_self

private theorem terms_eval (l : E → Lit) (t : Option (E × E))
    (read : ∀ e ∈ t.toList.flatMap (fun u => [u.1, u.2]), (l e).eval fn = e.eval a s) :
    ((terms l t).map (Term.value fn)).sum = value a s t := by
  rcases t with _ | ⟨act, pos⟩
  · rfl
  have ha := read act (by simp)
  have hp := read pos (by simp)
  simp [terms, Term.value, Term.active, value, ha, hp, sign]

/-- Agreement is needed only at expressions actually read by this row. -/
theorem emit_iff (l : E → Lit) (q : Equation)
    (read : ∀ e ∈ q.inputs, (l e).eval fn = e.eval a s) :
    (q.emit l).eval fn = true ↔ q.Holds a s := by
  simp only [inputs, List.forall_mem_append] at read
  obtain ⟨⟨⟨guard, x⟩, y⟩, term⟩ := read
  rw [emit, direct_iff, guard_eval l q.guard guard, bit_eval l q.x x, bit_eval l q.y y,
    terms_eval l q.term term, Holds]
  simp only [List.any_eq_false, Bool.not_eq_true]

private theorem bit_below (l : E → Lit) (b : B)
    (low : ∀ e ∈ b.inputs, (l e).var < n) : (b.encode l).below n := by
  cases b with
  | const => trivial
  | wire e => exact low e List.mem_cons_self

private theorem terms_below (l : E → Lit) (t : Option (E × E))
    (low : ∀ e ∈ t.toList.flatMap (fun u => [u.1, u.2]), (l e).var < n) :
    ∀ u ∈ terms l t, u.below n := by
  rcases t with _ | ⟨act, pos⟩
  · simp [terms]
  have ha := low act (by simp)
  have hp := low pos (by simp)
  simp [terms, Term.below, ha, hp]

theorem emit_below (l : E → Lit) (q : Equation)
    (low : ∀ e ∈ q.inputs, (l e).var < n) :
    ∀ c ∈ q.emit l, ∀ k ∈ c, k.var < n := by
  simp only [inputs, List.forall_mem_append] at low
  obtain ⟨⟨⟨guard, x⟩, y⟩, term⟩ := low
  exact D2Geometry.direct_below (List.forall_mem_map.mpr guard) (terms_below l q.term term)
    (bit_below l q.x x) (bit_below l q.y y)

end Equation
end Db666.K13

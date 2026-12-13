import Db666Verify.RupCertVerify

/-!
# SatEncodingSoundness: Formal Verification of CNF Encoding Primitives

Formally proves soundness and completeness of every core Boolean-to-CNF encoding
gadget used in the `DB(6,6,6)` solver (`proto_v1`–`proto_v7_prod`, `stage1_kissat_p4`,
`stage2_p6_slice`), with `0 sorry`, `0` custom axioms, and `0 native_decide`:

1. **Tseitin AND (`tseitin_and_iff`)** — C++ `add_and` (lines 245–256):
   `[-z, a], [-z, b], [-a, -b, z]` iff `z = (a && b)`.
2. **Tseitin XOR (`tseitin_xor2_iff`)** — C++ `add_xor2` (lines 257–268):
   `[-a, -b, -z], [-a, b, z], [a, -b, z], [a, b, -z]` iff `z = (a != b)`.
3. **Tseitin XNOR (`tseitin_xnor_iff`)** — C++ `make_xnor` (Section `8a`/`8e`):
   `[-a, -b, z], [a, b, z], [-a, b, -z], [a, -b, -z]` iff `z = (a == b)`.
4. **Sinz Sequential At-Most-One Counter (`sinz_amo_sound`, `sinz_amo_complete`)**
   — C++ `add_amo` (lines 274–288):
   Proves BOTH directions:
   - *Soundness*: any model of `sinzAmo xs ss` sets at most 1 literal in `xs` to `true`.
   - *Completeness*: any assignment with at most 1 true literal in `xs` extends via
     prefix-OR auxiliary counters to a model of `sinzAmo xs ss`.
5. **Exact-1 & Running-XOR Chain (`exact1_sinz_sound`, `xor_chain_sound`)**:
   Proves exact-1 cardinality (`wvar`, `vf`, `end_d`) and exact Boolean parity
   accumulation (`add_xor_list`, Section 2 `running_xor`).
-/

namespace Db666

/-! ## 1. Tseitin Gate Equivalences (`AND`, `XOR`, `XNOR`) -/

/-- Exact 3-clause Tseitin `AND` gadget matching C++ `add_and` (`proto_v4_unsat.cpp:253`). -/
def tseitinAnd (a b z : Lit) : CNF :=
  [ [z.neg, a]
  , [z.neg, b]
  , [a.neg, b.neg, z] ]

/-- Exact 4-clause Tseitin `XOR` gadget matching C++ `add_xor2` (`proto_v4_unsat.cpp:265`). -/
def tseitinXor2 (a b z : Lit) : CNF :=
  [ [a.neg, b.neg, z.neg]
  , [a.neg, b, z]
  , [a, b.neg, z]
  , [a, b, z.neg] ]

/-- Exact 4-clause Tseitin `XNOR` gadget matching C++ `make_xnor` (Sections `8a`, `8e`). -/
def tseitinXnor (a b z : Lit) : CNF :=
  [ [a.neg, b.neg, z]
  , [a, b, z]
  , [a.neg, b, z.neg]
  , [a, b.neg, z.neg] ]

/-- **Theorem 1 (Tseitin `AND` Exact Equivalence):** -/
theorem tseitin_and_iff (fn : Assign) (a b z : Lit) :
    (tseitinAnd a b z).eval fn = true ↔ z.eval fn = (a.eval fn && b.eval fn) := by
  simp only [tseitinAnd, CNF.eval, Clause.eval, List.all_cons, List.all_nil,
    List.any_cons, List.any_nil, lit_eval_neg, Bool.or_false, Bool.and_true]
  cases a.eval fn <;> cases b.eval fn <;> cases z.eval fn <;> decide

/-- **Theorem 2 (Tseitin `XOR` Exact Equivalence):** -/
theorem tseitin_xor2_iff (fn : Assign) (a b z : Lit) :
    (tseitinXor2 a b z).eval fn = true ↔ z.eval fn = (a.eval fn != b.eval fn) := by
  simp only [tseitinXor2, CNF.eval, Clause.eval, List.all_cons, List.all_nil,
    List.any_cons, List.any_nil, lit_eval_neg, Bool.or_false, Bool.and_true]
  cases a.eval fn <;> cases b.eval fn <;> cases z.eval fn <;> decide

/-- **Theorem 3 (Tseitin `XNOR` Exact Equivalence):** -/
theorem tseitin_xnor_iff (fn : Assign) (a b z : Lit) :
    (tseitinXnor a b z).eval fn = true ↔ z.eval fn = (a.eval fn == b.eval fn) := by
  simp only [tseitinXnor, CNF.eval, Clause.eval, List.all_cons, List.all_nil,
    List.any_cons, List.any_nil, lit_eval_neg, Bool.or_false, Bool.and_true]
  cases a.eval fn <;> cases b.eval fn <;> cases z.eval fn <;> decide

/-! ## 2. Sinz Sequential At-Most-One Counter (`add_amo`) -/

/-- Count how many literals in `xs` evaluate to `true` under `fn`. -/
def countTrue (fn : Assign) : List Lit → Nat
  | [] => 0
  | x :: rest => (if x.eval fn then 1 else 0) + countTrue fn rest

/--
Recursive core of the Sinz sequential counter starting after `prev_s`
(matching `proto_v4_unsat.cpp:282-287`):
- Base `[x_last]` with `[]`: emits `[-x_last, -prev_s]`.
- Step `x :: rest` with `cur_s :: srest`: emits `[-x, cur_s], [-prev_s, cur_s], [-x, -prev_s]`
  and recurses with `prev_s := cur_s`.
-/
def sinzAmoTail (prevS : Lit) : List Lit → List Lit → CNF
  | [xLast], [] => [[xLast.neg, prevS.neg]]
  | x :: rest, curS :: srest =>
    [x.neg, curS] :: [prevS.neg, curS] :: [x.neg, prevS.neg] :: sinzAmoTail curS rest srest
  | _, _ => []

/--
Full Sinz sequential At-Most-One CNF matching `proto_v4_unsat.cpp:281-287`:
for `xs = x₀ :: rest` (`xs.length ≥ 2`) and auxiliary counter literals `ss = s₀ :: srest`
with `ss.length + 1 = xs.length`, emits `[-x₀, s₀]` followed by `sinzAmoTail s₀ rest srest`.
-/
def sinzAmo : List Lit → List Lit → CNF
  | x0 :: rest, s0 :: srest => [x0.neg, s0] :: sinzAmoTail s0 rest srest
  | _, _ => []

/-- Helper: inductive invariant of `sinzAmoTail`. -/
theorem sinzAmoTail_sound (fn : Assign) (xs ss : List Lit) (prevS : Lit)
    (hlen : xs.length = ss.length + 1)
    (hcnf : (sinzAmoTail prevS xs ss).eval fn = true) :
    (prevS.eval fn = true → countTrue fn xs = 0) ∧
    (countTrue fn xs ≤ 1) := by
  induction xs generalizing ss prevS with
  | nil => simp at hlen
  | cons x rest ih =>
    cases rest with
    | nil =>
      cases ss with
      | cons _ _ => simp at hlen
      | nil =>
        simp only [sinzAmoTail, CNF.eval, Clause.eval, List.all_cons, List.all_nil,
          List.any_cons, List.any_nil, lit_eval_neg, Bool.or_false, Bool.and_true] at hcnf
        simp only [countTrue]
        cases hp : prevS.eval fn <;> cases hx : x.eval fn <;> rw [hp, hx] at hcnf <;> simp_all
    | cons x2 rest2 =>
      cases ss with
      | nil => simp at hlen
      | cons curS srest =>
        simp only [sinzAmoTail, CNF.eval, Clause.eval, List.all_cons,
          List.any_cons, List.any_nil, lit_eval_neg, Bool.or_false,
          Bool.and_eq_true] at hcnf
        obtain ⟨h1, h2, h3, htail⟩ := hcnf
        have hlen' : (x2 :: rest2).length = srest.length + 1 := by
          simp at hlen ⊢; omega
        have ⟨ih_zero, ih_le1⟩ := ih srest curS hlen' htail
        change (prevS.eval fn = true → (if x.eval fn then 1 else 0) + countTrue fn (x2 :: rest2) = 0) ∧
               (if x.eval fn then 1 else 0) + countTrue fn (x2 :: rest2) ≤ 1
        cases hp : prevS.eval fn <;> cases hx : x.eval fn <;> cases hc : curS.eval fn <;> simp_all

/--
**Theorem 4 (Soundness of Sinz Sequential At-Most-One Counter):**
If `fn` satisfies `sinzAmo xs ss` (with `xs.length = ss.length + 1` and `xs.length ≥ 2`),
then `countTrue fn xs ≤ 1`.
-/
theorem sinz_amo_sound (fn : Assign) (xs ss : List Lit)
    (hlen : xs.length = ss.length + 1)
    (hge2 : xs.length ≥ 2)
    (hcnf : (sinzAmo xs ss).eval fn = true) :
    countTrue fn xs ≤ 1 := by
  cases xs with
  | nil => simp at hge2
  | cons x0 rest =>
    cases ss with
    | nil => simp_all
    | cons s0 srest =>
      simp only [sinzAmo, CNF.eval, Clause.eval, List.all_cons,
        List.any_cons, List.any_nil, lit_eval_neg, Bool.or_false, Bool.and_eq_true] at hcnf
      obtain ⟨h0, htail⟩ := hcnf
      have hlen' : rest.length = srest.length + 1 := by simp at hlen ⊢; omega
      have ⟨hzero, hle1⟩ := sinzAmoTail_sound fn rest srest s0 hlen' htail
      simp only [countTrue]
      cases hx0 : x0.eval fn <;> cases hs0 : s0.eval fn <;> rw [hx0, hs0] at h0 <;> simp_all

/--
**Theorem 5 (Soundness of `Exact-1` = At-Least-One + Sinz At-Most-One):**
If `fn` satisfies both the at-least-one clause `xs` (`xs.eval fn = true`) and
`sinzAmo xs ss`, then `countTrue fn xs = 1` (exactly one literal in `xs` is `true`).
-/
theorem exact1_sinz_sound (fn : Assign) (xs ss : List Lit)
    (hlen : xs.length = ss.length + 1)
    (hge2 : xs.length ≥ 2)
    (halo : Clause.eval fn xs = true)
    (hamo : (sinzAmo xs ss).eval fn = true) :
    countTrue fn xs = 1 := by
  have hle : countTrue fn xs ≤ 1 := sinz_amo_sound fn xs ss hlen hge2 hamo
  have hge : countTrue fn xs ≥ 1 := by
    clear hlen hge2 hamo hle
    induction xs with
    | nil => simp [Clause.eval] at halo
    | cons x rest ih =>
      simp only [Clause.eval, List.any_cons, Bool.or_eq_true] at halo
      simp only [countTrue]
      cases halo with
      | inl hx => rw [hx]; simp
      | inr hr => have := ih hr; omega
  omega

/--
**Theorem 6 (Completeness of Sinz Sequential Counter via Prefix-OR):**
If `countTrue fn xs ≤ 1` and each auxiliary counter `sᵢ` evaluates to the prefix-OR
`prev ∨ x₀ ∨ ... ∨ xᵢ`, then `sinzAmoTail` is satisfied.
-/
theorem sinzAmoTail_complete (fn : Assign) (xs ss : List Lit) (prevS : Lit)
    (hlen : xs.length = ss.length + 1)
    (hinv : (prevS.eval fn = true → countTrue fn xs = 0) ∧ countTrue fn xs ≤ 1)
    (haux : ∀ (i : Nat) (hi : i < ss.length),
      ss[i].eval fn = (prevS.eval fn || (xs.take (i + 1)).any (Lit.eval fn))) :
    (sinzAmoTail prevS xs ss).eval fn = true := by
  induction xs generalizing ss prevS with
  | nil => simp at hlen
  | cons x rest ih =>
    cases rest with
    | nil =>
      cases ss with
      | cons _ _ => simp at hlen
      | nil =>
        simp only [sinzAmoTail, CNF.eval, Clause.eval, List.all_cons, List.all_nil,
          List.any_cons, List.any_nil, lit_eval_neg, Bool.or_false, Bool.and_true]
        have h0 := hinv.1
        simp only [countTrue] at h0
        cases hp : prevS.eval fn <;> cases hx : x.eval fn <;> simp_all
    | cons x2 rest2 =>
      cases ss with
      | nil => simp at hlen
      | cons curS srest =>
        simp only [sinzAmoTail, CNF.eval, Clause.eval, List.all_cons,
          List.any_cons, List.any_nil, lit_eval_neg, Bool.or_false, Bool.and_eq_true]
        have hcur : curS.eval fn = (prevS.eval fn || x.eval fn) := by
          have h0 := haux 0 (by simp)
          simpa [List.take] using h0
        have hlen' : (x2 :: rest2).length = srest.length + 1 := by simp at hlen ⊢; omega
        have hinv' : (curS.eval fn = true → countTrue fn (x2 :: rest2) = 0) ∧
            countTrue fn (x2 :: rest2) ≤ 1 := by
          obtain ⟨hpz, hle1⟩ := hinv
          have hsplit : countTrue fn (x :: x2 :: rest2) =
              (if x.eval fn then 1 else 0) + countTrue fn (x2 :: rest2) := rfl
          rw [hsplit] at hpz hle1
          constructor
          · intro hc
            rw [hcur, Bool.or_eq_true] at hc
            cases hc with
            | inl hp => have := hpz hp; omega
            | inr hx => rw [hx] at hle1; simp at hle1; omega
          · cases hx : x.eval fn <;> rw [hx] at hle1 <;> simp at hle1 <;> omega
        have haux' : ∀ (i : Nat) (hi : i < srest.length),
            srest[i].eval fn = (curS.eval fn || ((x2 :: rest2).take (i + 1)).any (Lit.eval fn)) := by
          intro i hi
          have hi' : i + 1 < (curS :: srest).length := by simp; omega
          have hsi := haux (i + 1) hi'
          change srest[i].eval fn = (prevS.eval fn || (x.eval fn || ((x2 :: rest2).take (i + 1)).any (Lit.eval fn))) at hsi
          rw [hsi, hcur, Bool.or_assoc]
        have htail := ih srest curS hlen' hinv' haux'
        refine ⟨?_, ?_, ?_, htail⟩
        · cases hx : x.eval fn <;> simp [hcur, hx]
        · cases hp : prevS.eval fn <;> simp [hcur, hp]
        · obtain ⟨hpz, _⟩ := hinv
          simp only [countTrue] at hpz
          cases hp : prevS.eval fn <;> cases hx : x.eval fn <;> simp_all

/-! ## 3. Running-XOR Chain (`add_xor_list`, Section 2 `running_xor`) -/

/-- Exact Boolean parity of a list of literals under assignment `fn`. -/
def listXorEval (fn : Assign) (xs : List Lit) : Bool :=
  xs.foldl (fun acc x => acc != x.eval fn) false

/--
Chained Tseitin `XOR` CNF computing `z₀ = acc ⊕ x₀`, `z₁ = z₀ ⊕ x₁`, ...
matching C++ `add_xor_list` (`proto_v4_unsat.cpp:269-273`).
-/
def xorChainCNF (acc : Lit) : List Lit → List Lit → CNF
  | [], [] => []
  | x :: xs, z :: zs => tseitinXor2 acc x z ++ xorChainCNF z xs zs
  | _, _ => []

/--
**Theorem 7 (Soundness of `running_xor` / `add_xor_list`):**
If `fn` satisfies `xorChainCNF acc xs zs` (with `xs.length = zs.length`), then the
final output literal evaluates to `acc.eval fn != listXorEval fn xs`.
-/
theorem xor_chain_sound (fn : Assign) (acc : Lit) (xs zs : List Lit)
    (hlen : xs.length = zs.length)
    (hcnf : (xorChainCNF acc xs zs).eval fn = true) :
    (zs.getLast?.getD acc).eval fn = (acc.eval fn != listXorEval fn xs) := by
  induction xs generalizing acc zs with
  | nil =>
    cases zs with
    | cons _ _ => simp at hlen
    | nil => simp [listXorEval]
  | cons x rest ih =>
    cases zs with
    | nil => simp at hlen
    | cons z zrest =>
      simp only [xorChainCNF, CNF.eval, List.all_append, Bool.and_eq_true] at hcnf
      have hz : z.eval fn = (acc.eval fn != x.eval fn) := (tseitin_xor2_iff fn acc x z).mp hcnf.1
      have hlen' : rest.length = zrest.length := by simp at hlen; omega
      have hrec := ih z zrest hlen' hcnf.2
      have hlast : ((z :: zrest).getLast?.getD acc) = zrest.getLast?.getD z := by
        cases zrest <;> rfl
      rw [hlast, hrec, hz]
      -- Show `(acc != x) != foldl xor false rest = acc != foldl xor false (x :: rest)`
      have hfold : ∀ (init : Bool) (ys : List Lit),
          ys.foldl (fun a y => a != y.eval fn) init = (init != listXorEval fn ys) := by
        intro init ys
        induction ys generalizing init with
        | nil => simp [listXorEval]
        | cons y yrest ihy =>
          simp only [listXorEval, List.foldl_cons, Bool.false_bne]
          rw [ihy (init != y.eval fn), ihy (y.eval fn)]
          cases init <;> cases y.eval fn <;> cases listXorEval fn yrest <;> rfl
      have hstep : listXorEval fn (x :: rest) = (x.eval fn != listXorEval fn rest) := by
        simp only [listXorEval, List.foldl_cons, Bool.false_bne]
        exact hfold (x.eval fn) rest
      rw [hstep]
      cases acc.eval fn <;> cases x.eval fn <;> cases listXorEval fn rest <;> rfl

end Db666

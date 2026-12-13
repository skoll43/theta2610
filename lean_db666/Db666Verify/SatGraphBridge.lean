import Db666Verify.GlobalTheorem

/-!
# SatGraphBridge: Soundness Bridge from Combinatorial Thrackle Realizations to 1-Based LRAT `ClauseDB`

Connects the combinatorial/geometric thrackle laws (`V5SectorLaw`, `C2TripleLaw`,
`TriangleLaw`, `JordanBarriers`) and CNF encoding primitives (`SatEncodingSoundness`)
to the 1-based sparse `ClauseDB` verified by `LratVerify` and `GlobalTheorem`,
in pure Lean 4 core (`0 sorry`, `0` custom axioms, `0 native_decide`, `0` warnings):

1. **Clause-List to 1-Based `ClauseDB` Conversion (`clauseListToDB`, `dbEval_clauseListToDB`)**:
   Converts any `List Clause` (or `CNF`) into a 1-based `ClauseDB` starting at `startId`
   and proves exact equivalence with `Clause.eval` and `CNF.eval`.
2. **Forbidden Geometric Pattern Clauses (`forbidPatternClause`, `forbidPatternClause_sound`)**:
   Encodes any impossible conjunction of literals (e.g., `V5` sector-law forbidden
   tuples, `C2` `DEAD10` patterns, Jordan barriers) as a single negated clause and proves
   its soundness constructively.
3. **Structured SAT Encoding Bundle (`Db666SatEncoding`, `Db666SatEncoding.fullDB_sound`)**:
   Bundles `encode : S → Assign` with the three semantic blocks (`walkSelectDB`,
   `tseitinDB`, `lawDB`) and proves soundness of `fullDB`.
4. **End-to-End Encoded LRAT Refutation (`db666_encoded_lrat_refutation`,
   `db666_encoded_lrat_refutation_with_cuts`, `ProofTree.ofEncodedLrat`)**:
   Composes `Db666SatEncoding.fullDB_sound` with `db666_leaf_lrat_refutation` so any
   kernel-verified LRAT proof of `enc.fullDB` (or `enc.fullDB ++ cutDB`) yields `∀ s, ¬ P s`.
5. **Concrete Instantiations into `ClauseDB`**:
   Directly bridges `SatEncodingSoundness` (`tseitin_and_iff`, `tseitin_xor2_iff`,
   `tseitin_xnor_iff`, `exact1_sinz_sound`, `xor_chain_sound`) and `V5SectorLaw`
   (`v5_shared_hub_parity_necessary`, `v5_extra6_nonplanar`, `cpp_v3v2_forbid_exact_match`)
   into `dbEval` on `ClauseDB`.
-/

namespace Db666

/-! ## 1. Conversion from `List Clause` / `CNF` to 1-Based `ClauseDB` -/

/-- Convert a list of clauses into a 1-based `ClauseDB` with sequential IDs starting at `startId`. -/
def clauseListToDB (startId : Nat) : List Clause → ClauseDB
  | [] => []
  | c :: rest => (startId, c) :: clauseListToDB (startId + 1) rest

theorem clauseListToDB_length (startId : Nat) (cs : List Clause) :
    (clauseListToDB startId cs).length = cs.length := by
  induction cs generalizing startId with
  | nil => rfl
  | cons _ rest ih => simp [clauseListToDB, ih]

theorem clauseListToDB_append (startId : Nat) (cs1 cs2 : List Clause) :
    clauseListToDB startId (cs1 ++ cs2) =
      clauseListToDB startId cs1 ++ clauseListToDB (startId + cs1.length) cs2 := by
  induction cs1 generalizing startId with
  | nil => simp [clauseListToDB]
  | cons c rest ih =>
    simp only [List.cons_append, clauseListToDB, List.length_cons]
    have hadd : startId + 1 + rest.length = startId + (rest.length + 1) := by omega
    rw [ih (startId + 1), hadd]

/-- Exact Boolean identity between `dbEval` on `clauseListToDB` and `CNF.eval`. -/
theorem dbEval_clauseListToDB_eq_cnfEval (a : Assign) (startId : Nat) (cs : CNF) :
    dbEval a (clauseListToDB startId cs) = cs.eval a := by
  induction cs generalizing startId with
  | nil => rfl
  | cons c rest ih =>
    simp only [clauseListToDB, dbEval, CNF.eval, List.all_cons] at ih ⊢
    rw [ih (startId + 1)]

/--
**Theorem 1 (Clause-List to `ClauseDB` Evaluation Bridge):**
An assignment `a` satisfies `clauseListToDB startId cs` if and only if `a` satisfies
every clause `c ∈ cs`.
-/
theorem dbEval_clauseListToDB (a : Assign) (startId : Nat) (cs : List Clause) :
    dbEval a (clauseListToDB startId cs) = true ↔ ∀ c ∈ cs, Clause.eval a c = true := by
  rw [dbEval_clauseListToDB_eq_cnfEval]
  simp only [CNF.eval, List.all_eq_true]

/-! ## 2. Forbidden Geometric Pattern Clauses -/

/-- Clause forbidding the simultaneous truth of every literal in `lits`: `⋁_{l ∈ lits} ¬l`. -/
def forbidPatternClause (lits : List Lit) : Clause :=
  lits.map Lit.neg

theorem forbidPatternClause_eval_iff (a : Assign) (lits : List Lit) :
    Clause.eval a (forbidPatternClause lits) = true ↔ ∃ l ∈ lits, l.eval a = false := by
  simp only [forbidPatternClause, Clause.eval, List.any_eq_true, List.mem_map]
  constructor
  · rintro ⟨_, ⟨l, hl_mem, rfl⟩, hl_neg⟩
    rw [lit_eval_neg, Bool.not_eq_true'] at hl_neg
    exact ⟨l, hl_mem, hl_neg⟩
  · rintro ⟨l, hl_mem, hl_false⟩
    refine ⟨l.neg, ⟨l, hl_mem, rfl⟩, ?_⟩
    rw [lit_eval_neg, hl_false]
    rfl

/--
**Theorem 2 (Soundness of Forbidden Pattern Clauses):**
If realization `s` cannot satisfy all literals in `lits` simultaneously under `encode s`,
then `forbidPatternClause lits` evaluates to `true` under `encode s`.
-/
theorem forbidPatternClause_sound {S : Type} (encode : S → Assign) (s : S)
    (lits : List Lit)
    (hforbid : ¬ (∀ l ∈ lits, l.eval (encode s) = true)) :
    Clause.eval (encode s) (forbidPatternClause lits) = true := by
  induction lits with
  | nil =>
    exfalso
    exact hforbid (fun _ h => nomatch h)
  | cons l rest ih =>
    simp only [forbidPatternClause, Clause.eval, List.map_cons, List.any_cons,
      lit_eval_neg, Bool.or_eq_true]
    cases hl : l.eval (encode s) with
    | false =>
      left
      rfl
    | true =>
      right
      have hrest : ¬ (∀ x ∈ rest, x.eval (encode s) = true) := by
        intro hall
        apply hforbid
        intro x hx
        cases hx with
        | head => exact hl
        | tail _ hmem => exact hall x hmem
      exact ih hrest

/-- Batch soundness for a list of forbidden literal patterns lifted into a `ClauseDB`. -/
theorem forbidPatternsDB_sound {S : Type} (encode : S → Assign) (s : S)
    (startId : Nat) (patterns : List (List Lit))
    (hforbid : ∀ pat ∈ patterns, ¬ (∀ l ∈ pat, l.eval (encode s) = true)) :
    dbEval (encode s) (clauseListToDB startId (patterns.map forbidPatternClause)) = true := by
  rw [dbEval_clauseListToDB]
  intro c hc
  obtain ⟨pat, hpat_mem, rfl⟩ := List.mem_map.mp hc
  exact forbidPatternClause_sound encode s pat (hforbid pat hpat_mem)

/-! ## 3. Structured `DB(6,6,6)` SAT Encoding & Full-DB Soundness -/

/--
Structured SAT encoding of a candidate thrackle predicate `P : S → Prop` into a
1-based `ClauseDB`, factored into the three semantic blocks of the `DB(6,6,6)` solver:
- `walkSelectDB`: Exact-1 Sinz walk & endpoint selectors,
- `tseitinDB`: Tseitin `AND` / `XOR` / `XNOR` crossing and parity definitions,
- `lawDB`: Geometric planarity laws (`TriangleLaw`, `C2TripleLaw`, `V5SectorLaw`, Jordan barriers).
-/
structure Db666SatEncoding (S : Type) (P : S → Prop) where
  encode : S → Assign
  walkSelectDB : ClauseDB
  tseitinDB : ClauseDB
  lawDB : ClauseDB
  walkSelect_sound : ∀ s : S, P s → dbEval (encode s) walkSelectDB = true
  tseitin_sound : ∀ s : S, P s → dbEval (encode s) tseitinDB = true
  law_sound : ∀ s : S, P s → dbEval (encode s) lawDB = true

/-- Full base clause database formed by concatenating the three encoding blocks. -/
def Db666SatEncoding.fullDB {S : Type} {P : S → Prop} (enc : Db666SatEncoding S P) : ClauseDB :=
  enc.walkSelectDB ++ enc.tseitinDB ++ enc.lawDB

/--
**Theorem 3 (Full SAT Encoding Soundness):**
Every valid realization `s` satisfying `P s` maps under `enc.encode` to a model of `enc.fullDB`.
-/
theorem Db666SatEncoding.fullDB_sound {S : Type} {P : S → Prop}
    (enc : Db666SatEncoding S P) :
    ∀ s : S, P s → dbEval (enc.encode s) enc.fullDB = true := by
  intro s hs
  unfold Db666SatEncoding.fullDB
  rw [dbEval_append, dbEval_append,
      enc.walkSelect_sound s hs, enc.tseitin_sound s hs, enc.law_sound s hs]
  rfl

/-! ## 4. End-to-End Encoded LRAT Refutation -/

/--
**Theorem 4 (Encoded LRAT Refutation Soundness):**
Any kernel-verified LRAT refutation of `enc.fullDB` proves `∀ s, ¬ P s`.
-/
theorem db666_encoded_lrat_refutation {S : Type} {P : S → Prop}
    (enc : Db666SatEncoding S P) (steps : List LratStep)
    (h_lrat : checkLratProof enc.fullDB steps = true) :
    ∀ s : S, ¬ P s :=
  db666_leaf_lrat_refutation P enc.encode enc.fullDB steps enc.fullDB_sound h_lrat

/--
**Theorem 5 (Encoded LRAT Refutation with Sound CEGAR / CutCache Clauses):**
Any kernel-verified LRAT refutation of `enc.fullDB ++ cutDB`, where `cutDB` is sound
under `P`, proves `∀ s, ¬ P s`.
-/
theorem db666_encoded_lrat_refutation_with_cuts {S : Type} {P : S → Prop}
    (enc : Db666SatEncoding S P) (cutDB : ClauseDB) (steps : List LratStep)
    (h_cuts : ∀ s : S, P s → dbEval (enc.encode s) cutDB = true)
    (h_lrat : checkLratProof (enc.fullDB ++ cutDB) steps = true) :
    ∀ s : S, ¬ P s := by
  apply db666_leaf_lrat_refutation P enc.encode (enc.fullDB ++ cutDB) steps
  · intro s hs
    rw [dbEval_append, enc.fullDB_sound s hs, h_cuts s hs]
    rfl
  · exact h_lrat

/-- Lift an encoded LRAT refutation (with optional sound cuts) directly into `ProofTree P`. -/
theorem ProofTree.ofEncodedLrat {S : Type} {P : S → Prop}
    (enc : Db666SatEncoding S P) (cutDB : ClauseDB) (steps : List LratStep)
    (h_cuts : ∀ s : S, P s → dbEval (enc.encode s) cutDB = true)
    (h_lrat : checkLratProof (enc.fullDB ++ cutDB) steps = true) :
    ProofTree P :=
  ProofTree.leaf (db666_encoded_lrat_refutation_with_cuts enc cutDB steps h_cuts h_lrat)

/-! ## 5. Concrete `ClauseDB` Bridges for `SatEncodingSoundness` and `V5SectorLaw` -/

/-- `ClauseDB` bridge for `tseitin_and_iff`. -/
theorem dbEval_tseitinAnd_iff (fn : Assign) (startId : Nat) (a b z : Lit) :
    dbEval fn (clauseListToDB startId (tseitinAnd a b z)) = true ↔
      z.eval fn = (a.eval fn && b.eval fn) := by
  rw [dbEval_clauseListToDB_eq_cnfEval]
  exact tseitin_and_iff fn a b z

/-- `ClauseDB` bridge for `tseitin_xor2_iff`. -/
theorem dbEval_tseitinXor2_iff (fn : Assign) (startId : Nat) (a b z : Lit) :
    dbEval fn (clauseListToDB startId (tseitinXor2 a b z)) = true ↔
      z.eval fn = (a.eval fn != b.eval fn) := by
  rw [dbEval_clauseListToDB_eq_cnfEval]
  exact tseitin_xor2_iff fn a b z

/-- `ClauseDB` bridge for `tseitin_xnor_iff`. -/
theorem dbEval_tseitinXnor_iff (fn : Assign) (startId : Nat) (a b z : Lit) :
    dbEval fn (clauseListToDB startId (tseitinXnor a b z)) = true ↔
      z.eval fn = (a.eval fn == b.eval fn) := by
  rw [dbEval_clauseListToDB_eq_cnfEval]
  exact tseitin_xnor_iff fn a b z

/-- `ClauseDB` bridge for `exact1_sinz_sound`: ALO clause + Sinz AMO in `ClauseDB` implies `countTrue = 1`. -/
theorem dbEval_exact1_sinz_sound (fn : Assign) (startId : Nat) (xs ss : List Lit)
    (hlen : xs.length = ss.length + 1)
    (hge2 : xs.length ≥ 2)
    (hdb : dbEval fn (clauseListToDB startId (xs :: sinzAmo xs ss)) = true) :
    countTrue fn xs = 1 := by
  rw [dbEval_clauseListToDB_eq_cnfEval] at hdb
  simp only [CNF.eval, List.all_cons, Bool.and_eq_true] at hdb
  exact exact1_sinz_sound fn xs ss hlen hge2 hdb.1 hdb.2

/-- `ClauseDB` bridge for `xor_chain_sound`. -/
theorem dbEval_xor_chain_sound (fn : Assign) (startId : Nat) (acc : Lit) (xs zs : List Lit)
    (hlen : xs.length = zs.length)
    (hdb : dbEval fn (clauseListToDB startId (xorChainCNF acc xs zs)) = true) :
    (zs.getLast?.getD acc).eval fn = (acc.eval fn != listXorEval fn xs) := by
  rw [dbEval_clauseListToDB_eq_cnfEval] at hdb
  exact xor_chain_sound fn acc xs zs hlen hdb

/-- Every 4-tuple in `cppV3V2Forbid` violates `sharedHubParityOk` or lies in `extra6NonPlanar`. -/
theorem cppV3V2Forbid_implies_parity_or_extra6
    (s3 s4 : Fin 3) (m3 m4 : Fin 8)
    (hin : cppV3V2Forbid.contains (s3.val, s4.val, m3.val, m4.val) = true) :
    sharedHubParityOk s3 s4 m3.val m4.val = false ∨
      extra6NonPlanar.contains (s3.val, s4.val, m3.val, m4.val) = true := by
  have hall := cpp_v3v2_forbid_exact_match.2.2.2
  simp only [allStates576Check, List.all_eq_true] at hall
  have hst := hall s3 (List.mem_finRange s3) s4 (List.mem_finRange s4)
    m3 (List.mem_finRange m3) m4 (List.mem_finRange m4)
  rw [hin] at hst
  cases hp : sharedHubParityOk s3 s4 m3.val m4.val with
  | false => exact Or.inl rfl
  | true =>
    cases he : extra6NonPlanar.contains (s3.val, s4.val, m3.val, m4.val) with
    | true => exact Or.inr rfl
    | false =>
      rw [hp, he] at hst
      simp at hst

/--
**Theorem 6 (Concrete `V5SectorLaw` → `ClauseDB` Soundness Bridge):**
Given any `DiskModel` with a degree-3 `ThreeSectorHub H`, a degree-2 vertex `u` with
boundary endpoints `p3, p4` and crossing bits `(a0, a1, a2)`, `(b0, b1, b2)` obeying
3-sector Jordan parity (`v5_shared_hub_parity_necessary`) and combinatorial disk planarity
(`isPlanarV3V2 = true`), let `patternLits` map each 4-tuple `(s3, s4, m3, m4)` in
`cppV3V2Forbid` to its SAT pattern literals (faithful to the realized state).
Then the entire 222-clause `V5` forbidden-pattern `ClauseDB` evaluates to `true`.
-/
theorem v5_forbid_db_sound
    {S Point Arc : Type} (D : DiskModel Point Arc) (H : ThreeSectorHub D)
    (encode : S → Assign) (s : S)
    (u p3 p4 : Point) (a0 a1 a2 b0 b1 b2 : Bool)
    (ha0 : D.crossOdd u p3 (H.curve 0) = (a1 != a2))
    (ha1 : D.crossOdd u p3 (H.curve 1) = (a2 != a0))
    (ha2 : D.crossOdd u p3 (H.curve 2) = (a0 != a1))
    (hb0 : D.crossOdd u p4 (H.curve 0) = (b1 != b2))
    (hb1 : D.crossOdd u p4 (H.curve 1) = (b2 != b0))
    (hb2 : D.crossOdd u p4 (H.curve 2) = (b0 != b1))
    (hplanar :
      let m3 := (if a0 then 1 else 0) + (if a1 then 2 else 0) + (if a2 then 4 else 0)
      let m4 := (if b0 then 1 else 0) + (if b1 then 2 else 0) + (if b2 then 4 else 0)
      isPlanarV3V2 (H.sector p3).val (H.sector p4).val m3 m4 = true)
    (startId : Nat)
    (patternLits : (Nat × Nat × Nat × Nat) → List Lit)
    (hfaithful :
      let m3 := (if a0 then 1 else 0) + (if a1 then 2 else 0) + (if a2 then 4 else 0)
      let m4 := (if b0 then 1 else 0) + (if b1 then 2 else 0) + (if b2 then 4 else 0)
      ∀ t ∈ cppV3V2Forbid,
        (∀ l ∈ patternLits t, l.eval (encode s) = true) →
        t = ((H.sector p3).val, (H.sector p4).val, m3, m4)) :
    dbEval (encode s)
      (clauseListToDB startId ((cppV3V2Forbid.map patternLits).map forbidPatternClause)) = true := by
  let m3Val : Nat := (if a0 then 1 else 0) + (if a1 then 2 else 0) + (if a2 then 4 else 0)
  let m4Val : Nat := (if b0 then 1 else 0) + (if b1 then 2 else 0) + (if b2 then 4 else 0)
  have hm3Lt : m3Val < 8 := by cases a0 <;> cases a1 <;> cases a2 <;> decide
  have hm4Lt : m4Val < 8 := by cases b0 <;> cases b1 <;> cases b2 <;> decide
  have hparity : sharedHubParityOk (H.sector p3) (H.sector p4) m3Val m4Val = true :=
    v5_shared_hub_parity_necessary D H u p3 p4 a0 a1 a2 b0 b1 b2 ha0 ha1 ha2 hb0 hb1 hb2
  apply forbidPatternsDB_sound encode s startId (cppV3V2Forbid.map patternLits)
  intro pat hpat_mem hall
  obtain ⟨t, ht_mem, rfl⟩ := List.mem_map.mp hpat_mem
  have ht_eq : t = ((H.sector p3).val, (H.sector p4).val, m3Val, m4Val) :=
    hfaithful t ht_mem hall
  subst ht_eq
  have hin : cppV3V2Forbid.contains ((H.sector p3).val, (H.sector p4).val, m3Val, m4Val) = true :=
    List.contains_iff_mem.mpr ht_mem
  have hor := cppV3V2Forbid_implies_parity_or_extra6
    (H.sector p3) (H.sector p4) ⟨m3Val, hm3Lt⟩ ⟨m4Val, hm4Lt⟩ hin
  cases hor with
  | inl hfalse =>
    rw [hparity] at hfalse
    exact Bool.noConfusion hfalse
  | inr hextra =>
    have hmem_ex : ((H.sector p3).val, (H.sector p4).val, m3Val, m4Val) ∈ extra6NonPlanar :=
      List.contains_iff_mem.mp hextra
    have hnp := v5_extra6_nonplanar
    simp only [List.all_eq_true] at hnp
    have hfalse := hnp ((H.sector p3).val, (H.sector p4).val, m3Val, m4Val) hmem_ex
    rw [hplanar] at hfalse
    exact Bool.noConfusion hfalse

end Db666

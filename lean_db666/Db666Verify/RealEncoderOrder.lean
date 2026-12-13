import Db666Verify.FilkovicTKBridge
import Db666Verify.Theta2610Graph
import Db666Verify.RealEncoderCircuit

/-!
The actual primary-variable numbering and complete transitivity prefix of
`TKEncoder._alloc_pattern_vars` / `_encode_linear_orders` for Theta(2,6,10).

The numbering starts at one: 132 signs, then 1806 order variables. A crossing
pattern computes a primary assignment satisfying every one of the 15288 order
clauses. This does not assume a model of these clauses. No claim is made here
about the later K, D2, K13, RIII, symmetry, or external-cut constraints.
-/

namespace Db666.Theta2610Encoder

abbrev Edge := Fin 18
abbrev Pattern := CrossingPattern theta2610SimpleGraph

inductive PrimaryKey where
  | sign (e f : Edge)
  | order (e f g : Edge)
  deriving DecidableEq, Repr

def independentEdges (e : Edge) : List Edge :=
  (List.finRange 18).filter (fun f : Edge => theta2610SimpleGraph.mustCross e f)

@[simp] theorem mem_independentEdges (e f : Edge) :
    f ∈ independentEdges e ↔ theta2610SimpleGraph.mustCross e f = true := by
  unfold independentEdges
  rw [List.mem_filter]
  exact and_iff_right (List.mem_finRange f)

def signKeys : List PrimaryKey :=
  (List.finRange 18).flatMap fun e =>
    ((independentEdges e).filter fun f => decide (e.val < f.val)).map (.sign e)

def orderKeys : List PrimaryKey :=
  (List.finRange 18).flatMap fun e => (independentEdges e).flatMap fun f =>
    ((independentEdges e).filter fun g => decide (f.val < g.val)).map (.order e f)

def primaryKeys : List PrimaryKey := signKeys ++ orderKeys

def keyValue (pattern : Pattern) : PrimaryKey → Bool
  | .sign e f => pattern.sgn e f
  | .order e f g => pattern.crossOrder e f g

/-- Exactly the one-based position in the Python allocation loops. -/
def varId (key : PrimaryKey) : Nat :=
  primaryKeys.findIdx (fun candidate => decide (candidate = key)) + 1

def primaryAssign (pattern : Pattern) : Assign
  | 0 => false
  | index + 1 => ((primaryKeys[index]?).map (keyValue pattern)).getD false

theorem primaryAssign_variable (pattern : Pattern) (key : PrimaryKey)
    (hmem : key ∈ primaryKeys) :
    primaryAssign pattern (varId key) = keyValue pattern key := by
  have hidx : primaryKeys.findIdx (fun candidate => decide (candidate = key)) < primaryKeys.length :=
    List.findIdx_lt_length_of_exists ⟨key, hmem, by simp⟩
  have hkey : primaryKeys[primaryKeys.findIdx (fun candidate => decide (candidate = key))] = key := by
    simpa using (List.findIdx_getElem (p := fun candidate => decide (candidate = key)) (w := hidx))
  simp only [varId, primaryAssign, List.getElem?_eq_getElem hidx, hkey,
    Option.map_some, Option.getD_some]

theorem signKey_mem (e f : Edge) (hcross : theta2610SimpleGraph.mustCross e f = true)
    (hlt : e.val < f.val) : PrimaryKey.sign e f ∈ primaryKeys := by
  apply List.mem_append_left
  apply List.mem_flatMap.mpr
  refine ⟨e, List.mem_finRange e, ?_⟩
  apply List.mem_map.mpr
  exact ⟨f, by simp [hcross, hlt], rfl⟩

theorem orderKey_mem (e f g : Edge)
    (hf : theta2610SimpleGraph.mustCross e f = true)
    (hg : theta2610SimpleGraph.mustCross e g = true)
    (hlt : f.val < g.val) : PrimaryKey.order e f g ∈ primaryKeys := by
  apply List.mem_append_right
  apply List.mem_flatMap.mpr
  refine ⟨e, List.mem_finRange e, ?_⟩
  apply List.mem_flatMap.mpr
  refine ⟨f, by simp [hf], ?_⟩
  apply List.mem_map.mpr
  exact ⟨g, by simp [hg, hlt], rfl⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
theorem primary_counts : signKeys.length = 132 ∧ orderKeys.length = 1806 ∧
    primaryKeys.length = 1938 := by decide

theorem variable_bounded (key : PrimaryKey) (hmem : key ∈ primaryKeys) :
    0 < varId key ∧ varId key < 1939 := by
  have hidx := List.findIdx_lt_length_of_exists
    (p := fun candidate => decide (candidate = key)) ⟨key, hmem, by simp⟩
  have hlen := primary_counts.2.2
  unfold varId
  omega

def positive (key : PrimaryKey) : Lit := ⟨varId key, true⟩

theorem positive_eval (pattern : Pattern) (key : PrimaryKey) (hmem : key ∈ primaryKeys) :
    (positive key).eval (primaryAssign pattern) = keyValue pattern key := by
  simp [positive, Lit.eval, primaryAssign_variable pattern key hmem]

/-- The signed-literal convention of `TKEncoder.sgn_lit`. -/
def signLiteral (e f : Edge) : Lit :=
  if e.val < f.val then positive (.sign e f) else (positive (.sign f e)).neg

/-- The signed-literal convention of `TKEncoder.ord_lit`. -/
def orderLiteral (e f g : Edge) : Lit :=
  if f.val < g.val then positive (.order e f g) else (positive (.order e g f)).neg

theorem signLiteral_eval (pattern : Pattern) (e f : Edge)
    (hcross : theta2610SimpleGraph.mustCross e f = true) :
    (signLiteral e f).eval (primaryAssign pattern) = pattern.sgn e f := by
  have hreverse : theta2610SimpleGraph.mustCross f e = true := by
    exact (theta2610SimpleGraph.mustCross_symm f e).trans hcross
  by_cases hlt : e.val < f.val
  · simp only [signLiteral, hlt, ↓reduceIte,
      positive_eval pattern _ (signKey_mem e f hcross hlt), keyValue]
  · have hne : e.val ≠ f.val := by
      intro heq
      have hef : e = f := Fin.ext heq
      subst f
      exact Bool.noConfusion ((theta2610SimpleGraph.mustCross_irrefl e).symm.trans hcross)
    have hgt : f.val < e.val := by omega
    simp only [signLiteral, hlt, ↓reduceIte, lit_eval_neg,
      positive_eval pattern _ (signKey_mem f e hreverse hgt), keyValue]
    exact (pattern.sgn_antisymm e f hcross).symm

theorem orderLiteral_eval (pattern : Pattern) (e f g : Edge)
    (hf : theta2610SimpleGraph.mustCross e f = true)
    (hg : theta2610SimpleGraph.mustCross e g = true) (hne : f ≠ g) :
    (orderLiteral e f g).eval (primaryAssign pattern) = pattern.crossOrder e f g := by
  by_cases hlt : f.val < g.val
  · simp only [orderLiteral, hlt, ↓reduceIte,
      positive_eval pattern _ (orderKey_mem e f g hf hg hlt), keyValue]
  · have hgt : g.val < f.val := by
      have : f.val ≠ g.val := fun heq => hne (Fin.ext heq)
      omega
    simp only [orderLiteral, hlt, ↓reduceIte, lit_eval_neg,
      positive_eval pattern _ (orderKey_mem e g f hg hf hgt), keyValue]
    exact (pattern.crossOrder_swap e f g hf hg hne).symm

structure OrderTriple where
  e : Edge
  f : Edge
  g : Edge
  h : Edge
  deriving DecidableEq, Repr

def OrderTriple.Valid (triple : OrderTriple) : Prop :=
  theta2610SimpleGraph.mustCross triple.e triple.f = true ∧
  theta2610SimpleGraph.mustCross triple.e triple.g = true ∧
  theta2610SimpleGraph.mustCross triple.e triple.h = true ∧
  triple.f.val < triple.g.val ∧ triple.g.val < triple.h.val

def orderTriples : List OrderTriple :=
  (List.finRange 18).flatMap fun e => (independentEdges e).flatMap fun f =>
    ((independentEdges e).filter fun g => decide (f.val < g.val)).flatMap fun g =>
      ((independentEdges e).filter fun h => decide (g.val < h.val)).map fun h => ⟨e,f,g,h⟩

theorem orderTriple_valid (triple : OrderTriple) (hmem : triple ∈ orderTriples) :
    triple.Valid := by
  simp only [orderTriples, List.mem_flatMap, List.mem_map, List.mem_filter,
    mem_independentEdges, decide_eq_true_eq] at hmem
  obtain ⟨e, _, f, hf, g, ⟨hg, hfg⟩, h, ⟨hh, hgh⟩, rfl⟩ := hmem
  exact ⟨hf, hg, hh, hfg, hgh⟩

def orderClauses (triple : OrderTriple) : CNF :=
  let fg := positive (.order triple.e triple.f triple.g)
  let gh := positive (.order triple.e triple.g triple.h)
  let fh := positive (.order triple.e triple.f triple.h)
  [[fg.neg, gh.neg, fh], [fg, gh, fh.neg]]

def orderCNF : CNF := orderTriples.flatMap orderClauses

theorem orderClauses_satisfied (pattern : Pattern) (triple : OrderTriple)
    (hvalid : triple.Valid) : (orderClauses triple).eval (primaryAssign pattern) = true := by
  obtain ⟨hf, hg, hh, hfg, hgh⟩ := hvalid
  have hfgmem := orderKey_mem triple.e triple.f triple.g hf hg hfg
  have hghmem := orderKey_mem triple.e triple.g triple.h hg hh hgh
  have hfhmem := orderKey_mem triple.e triple.f triple.h hf hh (Nat.lt_trans hfg hgh)
  have hforward := pattern.crossOrder_trans triple.e triple.f triple.g triple.h hf hg hh
  have hswap := pattern.crossOrder_swap triple.e triple.g triple.h hg hh
    (by intro heq; have := congrArg Fin.val heq; omega)
  have hback := pattern.crossOrder_trans triple.e triple.f triple.h triple.g hf hh hg
  simp only [orderClauses, CNF.eval, Clause.eval, List.all_cons, List.all_nil,
    List.any_cons, List.any_nil, lit_eval_neg, positive_eval pattern _ hfgmem,
    positive_eval pattern _ hghmem, positive_eval pattern _ hfhmem, keyValue,
    Bool.and_true, Bool.or_false]
  cases h1 : pattern.crossOrder triple.e triple.f triple.g <;>
    cases h2 : pattern.crossOrder triple.e triple.g triple.h <;>
    cases h3 : pattern.crossOrder triple.e triple.f triple.h <;> simp_all

theorem primaryAssign_satisfies_orderCNF (pattern : Pattern) :
    orderCNF.eval (primaryAssign pattern) = true := by
  apply List.all_eq_true.mpr
  intro clause hclause
  obtain ⟨triple, hmem, hclause⟩ := List.mem_flatMap.mp hclause
  exact List.all_eq_true.mp (orderClauses_satisfied pattern triple (orderTriple_valid triple hmem))
    clause hclause

theorem orderClauses_bounded (triple : OrderTriple) (hvalid : triple.Valid)
    (clause : Clause) (hclause : clause ∈ orderClauses triple)
    (literal : Lit) (hliteral : literal ∈ clause) : literal.var < 1939 := by
  obtain ⟨hf, hg, hh, hfg, hgh⟩ := hvalid
  have bfg := (variable_bounded _ (orderKey_mem triple.e triple.f triple.g hf hg hfg)).2
  have bgh := (variable_bounded _ (orderKey_mem triple.e triple.g triple.h hg hh hgh)).2
  have bfh := (variable_bounded _ (orderKey_mem triple.e triple.f triple.h hf hh (Nat.lt_trans hfg hgh))).2
  simp only [orderClauses, List.mem_cons, List.not_mem_nil, or_false] at hclause
  rcases hclause with rfl | rfl <;>
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hliteral <;>
    rcases hliteral with rfl | rfl | rfl <;> assumption

theorem orderCNF_bounded : ∀ clause ∈ orderCNF, ∀ literal ∈ clause, literal.var < 1939 := by
  intro clause hclause literal hliteral
  obtain ⟨triple, hmem, hclause⟩ := List.mem_flatMap.mp hclause
  exact orderClauses_bounded triple (orderTriple_valid triple hmem) clause hclause literal hliteral

set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem order_counts : orderTriples.length = 7644 ∧ orderCNF.length = 15288 := by decide

/-- Constructive composition with any validated list of actual fresh gate definitions. -/
theorem primaryAndGates_satisfied (pattern : Pattern) (gates : List EncoderCircuit.Gate)
    (hvalid : EncoderCircuit.Valid 1939 gates) :
    (orderCNF ++ EncoderCircuit.clauses gates).eval
      (EncoderCircuit.extend gates (primaryAssign pattern)) = true :=
  EncoderCircuit.extend_models_prefix gates 1939 (primaryAssign pattern) hvalid orderCNF
    orderCNF_bounded (primaryAssign_satisfies_orderCNF pattern)

/-- Geometry reaches this prefix once its ordered crossings and oriented signs are supplied. -/
theorem topological_order_prefix {S : S2JordanSchoenfliesModel}
    (T : TopologicalS2Thrackle S theta2610SimpleGraph)
    (D : EdgeOrderAndSignData S theta2610SimpleGraph T) :
    orderCNF.eval (primaryAssign (T.toCrossingPattern D)) = true :=
  primaryAssign_satisfies_orderCNF (T.toCrossingPattern D)

end Db666.Theta2610Encoder

import Db666Verify.KDTrace
import Db666Verify.KIntersection
import Db666Verify.RealEncoderOrder
import Db666Verify.EdgeChainRealization

/-!
Order, K and chord-only D2 for Θ(2,6,10). A certificate supplies geometric
readings for a trace, not a satisfying assignment. The primary assignment
comes from the same crossing pattern throughout. Each auxiliary gate used by
a crossing must already have occurred in the generated prefix.

The certificate is an explicit hypothesis. In particular, a continuous
drawing still has to supply compatible cuts, boundary slots, crossing signs,
and the correspondence of encoder operands with these geometric data.
-/

namespace Db666.Theta2610Encoder

open KDTrace KSignedSum
open EncoderCircuit (Gate gateClauses)

variable {S : S2JordanSchoenfliesModel}
  {T : TopologicalS2Thrackle S theta2610SimpleGraph} {P : Pattern}

def priorGates (seen : CNF) (gs : List Gate) : Prop :=
  ∀ g ∈ gs, ∀ c ∈ gateClauses g, c ∈ seen

private theorem prior_defined {a : Assign} {seen : CNF} {gs : List Gate}
    (h : priorGates seen gs) (hs : seen.eval a = true) : D2Pair.Defined a gs :=
  fun g hg => List.all_eq_true.mpr fun c hc => clause_eval_of_mem hs (h g hg c hc)

/-- Local data for each operation. A K1 triple reads three comparisons
in a Jordan sector. K2 uses the four leg pairs, listed in traversal order
for the signed changes of side. D2 uses the slit-disk parity theorem and
a local orientation only at a realized crossing. -/
inductive Reading (T : TopologicalS2Thrackle S theta2610SimpleGraph)
    (P : Pattern) (a : Assign) (seen : CNF) : Step → Prop where
  | gate (k x y) : Reading T P a seen (.gate k x y)
  | prec (x y o) : Reading T P a seen (.prec x y o)
  | interval (s x y o) : Reading T P a seen (.interval s x y o)
  | star {d L : Nat} {i j k : Fin d} {p q r : Fin L} {e f g : Edge}
      (x y z : KPortOrder.Signal) (sector : KStar.Sector T e f g i j k p q r)
      (hij : i < j) (hjk : j < k)
      (hfe : f ≠ e) (hfg : f ≠ g)
      (adj₁ : theta2610SimpleGraph.mustCross f e = false)
      (adj₂ : theta2610SimpleGraph.mustCross f g = false)
      (hpr : p ≠ r) (hrq : r ≠ q) (hqp : q ≠ p)
      (hx : KPortOrder.eval a x = decide (p.val < r.val))
      (hy : KPortOrder.eval a y = decide (r.val < q.val))
      (hz : KPortOrder.eval a z = decide (q.val < p.val)) :
      Reading T P a seen (.star x y z)
  | k2 {d : KIntersection.Boundary} {order : List KIntersection.Slot}
      (p : KIntersection.Pair) (x y : Bit)
      (walk : KIntersection.Traversal p d order)
      (inputs : p.Readings a 1939) (gates : priorGates seen p.gates)
      (hx : x.eval a = d.side d.q1) (hy : y.eval a = d.side d.q2) :
      Reading T P a seen (.balance p.terms x y)
  | d2 {e₁ e₂ : Edge}
      (D : Slit2DiskData S theta2610SimpleGraph T P e₁ e₂)
      (f g : CutDiskLeg S theta2610SimpleGraph (slit2BoundaryLen D.numCross1 D.numCross2))
      (hf : D.realizedLeg f) (hg : D.realizedLeg g)
      (h₁₁ : g.p1 ≠ f.p1) (h₁₂ : g.p1 ≠ f.p2) (h₂₁ : g.p2 ≠ f.p1) (h₂₂ : g.p2 ≠ f.p2)
      (p : D2Pair.Pair) (other : Bit) (gates : priorGates seen p.gates)
      (q₁ : p.port.eval a = S.sideOf (D.legLoop f) (D.boundaryPt g.p1))
      (q₂ : other.eval a = S.sideOf (D.legLoop f) (D.boundaryPt g.p2))
      (indep : p.crossing.isSome = theta2610SimpleGraph.mustCross g.edge f.edge)
      (meets : ∀ c, p.crossing = some c →
        ((D2Pair.hit a c.onChord && D2Pair.hit a c.onOther) = true ↔ D.legCrossCount g f = 1))
      (sgn : ∀ c, p.crossing = some c → c.factors.crossing.eval a = P.sgn f.edge g.edge)
      (orientation : ∀ c, p.crossing = some c → D.legCrossCount g f = 1 →
        D2Pair.sign (c.factors.delta.eval a) * D2Pair.sign (c.factors.orientation.eval a) *
          D2Pair.sign (P.sgn f.edge g.edge) =
            D2Pair.sign (S.sideOf (D.legLoop f) (D.boundaryPt g.p1))) :
      Reading T P a seen (.balance (p.crossing.toList.map D2Pair.Crossing.term) p.port other)

theorem Reading.law {s : Step} {a : Assign} {seen : CNF}
    (h : Reading T P a seen s) (hs : seen.eval a = true) : s.law a := by
  cases h with
  | gate | prec | interval => trivial
  | star x y z sector hij hjk hfe hfg adj₁ adj₂ hpr hrq hqp hx hy hz =>
    rw [Step.law, hx, hy, hz, ← KPortOrder.cwStrictBetween_xor _ _ _ hpr hrq hqp,
      sector.transfer hfe hfg adj₁ adj₂, KPortOrder.cwStrictBetween_of_lt _ _ _ (by omega)]
    exact decide_eq_true ⟨hij, hjk⟩
  | k2 p x y walk inputs gates hx hy =>
    rw [Step.law, KIntersection.integer_intersection walk inputs
      (show Agrees 1939 a a from fun _ _ => rfl) (prior_defined gates hs), diff, hx, hy]
  | d2 D f g hf hg h₁₁ h₁₂ h₂₁ h₂₂ p other gates q₁ q₂ indep meets sgn orientation =>
    have h := D2Pair.chord_from_slit D f g hf hg h₁₁ h₁₂ h₂₁ h₂₂ a p other
      (prior_defined gates hs) q₁ q₂ indep meets sgn orientation
    exact (direct_iff ..).mp h rfl

def readings (T : TopologicalS2Thrackle S theta2610SimpleGraph) (P : Pattern)
    (first : Nat) (a : Assign) (seen : CNF) : List Step → Prop
  | [] => True
  | s :: ss => Reading T P a seen s ∧
      readings T P (s.after first) (s.assign first a) (seen ++ s.clauses first) ss

theorem laws_of_readings (ss : List Step) (first : Nat) (a : Assign) (seen : CNF)
    (hv : valid first ss = true) (hb : bounded first seen = true) (hs : seen.eval a = true)
    (hr : readings T P first a seen ss) : laws first a ss := by
  induction ss generalizing first a seen with
  | nil => trivial
  | cons s ss ih =>
    rw [readings] at hr
    simp only [valid, Step.valid, Bool.and_eq_true] at hv
    have hl := hr.1.law hs
    have old : bounded (s.after first) seen = true := by
      simp only [bounded, List.all_eq_true, decide_eq_true_eq] at hb ⊢
      exact fun c hc l hlit => Nat.lt_of_lt_of_le (hb c hc l hlit) (s.monotone first)
    have hkeep : seen.eval (s.assign first a) = seen.eval a := by
      simp only [bounded, List.all_eq_true, decide_eq_true_eq] at hb
      exact EncoderCircuit.cnf_eval_congr _ _ _ fun c hc l hlit =>
        s.keep first a l.var (hb c hc l hlit)
    rw [laws]
    refine ⟨hl, ih _ _ _ hv.2 ?_ ?_ hr.2⟩
    · simp only [bounded] at old hv ⊢
      rw [List.all_append, old, hv.1.2, Bool.true_and]
    · exact (append_iff ..).mpr ⟨hkeep.trans hs, s.correct _ _ hv.1.1 hl⟩

/-- One explicit assignment for the order, K and D2 prefix. This is a
    conditional theorem for traces with the stated geometric data. -/
theorem topological_order_K_D2 (T : TopologicalS2Thrackle S theta2610SimpleGraph)
    (D : EdgeOrderAndSignData S theta2610SimpleGraph T) (ss : List Step)
    (hv : valid 1939 ss = true)
    (hr : readings T (T.toCrossingPattern D) 1939
      (primaryAssign (T.toCrossingPattern D)) orderCNF ss) :
    let a := primaryAssign (T.toCrossingPattern D)
    Agrees 1939 a (run 1939 a ss) ∧
    (orderCNF ++ emitTrace 1939 ss).eval (run 1939 a ss) = true := by
  have hb : bounded 1939 orderCNF = true := by
    simpa only [bounded, List.all_eq_true, decide_eq_true_eq] using orderCNF_bounded
  have hs := topological_order_prefix T D
  exact extend_prefix ss _ _ orderCNF hv (laws_of_readings _ _ _ _ hv hb hs hr) hb hs

/-- First ID available to the remaining families, including K13 and R-III. -/
def afterTrace (first : Nat) : List Step → Nat
  | [] => first
  | s :: ss => afterTrace (s.after first) ss

theorem trace_bounds {first : Nat} {ss : List Step} (hv : valid first ss = true) :
    first ≤ afterTrace first ss ∧ bounded (afterTrace first ss) (emitTrace first ss) = true := by
  induction ss generalizing first with
  | nil => exact ⟨Nat.le_refl _, rfl⟩
  | cons s ss ih =>
    simp only [valid, Step.valid, Bool.and_eq_true] at hv
    obtain ⟨hnext, hrest⟩ := ih hv.2
    refine ⟨Nat.le_trans (s.monotone first) hnext, ?_⟩
    simp only [afterTrace, emitTrace, bounded, List.all_append, Bool.and_eq_true] at hrest ⊢
    refine ⟨?_, hrest⟩
    have stepBound := hv.1.2
    simp only [bounded, List.all_eq_true, decide_eq_true_eq] at stepBound ⊢
    exact fun c hc l hl => decide_eq_true (Nat.lt_of_lt_of_le (stepBound c hc l hl) hnext)

/-- The fast LRAT database may include external cuts and need not have
the same clause order. Its live clauses must be accounted for. -/
def Covered (db : FastClauseDB) (ss : List Step) (rest : CNF) : Prop :=
  ∀ (i : Nat) (c : Clause), db[i]? = some (some c) → c ∈ orderCNF ++ emitTrace 1939 ss ++ rest

theorem to_fast_model (T : TopologicalS2Thrackle S theta2610SimpleGraph)
    (D : EdgeOrderAndSignData S theta2610SimpleGraph T) (ss : List Step)
    {db : FastClauseDB} {rest : CNF} (cover : Covered db ss rest)
    (hv : valid 1939 ss = true)
    (hr : readings T (T.toCrossingPattern D) 1939
      (primaryAssign (T.toCrossingPattern D)) orderCNF ss)
    (b : Assign) (keep : Agrees (afterTrace 1939 ss)
      (run 1939 (primaryAssign (T.toCrossingPattern D)) ss) b)
    (hs : rest.eval b = true) : fastDbEval b db := by
  obtain ⟨hfirst, hbound⟩ := trace_bounds hv
  simp only [bounded, List.all_eq_true, decide_eq_true_eq] at hbound
  have hk := (topological_order_K_D2 T D ss hv hr).2
  have hprev : (orderCNF ++ emitTrace 1939 ss).eval b = true := by
    refine (EncoderCircuit.cnf_eval_congr _ _ _ ?_).trans hk
    intro c hc l hl
    apply keep
    rcases List.mem_append.mp hc with ho | ht
    · exact Nat.lt_of_lt_of_le (orderCNF_bounded c ho l hl) hfirst
    · exact hbound c ht l hl
  exact fun i c hi => clause_eval_of_mem ((append_iff ..).mpr ⟨hprev, hs⟩) (cover i c hi)

/-- Reduction of the chain-realized problem. For rot1 the remaining inputs
are readings for the trace and a compatible extension for the remaining
clauses. In particular, the latter must include the external T cuts.
The cube UNSAT certificates and database coverage are separate obligations. -/
theorem no_chain_of_KD_and_rest (S : S2JordanSchoenfliesModel)
    (db : FastClauseDB) (ss : List Step) (rest : CNF)
    (cover : Covered db ss rest) (hv : valid 1939 ss = true)
    (geometry : ∀ T : TopologicalS2Thrackle S theta2610SimpleGraph,
      EdgeChainRealization T → theta2610RotOf T = .rot1 →
      ∃ D : EdgeOrderAndSignData S theta2610SimpleGraph T,
        let a := primaryAssign (T.toCrossingPattern D)
        readings T (T.toCrossingPattern D) 1939 a orderCNF ss ∧
        ∃ b, Agrees (afterTrace 1939 ss) (run 1939 a ss) b ∧ rest.eval b = true)
    (leaves : ∀ c ∈ theta2610GlobalCubes293,
      ∀ a : Assign, ¬ fastDbEval a (appendCubeUnitsFast db c)) :
    ¬ ∃ T : TopologicalS2Thrackle S theta2610SimpleGraph, Nonempty (EdgeChainRealization T) := by
  rintro ⟨T, ⟨R⟩⟩
  cases hrot : theta2610RotOf T with
  | rot0 => exact theta2610_chainRealization_forbids_rot0 T R hrot
  | rot1 =>
    obtain ⟨D, hr, b, keep, hs⟩ := geometry T R hrot
    exact theta2610_293_cubes_global_unsat_fast db leaves b
      (to_fast_model T D ss cover hv hr b keep hs)

#print axioms topological_order_K_D2
#print axioms to_fast_model
#print axioms no_chain_of_KD_and_rest

end Db666.Theta2610Encoder

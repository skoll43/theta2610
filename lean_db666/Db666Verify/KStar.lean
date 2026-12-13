import Db666Verify.KPortOrder
import Db666Verify.ContinuousTopologyBridge

/-!
K-03. The star constraint in `TKEncoder._encode_cut` (tk_db666_proto.py).

Each rotation is indexed in the order of its germs at the vertex. The boundary
slots use increasing indices in the induced positive direction. The comparison
signals are the results of `prec`, whose defining clauses are separate from
the parity clauses emitted here. The last section states exactly which local
Jordan separation data are required to pass from a drawing to those clauses.
-/

namespace Db666.KStar

open KPortOrder

/-- For target one the first literal is complemented before enforcing zero.
The empty case is handled by the caller in Python, including the empty clause
when the target is impossible. No auxiliary variable is introduced. -/
def shortXor (target : Bool) : (xs : List Lit) → xs.length ≤ 3 → CNF
  | [], _ => if target then [[]] else []
  | [a], _ => [[(if target then a.neg else a).neg]]
  | [a, b], _ =>
    let x := if target then a.neg else a
    [[x.neg, b], [x, b.neg]]
  | [a, b, c], _ => tseitinXor2 (if target then a.neg else a) b c
  | _ :: _ :: _ :: _ :: _, h => False.elim (by simp at h)

theorem shortXor_iff (fn : Assign) (target : Bool) (xs : List Lit) (h : xs.length ≤ 3) :
    (shortXor target xs h).eval fn = true ↔ listXorEval fn xs = target := by
  match xs with
  | [] => cases target <;> simp [shortXor, CNF.eval, Clause.eval, listXorEval]
  | [a] =>
    cases target <;> simp only [shortXor, CNF.eval, Clause.eval, List.all_cons,
      List.all_nil, List.any_cons, List.any_nil, Bool.false_eq_true, ↓reduceIte,
      lit_eval_neg, listXorEval, List.foldl_cons, List.foldl_nil] <;>
      cases a.eval fn <;> decide
  | [a, b] =>
    cases target <;> simp only [shortXor, CNF.eval, Clause.eval, List.all_cons,
      List.all_nil, List.any_cons, List.any_nil, Bool.false_eq_true, ↓reduceIte,
      lit_eval_neg, listXorEval, List.foldl_cons, List.foldl_nil] <;>
      cases a.eval fn <;> cases b.eval fn <;> decide
  | [a, b, c] =>
    cases target <;> simp only [shortXor, tseitin_xor2_iff, Bool.false_eq_true,
      ↓reduceIte, lit_eval_neg, listXorEval, List.foldl_cons, List.foldl_nil] <;>
      cases a.eval fn <;> cases b.eval fn <;> cases c.eval fn <;> decide
  | _ :: _ :: _ :: _ :: _ => simp at h

/-- The argument order is `prec(Pa,Pc), prec(Pc,Pb), prec(Pb,Pa)`. -/
def triple (ac cb ba : Signal) : CNF :=
  shortXor (collect ac cb ba).1 (collect ac cb ba).2 (collect_length ac cb ba)

theorem triple_iff (fn : Assign) (ac cb ba : Signal) :
    (triple ac cb ba).eval fn = true ↔
      ((eval fn ac != eval fn cb) != eval fn ba) = true := by
  rw [triple, shortXor_iff, collect_iff]

variable {d L : Nat}

/-- All triples selected by the nested loops, with no clauses at degree below three. -/
def star (prec : Fin d → Fin d → Signal) : CNF :=
  (List.finRange d).flatMap fun i =>
    (List.finRange d).flatMap fun j =>
      (List.finRange d).flatMap fun k =>
        if i < j ∧ j < k then triple (prec i k) (prec k j) (prec j i) else []

private theorem eval_blocks_iff (fn : Assign) (block : Fin d → CNF) :
    CNF.eval fn ((List.finRange d).flatMap block) = true ↔
      ∀ i, (block i).eval fn = true := by
  simp only [CNF.eval, List.all_eq_true, List.mem_flatMap, List.mem_finRange, true_and]
  constructor
  · intro h i c hc
    exact h c ⟨i, hc⟩
  · rintro h c ⟨i, hc⟩
    exact h i c hc

theorem star_iff (fn : Assign) (prec : Fin d → Fin d → Signal) (slot : Fin d → Fin L)
    (distinct : ∀ i j, i ≠ j → slot i ≠ slot j)
    (correct : ∀ i j, i ≠ j → eval fn (prec i j) = decide ((slot i).val < (slot j).val)) :
    (star prec).eval fn = true ↔
      ∀ i j k, i < j → j < k →
        cwStrictBetween L (slot i).val (slot j).val (slot k).val = true := by
  simp only [star, eval_blocks_iff]
  refine forall_congr' fun i => forall_congr' fun j => forall_congr' fun k => ?_
  by_cases h : i < j ∧ j < k
  · have ik : i ≠ k := by omega
    have kj : k ≠ j := by omega
    have ji : j ≠ i := by omega
    rw [ite_eq_left h, triple_iff, correct i k ik, correct k j kj, correct j i ji,
      cwStrictBetween_xor _ _ _ (distinct i k ik) (distinct k j kj) (distinct j i ji)]
    exact ⟨fun hx _ _ => hx, fun hx => hx h.1 h.2⟩
  · rw [ite_eq_right h]
    exact ⟨fun _ hij hjk => False.elim (h ⟨hij, hjk⟩), fun _ => rfl⟩

variable {S : S2JordanSchoenfliesModel} {G : SimpleGraphFin}

/-- K1 is skipped at both endpoints of the edge that was cut. -/
def offCut (G : SimpleGraphFin) (r : Fin G.numEdges) (v : Fin G.numVerts) : Bool :=
  v != (G.endpoints r).1 && v != (G.endpoints r).2

abbrev Comparisons (G : SimpleGraphFin) :=
  (r : Fin G.numEdges) → (v : Fin G.numVerts) → offCut G r v = true →
    Fin (G.vertexDeg v) → Fin (G.vertexDeg v) → Signal

/-- All K1 parity clauses, in cut and vertex order. Inputs to `prec` need
only be supplied where the generator actually uses the rotation. -/
def family (prec : Comparisons G) : CNF :=
  (List.finRange G.numEdges).flatMap fun r =>
    (List.finRange G.numVerts).flatMap fun v =>
      if h : offCut G r v then star (prec r v h) else []

theorem family_iff (fn : Assign) (prec : Comparisons G) :
    (family prec).eval fn = true ↔
      ∀ r v h, (star (prec r v h)).eval fn = true := by
  simp only [family, eval_blocks_iff]
  refine forall_congr' fun r => forall_congr' fun v => ?_
  split
  · rename_i h
    exact ⟨fun hx _ => hx, fun hx => hx h⟩
  · rename_i h
    exact ⟨fun _ hx => False.elim (h hx), fun _ => rfl⟩

/-- A separator for the arms at positions i and k, closed outside the slit
disk. For the intermediate arm at j, the two side identifications concern
different points. The germ uses the local rotation and the landing uses the
boundary orientation. The witness requirement excludes spurious intersections
with the exterior closing arc. Constructing such a separator is geometric input. -/
structure Sector (T : TopologicalS2Thrackle S G) (a b c : Fin G.numEdges)
    (i j k : Fin d) (pa pb pc : Fin L) where
  loop : S.JordanCurve
  germ : S.Point
  landing : S.Point
  germ_off : ¬ S.curveMem loop germ
  landing_off : ¬ S.curveMem loop landing
  local_side : S.sideOf loop germ = cwStrictBetween d i.val j.val k.val
  boundary_side : S.sideOf loop landing = cwStrictBetween L pa.val pb.val pc.val
  odd_witness : S.crossOdd germ landing loop = true →
    ∃ p, S.arcInterior (T.edgeArc b) p ∧
      (S.arcInterior (T.edgeArc a) p ∨ S.arcInterior (T.edgeArc c) p)

theorem Sector.transfer {T : TopologicalS2Thrackle S G} {a b c : Fin G.numEdges}
    {i j k : Fin d} {pa pb pc : Fin L} (D : Sector T a b c i j k pa pb pc)
    (hba : b ≠ a) (hbc : b ≠ c) (adjBA : G.mustCross b a = false)
    (adjBC : G.mustCross b c = false) :
    cwStrictBetween L pa.val pb.val pc.val = cwStrictBetween d i.val j.val k.val := by
  rw [← D.boundary_side, ← D.local_side]
  by_cases h : S.sideOf D.loop D.germ = S.sideOf D.loop D.landing
  · exact h.symm
  exfalso
  obtain ⟨p, hb, ha | hc⟩ := D.odd_witness
    (S.opposite_disks_crossOdd D.loop D.germ D.landing D.germ_off D.landing_off h)
  · exact T.adj_no_interior_intersection b a p hba adjBA ⟨hb, ha⟩
  · exact T.adj_no_interior_intersection b c p hbc adjBC ⟨hb, hc⟩

private theorem common_endpoint {e f : Fin G.numEdges} {v : Fin G.numVerts}
    (he : (G.endpoints e).1 = v ∨ (G.endpoints e).2 = v)
    (hf : (G.endpoints f).1 = v ∨ (G.endpoints f).2 = v) :
    G.mustCross e f = false := by
  unfold SimpleGraphFin.mustCross SimpleGraphFin.edgesAdj
  rcases he with he | he <;> rcases hf with hf | hf <;> simp [he, hf]

/-- Satisfiability of the entire star block at one uncut vertex under the
comparison assignment, with the graph's no-interior-intersection rule.
All previously satisfied clauses remain satisfied by the same assignment. -/
theorem star_of_separation (T : TopologicalS2Thrackle S G) (v : Fin G.numVerts)
    (rot : Fin (G.vertexDeg v) → Fin G.numEdges)
    (incident : ∀ i, (G.endpoints (rot i)).1 = v ∨ (G.endpoints (rot i)).2 = v)
    (noRepeat : ∀ i j, i ≠ j → rot i ≠ rot j)
    (slot : Fin (G.vertexDeg v) → Fin L) (distinct : ∀ i j, i ≠ j → slot i ≠ slot j)
    (separate : ∀ i j k, i < j → j < k →
      Sector T (rot i) (rot j) (rot k) i j k (slot i) (slot j) (slot k))
    (fn : Assign) (prec : Fin (G.vertexDeg v) → Fin (G.vertexDeg v) → Signal)
    (correct : ∀ i j, i ≠ j → eval fn (prec i j) = decide ((slot i).val < (slot j).val)) :
    (star prec).eval fn = true := by
  apply (star_iff fn prec slot distinct correct).mpr
  intro i j k hij hjk
  rw [(separate i j k hij hjk).transfer (noRepeat j i (by omega)) (noRepeat j k (by omega))
        (common_endpoint (incident j) (incident i)) (common_endpoint (incident j) (incident k)),
      cwStrictBetween_of_lt i j k (by omega)]
  exact decide_eq_true ⟨hij, hjk⟩

end Db666.KStar

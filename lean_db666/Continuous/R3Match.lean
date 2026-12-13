import R3Descent
import R3Prefix

/-!
# Reading a flip back on the primary variables

A geometric construction need only control the signs and orders that
are actually read. In particular, neither irrelevant comparisons nor
the abstract dart permutation of a new drawing need to be identified.
-/

namespace Db666.R3

open Theta2610Encoder KSignedSum

structure Matches (P Q : Pattern) : Prop where
  sign : ∀ e f : Edge, Cross e f → P.sgn e f = Q.sgn e f
  order : ∀ e x y : Edge, Cross e x → Cross e y → x ≠ y →
    P.crossOrder e x y = Q.crossOrder e x y

variable {P Q : Pattern}

theorem Matches.refl (P : Pattern) : Matches P P := ⟨fun _ _ _ => rfl, fun _ _ _ _ _ _ => rfl⟩

theorem Matches.primary (m : Matches P Q) : primaryAssign P = primaryAssign Q := by
  funext i
  cases i with
  | zero => rfl
  | succ n =>
    rw [primaryAssign, primaryAssign]
    cases lookup : primaryKeys[n]? with
    | none => rfl
    | some k =>
      simp only [Option.map_some,Option.getD_some]
      rcases List.mem_append.mp (List.mem_of_getElem? lookup) with s|o
      · obtain ⟨e,_,em⟩ := List.mem_flatMap.mp s
        obtain ⟨f,fm,rfl⟩ := List.mem_map.mp em
        exact m.sign _ _ ((mem_independentEdges e f).mp (List.mem_filter.mp fm).1)
      · obtain ⟨e,_,em⟩ := List.mem_flatMap.mp o
        obtain ⟨x,xm,ym⟩ := List.mem_flatMap.mp em
        obtain ⟨y,m',rfl⟩ := List.mem_map.mp ym
        obtain ⟨my,lt⟩ := List.mem_filter.mp m'
        exact m.order _ _ _ ((mem_independentEdges e x).mp xm)
          ((mem_independentEdges e y).mp my) (Fin.ne_of_val_ne (of_decide_eq_true lt).ne)

theorem matches_iff : Matches P Q ↔ Agrees 1939 (primaryAssign P) (primaryAssign Q) := by
  constructor
  · intro m i _
    rw [m.primary]
  · intro keep
    constructor
    · intro e f hf
      have rev := (theta2610SimpleGraph.mustCross_symm f e).trans hf
      rw [← signLiteral_eval P _ _ hf, ← signLiteral_eval Q _ _ hf,
        Lit.eval, Lit.eval, keep _ (D2Orientation.sign_bound rev)]
    · intro e x y hx hy xy
      rw [← orderLiteral_eval P _ _ _ hx hy xy, ← orderLiteral_eval Q _ _ _ hx hy xy,
        Lit.eval, Lit.eval, keep _ (D2Orientation.order_bound hx hy xy)]

theorem Matches.adj (m : Matches P Q) {e x y : Edge} (hx : Cross e x) (hy : Cross e y)
    (h : Adj P e x y) : Adj Q e x y := by
  intro f hf fx fy
  rw [← m.order e x f hx hf fx.symm, ← m.order e y f hy hf fy.symm]
  exact h f hf fx fy

theorem Matches.free (m : Matches P Q) {t : Triple} (ht : t.Valid) (f : Free P t) : Free Q t := by
  obtain ⟨_,_,ab,ac,bc⟩ := ht
  have rev : ∀ {e g : Edge}, Cross e g → Cross g e :=
    fun {e g} h => (theta2610SimpleGraph.mustCross_symm g e).trans h
  exact ⟨m.adj ab ac f.1,m.adj (rev ab) bc f.2.1,m.adj (rev ac) (rev bc) f.2.2⟩

theorem Matches.normal (m : Matches P Q) (h : Normal P) : Normal Q := by
  rw [← requests_iff (P := Q) (a := primaryAssign P)
    (fun i _ => congrFun m.primary i)]
  exact (requests_iff (P := P) (fun _ _ => rfl)).mpr h

theorem Matches.flip_match (m : Matches P Q) {t : Triple} (ht : t.Valid) (hf : Free P t) :
    Matches (flip P t ht) (flip Q t ht) := by
  refine ⟨m.sign,?_⟩
  intro e x y hx hy xy
  rw [flip_order P t ht hf e x y hx hy, flip_order Q t ht (m.free ht hf) e x y hx hy,
    m.order e x y hx hy xy]

/-- Even before geometric realization, the transitivity clauses and
the actual R-III block have a common model with all signs fixed. -/
theorem normalize_order (P : Pattern) (first : Nat) (base : 1939 ≤ first) :
    ∃ Q n a, Moves P n Q ∧ n ≤ 508 ∧ Normal Q ∧ signs Q = signs P ∧
      Agrees first (primaryAssign Q) a ∧
      (orderCNF ++ (block first).2).eval a = true := by
  obtain ⟨Q,n,h,bound,normal,eq⟩ := normalize P
  obtain ⟨a,keep,sat⟩ := (projection (P := Q) first base (fun _ _ => rfl)).mpr normal
  have low : K13.Below first orderCNF :=
    fun c hc l hl => (orderCNF_bounded c hc l hl).trans_le base
  exact ⟨Q,n,a,h,bound,normal,eq,keep,(append_iff ..).mpr
    ⟨(low.stable keep).trans (primaryAssign_satisfies_orderCNF Q), sat⟩⟩

end Db666.R3

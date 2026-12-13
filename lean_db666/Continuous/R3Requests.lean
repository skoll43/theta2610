import R3Base

/-!
# The 508 oriented triangles and their blocker tests

The least edge fixes the direction of the reduction. The other two
sides are used for the adjacency tests as well. Enumerate the edges
in stored order to recover the original sequence of DIMACS clauses.
-/

namespace Db666.R3

open Theta2610Encoder KSignedSum

def triples : List Triple :=
  (List.finRange 18).flatMap fun a =>
    ((independentEdges a).filter fun b => decide (a < b)).flatMap fun b =>
      ((independentEdges a).filter fun c => decide (b < c) &&
        theta2610SimpleGraph.mustCross b c).map fun c => ⟨a,b,c⟩

theorem mem_triples (t : Triple) : t ∈ triples ↔ t.Valid := by
  constructor
  · intro h
    obtain ⟨a,_,ma⟩ := List.mem_flatMap.mp h
    obtain ⟨b,mb,mc⟩ := List.mem_flatMap.mp ma
    obtain ⟨c,hc,eq⟩ := List.mem_map.mp mc
    subst t
    obtain ⟨ab,lt⟩ := List.mem_filter.mp mb
    obtain ⟨ac,bc⟩ := List.mem_filter.mp hc
    obtain ⟨lt',ind⟩ := Bool.and_eq_true_iff.mp bc
    exact ⟨of_decide_eq_true lt, of_decide_eq_true lt', (mem_independentEdges a b).mp ab,
      (mem_independentEdges a c).mp ac, ind⟩
  · rintro ⟨lt,bc,ab,ac,ind⟩
    exact List.mem_flatMap.mpr ⟨t.a,List.mem_finRange _,List.mem_flatMap.mpr
      ⟨t.b,List.mem_filter.mpr ⟨(mem_independentEdges _ _).mpr ab,decide_eq_true lt⟩,
       List.mem_map.mpr ⟨t.c, List.mem_filter.mpr ⟨(mem_independentEdges _ _).mpr ac,
         Bool.and_eq_true_iff.mpr ⟨decide_eq_true bc,ind⟩⟩,rfl⟩⟩⟩

set_option maxRecDepth 5000 in
set_option maxHeartbeats 1000000 in
theorem triples_length : triples.length = 508 := by decide

def others (e x y : Edge) : List Edge :=
  (independentEdges e).filter fun f => decide (f ≠ x ∧ f ≠ y)

theorem mem_others {e x y f : Edge} :
    f ∈ others e x y ↔ Cross e f ∧ f ≠ x ∧ f ≠ y := by
  simp only [others, List.mem_filter, mem_independentEdges, decide_eq_true_eq, Cross]

def testsOn (e x y : Edge) : List (Lit × Lit) :=
  (others e x y).map fun f => (orderLiteral e x f, orderLiteral e y f)

def request (t : Triple) : Request :=
  ⟨testsOn t.a t.b t.c ++ testsOn t.b t.a t.c ++ testsOn t.c t.a t.b,
    orderLiteral t.a t.b t.c⟩

def requests : List Request := triples.map request

theorem tests_small {e x y : Edge} (hx : Cross e x) (hy : Cross e y) :
    ∀ p ∈ testsOn e x y, p.1.var < 1939 ∧ p.2.var < 1939 := by
  intro p hp
  obtain ⟨f,m,rfl⟩ := List.mem_map.mp hp
  obtain ⟨hf,fx,fy⟩ := mem_others.mp m
  exact ⟨D2Orientation.order_bound hx hf fx.symm, D2Orientation.order_bound hy hf fy.symm⟩

theorem requests_small : ∀ r ∈ requests, r.Small := by
  intro r m
  obtain ⟨t,ht,rfl⟩ := List.mem_map.mp m
  obtain ⟨_,lt,ab,ac,bc⟩ := (mem_triples t).mp ht
  have symm : ∀ {e f : Edge}, Cross e f → Cross f e :=
    fun {e f} h => (theta2610SimpleGraph.mustCross_symm f e).trans h
  refine ⟨?_, D2Orientation.order_bound ab ac lt.ne⟩
  simp only [request, List.forall_mem_append]
  exact ⟨⟨tests_small ab ac, tests_small (symm ab) bc⟩, tests_small (symm ac) (symm bc)⟩

variable {P : Pattern} {a : Assign}

private theorem read_order (keep : Agrees 1939 (primaryAssign P) a)
    {e x y : Edge} (hx : Cross e x) (hy : Cross e y) (ne : x ≠ y) :
    (orderLiteral e x y).eval a = P.crossOrder e x y := by
  rw [← orderLiteral_eval P e x y hx hy ne, Lit.eval, Lit.eval, keep _ (D2Orientation.order_bound hx hy ne)]

theorem tests_adj (keep : Agrees 1939 (primaryAssign P) a)
    {e x y : Edge} (hx : Cross e x) (hy : Cross e y) :
    (∀ p ∈ testsOn e x y, p.1.eval a = p.2.eval a) ↔ Adj P e x y := by
  simp only [testsOn, List.forall_mem_map, mem_others, and_imp]
  constructor
  · intro h f hf fx fy
    rw [← read_order keep hx hf fx.symm, ← read_order keep hy hf fy.symm]
    exact h f hf fx fy
  · intro h f hf fx fy
    rw [read_order keep hx hf fx.symm, read_order keep hy hf fy.symm]
    exact h f hf fx fy

theorem request_iff (keep : Agrees 1939 (primaryAssign P) a)
    {t : Triple} (ht : t.Valid) :
    (request t).Holds a ↔ (Free P t → P.crossOrder t.a t.b t.c = true) := by
  obtain ⟨_,lt,ab,ac,bc⟩ := ht
  have symm : ∀ {e f : Edge}, Cross e f → Cross f e :=
    fun {e f} h => (theta2610SimpleGraph.mustCross_symm f e).trans h
  rw [Request.Holds, ← not_iff_not] -- pass to failure of a request
  simp only [request, not_or, not_exists, not_and, not_not, ne_eq, List.forall_mem_append,
    tests_adj keep ab ac, tests_adj keep (symm ab) bc, tests_adj keep (symm ac) (symm bc),
    read_order keep ab ac lt.ne, not_imp, Free, and_assoc]

theorem requests_iff (keep : Agrees 1939 (primaryAssign P) a) :
    (∀ r ∈ requests, r.Holds a) ↔ Normal P := by
  simp only [requests, List.forall_mem_map, mem_triples]
  exact forall_congr' fun _ => forall_congr' fun ht => request_iff keep ht

end Db666.R3

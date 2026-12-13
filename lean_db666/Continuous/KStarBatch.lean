import KStarUse
import KCache

/-!
# K1 generation in cut and vertex order

On Θ(2,6,10) the only eligible rotations have degree three. At each such
vertex the three distinct comparison keys appear in the order ac, cb, ba.
Keys at different vertices cannot coincide, as both labels carry the vertex.
The comparison clauses precede the parity clauses of the same vertex.
-/

namespace Db666.KCompare

open Theta2610Encoder

def starBlock (mirror : Bool) (r : Edge) (z : Fin 17) (id : Label × Label → Nat) : CNF :=
  if KStar.offCut theta2610SimpleGraph r z then
    if large : 3 ≤ (legs mirror z).length then
      let a := (legs mirror z).get ⟨0, by omega⟩
      let b := (legs mirror z).get ⟨1, by omega⟩
      let c := (legs mirror z).get ⟨2, by omega⟩
      (prec mirror r a c (id (key a c))).2 ++
        (prec mirror r c b (id (key c b))).2 ++
        (prec mirror r b a (id (key b a))).2 ++ k1 mirror r z id
    else []
  else []

def starCut (mirror : Bool) (r : Edge) (id : Label × Label → Nat) : CNF :=
  (List.finRange 17).flatMap fun z => starBlock mirror r z id

def starBatch (mirror : Bool) (id : Edge → Label × Label → Nat) : CNF :=
  (List.finRange 18).flatMap fun e => starCut mirror e (id e)

private theorem star_use_at {mirror : Bool} {e : Edge} {z : Fin 17}
    (off : KStar.offCut theta2610SimpleGraph e z = true) (large : 3 ≤ (legs mirror z).length)
    (i j : Fin (legs mirror z).length) :
    starUse mirror e ((legs mirror z).get i) ((legs mirror z).get j) :=
  ⟨z, off, large, List.get_mem _ i, List.get_mem _ j⟩

theorem starBatch_sat (mirror : Bool) (id : Edge → Label × Label → Nat) (fn : Assign)
    (defs : ∀ e p q, starUse mirror e p q → Valid e p → Valid e q → p ≠ q →
      (prec mirror e p q (id e (key p q))).2.eval fn = true)
    (stars : ∀ e z, (k1 mirror e z (id e)).eval fn = true) :
    (starBatch mirror id).eval fn = true := by
  simp only [starBatch, starCut, KSignedSum.blocks_iff, List.mem_finRange, true_implies]
  intro e z
  unfold starBlock
  split
  · rename_i off
    split
    · rename_i large
      have h (i j : Fin (legs mirror z).length) (ne : i ≠ j) :=
        defs e _ _ (star_use_at off large i j) (leg_valid mirror e z off i)
          (leg_valid mirror e z off j) (leg_ne mirror z ne)
      simp only [KSignedSum.append_iff]
      exact ⟨⟨⟨h _ _ (by simp), h _ _ (by simp)⟩, h _ _ (by simp)⟩, stars e z⟩
    · rfl
  · rfl

private theorem star_three {d : Nat} (p : Fin d → Fin d → KPortOrder.Signal)
    (hd : d = 3) : KStar.star p =
      KStar.triple (p ⟨0, by omega⟩ ⟨2, by omega⟩) (p ⟨2, by omega⟩ ⟨1, by omega⟩)
        (p ⟨1, by omega⟩ ⟨0, by omega⟩) := by
  subst d
  simp [KStar.star, show List.finRange 3 = [0,1,2] by rfl]

private theorem k1_triple {mirror : Bool} {e : Edge} {z : Fin 17}
    (id : Label × Label → Nat) (off : KStar.offCut theta2610SimpleGraph e z = true)
    (large : 3 ≤ (legs mirror z).length) :
    k1 mirror e z id =
      let a := (legs mirror z).get ⟨0, by omega⟩
      let b := (legs mirror z).get ⟨1, by omega⟩
      let c := (legs mirror z).get ⟨2, by omega⟩
      KStar.triple (signal mirror e id a c) (signal mirror e id c b) (signal mirror e id b a) := by
  have hd : (legs mirror z).length = 3 := by
    simp only [legs, List.length_map, D2ThetaRotation.rotation_length] at large ⊢
    split at large <;> split <;> first | contradiction | omega
  rw [k1, ite_eq_left off]
  exact star_three _ hd

def SignalBelow (n : Nat) : KPortOrder.Signal → Prop
  | .inl _ => True
  | .inr l => l.var < n

def ClausesBelow (n : Nat) (cs : CNF) : Prop := ∀ cl ∈ cs, ∀ l ∈ cl, l.var < n

variable {n : Nat}

theorem SignalBelow.flip {s : KPortOrder.Signal} (h : SignalBelow n s) :
    SignalBelow n (KPortOrder.flip s) := by
  cases s <;> exact h

theorem ClausesBelow.append {cs ds : CNF} (h : ClausesBelow n cs) (k : ClausesBelow n ds) :
    ClausesBelow n (cs ++ ds) := by
  intro cl mem
  exact (List.mem_append.mp mem).elim (h cl) (k cl)

theorem ClausesBelow.nil : ClausesBelow n [] := by simp [ClausesBelow]

theorem bankCNF_below {a b ord z : Lit} (ha : a.var < n) (hb : b.var < n)
    (ho : ord.var < n) (hz : z.var < n) : ClausesBelow n (KPortOrder.bankCNF a b ord z) := by
  simp [ClausesBelow, KPortOrder.bankCNF, Lit.neg, ha, hb, ho, hz]

private theorem bankLiteral_below {r : Edge} {p : Label} (hn : 1939 ≤ n)
    (hc : theta2610SimpleGraph.mustCross r p.1 = true) : (bankLiteral r p).var < n := by
  unfold bankLiteral KPortOrder.bankLit
  split <;> exact Nat.lt_of_lt_of_le (D2Orientation.sign_bound hc) hn

theorem canonical_below (mirror : Bool) (r : Edge) (p q : Label) (i : Nat)
    (hn : 1939 ≤ n) (hi : Needs mirror r p q → i < n) :
    SignalBelow n (canonical mirror r p q i).1 ∧ ClausesBelow n (canonical mirror r p q i).2 := by
  unfold canonical operand
  by_cases hc : theta2610SimpleGraph.mustCross r p.1 = true <;>
    by_cases hd : theta2610SimpleGraph.mustCross r q.1 = true
  · have hp := bankLiteral_below (p := p) hn hc
    have hq := bankLiteral_below (p := q) hn hd
    rw [ite_eq_left hc, ite_eq_left hd, KPortOrder.prec]
    split
    · exact ⟨hp, ClausesBelow.nil⟩
    · rename_i ne
      have ho := Nat.lt_of_lt_of_le (D2Orientation.order_bound hc hd ne) hn
      have hz := hi ((needs_iff mirror r p q).mpr ⟨hc, hd, ne⟩)
      exact ⟨hz, bankCNF_below hp hq ho hz⟩
  · have hp := bankLiteral_below (p := p) hn hc
    rw [ite_eq_left hc, ite_eq_right hd]
    unfold cornerPort
    split
    · exact ⟨hp, ClausesBelow.nil⟩
    · exact ⟨trivial, ClausesBelow.nil⟩
  · have hq := bankLiteral_below (p := q) hn hd
    rw [ite_eq_right hc, ite_eq_left hd]
    unfold cornerPort
    split
    · exact ⟨hq, ClausesBelow.nil⟩
    · exact ⟨trivial, ClausesBelow.nil⟩
  · rw [ite_eq_right hc, ite_eq_right hd]
    unfold cornerPort
    split <;> split <;> exact ⟨trivial, ClausesBelow.nil⟩

theorem prec_below (mirror : Bool) (r : Edge) (p q : Label) (i : Nat)
    (hn : 1939 ≤ n) (hi : Needs mirror r p q → i < n) :
    SignalBelow n (prec mirror r p q i).1 ∧ ClausesBelow n (prec mirror r p q i).2 := by
  unfold prec
  split
  · have bound := canonical_below mirror r q p i hn (fun rev => hi (by
      obtain ⟨a, b, ne⟩ := (needs_iff mirror r q p).mp rev
      exact (needs_iff mirror r p q).mpr ⟨b, a, Ne.symm ne⟩))
    exact ⟨bound.1.flip, bound.2⟩
  · exact canonical_below mirror r p q i hn hi

theorem collect_below {a b c : KPortOrder.Signal}
    (ha : SignalBelow n a) (hb : SignalBelow n b) (hc : SignalBelow n c) :
    ∀ l ∈ (KPortOrder.collect a b c).2, l.var < n := by
  cases a <;> cases b <;> cases c <;>
    simp [KPortOrder.collect, KPortOrder.peel, SignalBelow] at * <;> simp [*]

theorem shortXor_below (target : Bool) (ls : List Lit) (hlen : ls.length ≤ 3)
    (h : ∀ l ∈ ls, l.var < n) : ClausesBelow n (KStar.shortXor target ls hlen) := by
  match ls with
  | [] => cases target <;> simp [ClausesBelow, KStar.shortXor]
  | [_] | [_, _] | [_, _, _] =>
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    cases target <;> simp [ClausesBelow, KStar.shortXor, tseitinXor2, Lit.neg] <;> grind
  | _ :: _ :: _ :: _ :: _ => simp at hlen

theorem triple_below {a b c : KPortOrder.Signal}
    (ha : SignalBelow n a) (hb : SignalBelow n b) (hc : SignalBelow n c) :
    ClausesBelow n (KStar.triple a b c) :=
  shortXor_below _ _ _ (collect_below ha hb hc)

theorem starBlock_below (mirror : Bool) (e : Edge) (z : Fin 17) (id : Label × Label → Nat)
    (hn : 1939 ≤ n) (bounded : ∀ k, Demand mirror (starUse mirror) e k → id k < n) :
    ClausesBelow n (starBlock mirror e z id) := by
  unfold starBlock
  split
  · rename_i off
    split
    · rename_i large
      have h (i j : Fin (legs mirror z).length) (ne : i ≠ j) :=
        prec_below mirror e ((legs mirror z).get i) ((legs mirror z).get j)
          (id (key ((legs mirror z).get i) ((legs mirror z).get j))) hn fun need =>
          bounded _ ⟨_, _, star_use_at off large i j, leg_valid mirror e z off i,
            leg_valid mirror e z off j, leg_ne mirror z ne, need, rfl⟩
      have ac := h ⟨0, by omega⟩ ⟨2, by omega⟩ (by simp)
      have cb := h ⟨2, by omega⟩ ⟨1, by omega⟩ (by simp)
      have ba := h ⟨1, by omega⟩ ⟨0, by omega⟩ (by simp)
      rw [k1_triple id off large]
      exact ((ac.2.append cb.2).append ba.2).append (triple_below ac.1 cb.1 ba.1)
    · exact ClausesBelow.nil
  · exact ClausesBelow.nil

theorem starBatch_below (mirror : Bool) (id : Edge → Label × Label → Nat)
    (bounded : ∀ e k, Demand mirror (starUse mirror) e k → id e k < 49771) :
    ∀ cl ∈ starBatch mirror id, ∀ l ∈ cl, l.var < 49771 := by
  intro cl mem
  obtain ⟨e, _, row⟩ := List.mem_flatMap.mp mem
  obtain ⟨z, _, block⟩ := List.mem_flatMap.mp row
  exact starBlock_below mirror e z (id e) (by decide) (bounded e) cl block

end Db666.KCompare

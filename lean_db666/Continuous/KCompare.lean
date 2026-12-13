import Db666Verify.D2ThetaRotation
import Db666Verify.D2Orientation
import Db666Verify.KStar

/-!
# K-01 and K1 on Θ(2,6,10)

A label is the edge followed by the exterior vertex of its leg.
The comparator first orders the labels for cache lookup. Its four
boundary stretches start on the left bank of the directed cut edge.
The executable queries use only the graph, the rotation bit and IDs.
Geometric positions are computed separately from a crossing pattern.
-/

namespace Db666.KCompare

open Theta2610Encoder D2ThetaRotation D2Corners D2Incidence KSignedSum

abbrev Label := Edge × Fin 17
abbrev Port := KPortOrder.Port 18 18 18

def Valid (r : Edge) (p : Label) : Prop :=
  Incident theta2610SimpleGraph p.1 p.2 ∧ ¬ Incident theta2610SimpleGraph r p.2

def tail (r : Edge) : Fin 17 := (theta2610SimpleGraph.endpoints r).1
def head (r : Edge) : Fin 17 := (theta2610SimpleGraph.endpoints r).2

def touches (e : Edge) (z : Fin 17) : Bool := z == tail e || z == head e

def corner (mirror : Bool) (r : Edge) (z : Fin 17) : List Edge :=
  cornerListCW (rotation mirror z) r

def cornerIndex (mirror : Bool) (r : Edge) (z : Fin 17) (e : Edge) : Fin 18 :=
  ⟨(corner mirror r z).idxOf e, by
    apply Nat.lt_of_le_of_lt List.idxOf_le_length
    simp only [corner, cornerListCW, List.length_append, List.length_reverse,
      List.length_take, List.length_drop, rotation_length]
    split <;> omega⟩

def atTail (p : Label) : Bool := p.2 == tail p.1

def bankLiteral (r : Edge) (p : Label) : Lit :=
  KPortOrder.bankLit (signLiteral p.1 r) (atTail p)

def cornerPort (mirror : Bool) (r e : Edge) : Port :=
  if touches e (head r) then .head (cornerIndex mirror r (head r) e)
  else .tail (cornerIndex mirror r (tail r) e)

/-- Bank ranks are compared only for equality by the syntactic emitter.
The original edge index supplies this equality test without a model. -/
def operand (mirror : Bool) (r : Edge) (p : Label) : Port :=
  if theta2610SimpleGraph.mustCross r p.1 then .bank p.1 false
  else cornerPort mirror r p.1

def port (mirror : Bool) (r : Edge) (pat : Pattern) (p : Label) : Port :=
  if hc : theta2610SimpleGraph.mustCross r p.1 = true then
    .bank (D2Orientation.rankAlong pat r true p.1 hc) (pat.sgn p.1 r == atTail p)
  else cornerPort mirror r p.1

def swapped (p q : Label) : Bool :=
  decide (q.1 < p.1 ∨ (q.1 = p.1 ∧ q.2 < p.2))

def key (p q : Label) : Label × Label :=
  if swapped p q then (q, p) else (p, q)

def canonical (mirror : Bool) (r : Edge) (p q : Label) (start : Nat) :
    KPortOrder.Signal × CNF :=
  KPortOrder.prec (operand mirror r p) (operand mirror r q)
    (bankLiteral r p) (bankLiteral r q) (orderLiteral r p.1 q.1) ⟨start, true⟩

/-- A cache miss emits the clauses for the canonical key. Both polarities
of that key refer to the same output variable. -/
def prec (mirror : Bool) (r : Edge) (p q : Label) (start : Nat) :
    KPortOrder.Signal × CNF :=
  if swapped p q then
    let c := canonical mirror r q p start
    (KPortOrder.flip c.1, c.2)
  else canonical mirror r p q start

def legs (mirror : Bool) (z : Fin 17) : List Label :=
  (rotation mirror z).map fun e => (e, z)

def signal (mirror : Bool) (r : Edge) (id : Label × Label → Nat) (p q : Label) :
    KPortOrder.Signal :=
  (prec mirror r p q (id (key p q))).1

/-- The parity clauses of K1 at one vertex. Definitions of fresh
comparators are issued at their first lookup, separately from this block. -/
def k1 (mirror : Bool) (r : Edge) (z : Fin 17) (id : Label × Label → Nat) : CNF :=
  if KStar.offCut theta2610SimpleGraph r z then
    let xs := legs mirror z
    KStar.star (fun i j : Fin xs.length => signal mirror r id (xs.get i) (xs.get j))
  else []

variable {r : Edge} {p q : Label} {mirror : Bool} {pat : Pattern} {fn : Assign}

theorem touches_iff (e : Edge) (z : Fin 17) :
    touches e z = true ↔ Incident theta2610SimpleGraph e z := by
  rw [touches, Bool.or_eq_true]
  exact or_congr beq_iff_eq beq_iff_eq

theorem Valid.ne (hp : Valid r p) : p.1 ≠ r :=
  fun eq => hp.2 (eq ▸ hp.1)

theorem Valid.adjacent (hp : Valid r p)
    (dep : ¬theta2610SimpleGraph.mustCross r p.1 = true) :
    Incident theta2610SimpleGraph p.1 (head r) ∨ Incident theta2610SimpleGraph p.1 (tail r) := by
  rw [theta2610SimpleGraph.distinct_edges_adj_xor_mustCross (Ne.symm hp.ne)] at dep
  have adj : theta2610SimpleGraph.edgesAdj r p.1 = true := by
    cases h : theta2610SimpleGraph.edgesAdj r p.1 <;> simp [h] at dep ⊢
  simp only [SimpleGraphFin.edgesAdj, Bool.and_eq_true, Bool.or_eq_true,
    beq_iff_eq, ← Fin.ext_iff] at adj
  rcases adj.2 with ((a | b) | c) | d
  · exact .inr (.inl a)
  · exact .inr (.inr b)
  · exact .inl (.inl c)
  · exact .inl (.inr d)

theorem corner_mem_iff (mirror : Bool) {v : Fin 17}
    (rv : Incident theta2610SimpleGraph r v) (e : Edge) :
    e ∈ corner mirror r v ↔ Incident theta2610SimpleGraph e v ∧ e ≠ r := by
  rw [corner, mem_corner_iff (rotation_nodup mirror v) ((mem_rotation_iff mirror v r).mpr rv),
    mem_rotation_iff]

private theorem corner_inj {v : Fin 17} (rv : Incident theta2610SimpleGraph r v)
    (hp : Valid r p) (hq : Valid r q)
    (pv : Incident theta2610SimpleGraph p.1 v) (qv : Incident theta2610SimpleGraph q.1 v)
    (eq : cornerIndex mirror r v p.1 = cornerIndex mirror r v q.1) : p = q := by
  have lt := List.idxOf_lt_length_iff.mpr ((corner_mem_iff mirror rv p.1).mpr ⟨pv, hp.ne⟩)
  have lt' := List.idxOf_lt_length_iff.mpr ((corner_mem_iff mirror rv q.1).mpr ⟨qv, hq.ne⟩)
  have edge : p.1 = q.1 := by
    have same : (corner mirror r v).idxOf p.1 = (corner mirror r v).idxOf q.1 :=
      congrArg Fin.val eq
    exact (List.getElem_idxOf lt).symm.trans
      (Eq.trans (by congr 1) (List.getElem_idxOf lt'))
  have a := hp.1
  have b := hq.1
  have ha : p.2 ≠ v := fun e => hp.2 (e.symm ▸ rv)
  have hb : q.2 ≠ v := fun e => hq.2 (e.symm ▸ rv)
  exact Prod.ext edge (by grind [Incident])

private theorem cornerPort_inj (hp : Valid r p) (hq : Valid r q)
    (dp : ¬theta2610SimpleGraph.mustCross r p.1 = true)
    (dq : ¬theta2610SimpleGraph.mustCross r q.1 = true)
    (eq : cornerPort mirror r p.1 = cornerPort mirror r q.1) : p = q := by
  unfold cornerPort at eq
  split at eq <;> split at eq
  · rename_i a b
    exact corner_inj (v := head r) (.inr rfl) hp hq ((touches_iff ..).mp a)
      ((touches_iff ..).mp b) (KPortOrder.Port.head.inj eq)
  · contradiction
  · contradiction
  · rename_i a b
    exact corner_inj (v := tail r) (.inl rfl) hp hq
      ((hp.adjacent dp).resolve_left fun h => a ((touches_iff ..).mpr h))
      ((hq.adjacent dq).resolve_left fun h => b ((touches_iff ..).mpr h))
      (KPortOrder.Port.tail.inj eq)

theorem port_injective (mirror : Bool) (r : Edge) (pat : Pattern) {p q : Label}
    (hp : Valid r p) (hq : Valid r q) (eq : port mirror r pat p = port mirror r pat q) :
    p = q := by
  unfold port at eq
  split at eq <;> split at eq
  · rename_i hc hd
    obtain ⟨rank, side⟩ := KPortOrder.Port.bank.inj eq
    have edge : p.1 = q.1 := by
      by_cases ne : p.1 = q.1
      · exact ne
      · exact (D2Orientation.rankAlong_ne pat true hc hd ne rank).elim
    rw [edge] at side
    have atEq : atTail p = atTail q := by
      cases h : pat.sgn q.1 r <;> simpa [h] using side
    have a := hp.1
    have b := hq.1
    exact Prod.ext edge (by grind [atTail, tail, Incident])
  · unfold cornerPort at eq
    split at eq <;> contradiction
  · unfold cornerPort at eq
    split at eq <;> contradiction
  · exact cornerPort_inj hp hq (by assumption) (by assumption) eq

def slot (mirror : Bool) (r : Edge) (pat : Pattern) (z : Fin 17)
    (i : Fin (legs mirror z).length) : Fin 72 :=
  (port mirror r pat ((legs mirror z).get i)).slot

theorem legs_nodup (mirror : Bool) (z : Fin 17) : (legs mirror z).Nodup :=
  List.pairwise_map.mpr <| (rotation_nodup mirror z).imp fun ne eq =>
    ne (congrArg Prod.fst eq)

theorem leg_valid (mirror : Bool) (r : Edge) (z : Fin 17)
    (off : KStar.offCut theta2610SimpleGraph r z = true) (i : Fin (legs mirror z).length) :
    Valid r ((legs mirror z).get i) := by
  obtain ⟨e, he, eq⟩ := List.mem_map.mp ((legs mirror z).get_mem i)
  rw [← eq]
  refine ⟨(mem_rotation_iff mirror z e).mp he, ?_⟩
  simp only [KStar.offCut, Bool.and_eq_true] at off
  exact fun hit => hit.elim (bne_iff_ne.mp off.1) (bne_iff_ne.mp off.2)

theorem leg_ne (mirror : Bool) (z : Fin 17) {i j : Fin (legs mirror z).length}
    (ne : i ≠ j) : (legs mirror z).get i ≠ (legs mirror z).get j :=
  fun eq => ne (Fin.ext ((legs_nodup mirror z).eq_of_getElem_eq i.isLt j.isLt eq))

theorem slot_ne (mirror : Bool) (r : Edge) (pat : Pattern) (z : Fin 17)
    (off : KStar.offCut theta2610SimpleGraph r z = true)
    (i j : Fin (legs mirror z).length) (ne : i ≠ j) : slot mirror r pat z i ≠ slot mirror r pat z j :=
  KPortOrder.slot_ne fun eq => leg_ne mirror z ne
    (port_injective mirror r pat (leg_valid mirror r z off i) (leg_valid mirror r z off j) eq)

private theorem rank_eq_iff (pat : Pattern) {e f : Edge}
    (he : theta2610SimpleGraph.mustCross r e = true)
    (hf : theta2610SimpleGraph.mustCross r f = true) :
    D2Orientation.rankAlong pat r true e he = D2Orientation.rankAlong pat r true f hf ↔ e = f := by
  constructor
  · intro eq
    by_cases h : e = f
    · exact h
    · exact (D2Orientation.rankAlong_ne pat true he hf h eq).elim
  · rintro rfl
    rfl

theorem bank_input (mirror : Bool) (r : Edge) (p : Label)
    (keep : Agrees 1939 (primaryAssign pat) fn) :
    KPortOrder.BankInput fn (port mirror r pat p) (bankLiteral r p) := by
  unfold port
  split
  · rename_i hc
    have se : (signLiteral p.1 r).eval fn = pat.sgn p.1 r :=
      D2Orientation.sgnAlong_eval keep true hc
    simp only [KPortOrder.BankInput, bankLiteral, KPortOrder.bankLit_eval, se]
  · unfold cornerPort
    split <;> trivial

theorem order_input (mirror : Bool) (r : Edge) (p q : Label)
    (keep : Agrees 1939 (primaryAssign pat) fn) :
    KPortOrder.OrderInput fn (port mirror r pat p) (port mirror r pat q)
      (orderLiteral r p.1 q.1) := by
  unfold port
  split <;> split
  · rename_i hc hd
    intro ne
    exact D2Orientation.ordAlong_rank keep true hc hd fun h => ne ((rank_eq_iff pat hc hd).mpr h)
  all_goals unfold cornerPort
  all_goals repeat' first | trivial | split

theorem canonical_port (mirror : Bool) (r : Edge) (pat : Pattern) (p q : Label) (start : Nat) :
    canonical mirror r p q start = KPortOrder.prec (port mirror r pat p) (port mirror r pat q)
      (bankLiteral r p) (bankLiteral r q) (orderLiteral r p.1 q.1) ⟨start, true⟩ := by
  unfold canonical operand port
  by_cases hc : theta2610SimpleGraph.mustCross r p.1 = true <;>
    by_cases hd : theta2610SimpleGraph.mustCross r q.1 = true
  · rw [ite_eq_left hc, ite_eq_left hd, dite_eq_left hc, dite_eq_left hd, KPortOrder.prec, KPortOrder.prec]
    simp only [rank_eq_iff]
  · rw [ite_eq_left hc, ite_eq_right hd, dite_eq_left hc, dite_eq_right hd]
    unfold cornerPort
    split <;> rfl
  · rw [ite_eq_right hc, ite_eq_left hd, dite_eq_right hc, dite_eq_left hd]
    unfold cornerPort
    split <;> rfl
  · rw [ite_eq_right hc, ite_eq_right hd, dite_eq_right hc, dite_eq_right hd]

theorem canonical_iff (mirror : Bool) (start : Nat) (keep : Agrees 1939 (primaryAssign pat) fn)
    (hp : Valid r p) (hq : Valid r q) (ne : p ≠ q) :
    (canonical mirror r p q start).2.eval fn = true ↔
      KPortOrder.eval fn (canonical mirror r p q start).1 =
        KPortOrder.before (port mirror r pat p) (port mirror r pat q) := by
  rw [canonical_port mirror r pat]
  exact KPortOrder.prec_iff fn _ _ _ _ _ _ (fun eq => ne (port_injective mirror r pat hp hq eq))
    (bank_input mirror r p keep) (bank_input mirror r q keep) (order_input mirror r p q keep)

theorem prec_iff (mirror : Bool) (start : Nat) (keep : Agrees 1939 (primaryAssign pat) fn)
    (hp : Valid r p) (hq : Valid r q) (ne : p ≠ q) :
    (prec mirror r p q start).2.eval fn = true ↔
      KPortOrder.eval fn (prec mirror r p q start).1 =
        KPortOrder.before (port mirror r pat p) (port mirror r pat q) := by
  unfold prec
  split
  · have rev : (!KPortOrder.before (port mirror r pat q) (port mirror r pat p)) =
        KPortOrder.before (port mirror r pat p) (port mirror r pat q) := by
      have neq : port mirror r pat p ≠ port mirror r pat q :=
        fun eq => ne (port_injective mirror r pat hp hq eq)
      exact KPortOrder.flip_cached neq fn
        (.inl (KPortOrder.before (port mirror r pat q) (port mirror r pat p))) rfl
    simp only [KPortOrder.eval_flip]
    rw [canonical_iff mirror start keep hq hp (Ne.symm ne), ← rev]
    exact ⟨congrArg (!·), Bool.not_inj⟩
  · exact canonical_iff mirror start keep hp hq ne

theorem k1_skipped (mirror : Bool) (r : Edge) (z : Fin 17) (id : Label × Label → Nat)
    (hit : Incident theta2610SimpleGraph r z) : k1 mirror r z id = [] := by
  have onCut : ¬ KStar.offCut theta2610SimpleGraph r z = true := by
    intro off
    simp only [KStar.offCut, Bool.and_eq_true] at off
    exact hit.elim (bne_iff_ne.mp off.1) (bne_iff_ne.mp off.2)
  rw [k1, ite_eq_right onCut]

private theorem star_two {d : Nat} (prec : Fin d → Fin d → KPortOrder.Signal)
    (hd : d = 2) : KStar.star prec = [] := by
  subst d
  rfl

/-- K1 emits no clauses at degree two. At degree three the three unordered
pairs suffice, because the reverse query has the same definition clauses. -/
theorem k1_iff (mirror : Bool) (r : Edge) (z : Fin 17) (id : Label × Label → Nat)
    (off : KStar.offCut theta2610SimpleGraph r z = true)
    (keep : Agrees 1939 (primaryAssign pat) fn)
    (definitions : 3 ≤ (legs mirror z).length → ∀ i j : Fin (legs mirror z).length, i ≠ j →
      let p := (legs mirror z).get i
      let q := (legs mirror z).get j
      (prec mirror r p q (id (key p q))).2.eval fn = true) :
    (k1 mirror r z id).eval fn = true ↔
      ∀ i j k : Fin (legs mirror z).length, i < j → j < k →
        cwStrictBetween 72 (slot mirror r pat z i).val (slot mirror r pat z j).val
          (slot mirror r pat z k).val = true := by
  rw [k1, ite_eq_left off]
  by_cases large : 3 ≤ (legs mirror z).length
  · refine KStar.star_iff fn _ (slot mirror r pat z) (slot_ne mirror r pat z off) ?_
    intro i j ne
    exact (prec_iff mirror _ keep (leg_valid mirror r z off i) (leg_valid mirror r z off j)
      (leg_ne mirror z ne)).mp (definitions large i j ne)
  · have small : (legs mirror z).length = 2 := by
      simp only [legs, List.length_map, rotation_length] at large ⊢
      split at large <;> split <;> first | contradiction | omega
    rw [star_two _ small]
    exact ⟨fun _ i j k hij hjk => False.elim (by omega), fun _ => rfl⟩

theorem swapped_rev (ne : p ≠ q) : swapped q p = !swapped p q := by
  have neq : p.1 ≠ q.1 ∨ p.2 ≠ q.2 := by
    by_cases he : p.1 = q.1
    · exact Or.inr fun hv => ne (Prod.ext he hv)
    · exact Or.inl he
  simp only [swapped]
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not]
  grind

theorem key_symm (p q : Label) : key p q = key q p := by
  by_cases ne : p = q
  · rw [ne]
  · unfold key
    rw [swapped_rev ne]
    cases swapped p q <;> rfl

private theorem flip_twice (s : KPortOrder.Signal) :
    KPortOrder.flip (KPortOrder.flip s) = s := by
  cases s <;> simp [KPortOrder.flip, Lit.neg]

theorem prec_flip (mirror : Bool) (r : Edge) (start : Nat) (ne : p ≠ q) :
    prec mirror r q p start =
      (KPortOrder.flip (prec mirror r p q start).1, (prec mirror r p q start).2) := by
  unfold prec
  rw [swapped_rev ne]
  cases swapped p q <;> simp [flip_twice]

end Db666.KCompare

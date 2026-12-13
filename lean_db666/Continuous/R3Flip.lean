import R3Base

/-!
# Reidemeister III on crossing orders

On each of the three edges pull the order back by a transposition of
the other two. This always gives an involution on crossing patterns.
For a free triple the two entries are adjacent in all three orders, so
only their mutual comparisons change. Signs and rotations are retained.
-/

namespace Db666.R3

open Theta2610Encoder

def Pair (i j x y : Edge) : Prop :=
  (x = i ∧ y = j) ∨ (x = j ∧ y = i)

instance (i j x y : Edge) : Decidable (Pair i j x y) := by
  unfold Pair
  infer_instance

def Affected (t : Triple) (e x y : Edge) : Prop :=
  (e = t.a ∧ Pair t.b t.c x y) ∨ (e = t.b ∧ Pair t.a t.c x y) ∨
    (e = t.c ∧ Pair t.a t.b x y)

instance (t : Triple) (e x y : Edge) : Decidable (Affected t e x y) := by
  unfold Affected
  infer_instance

private def exchange (i j x : Edge) : Edge :=
  if x = i then j else if x = j then i else x

private theorem exchange_twice (i j x : Edge) : exchange i j (exchange i j x) = x := by
  by_cases a : x = i
  · simp [exchange, a]
  by_cases b : x = j
  · simp [exchange, b, show j ≠ i from b ▸ a]
  simp [exchange, a, b]

private theorem exchange_cross {e i j x : Edge} (hi : Cross e i) (hj : Cross e j)
    (hx : Cross e x) : Cross e (exchange i j x) := by
  unfold exchange
  split
  · exact hj
  split
  · exact hi
  exact hx

/-- Permutation of the crossing labels read along edge `e`. -/
def perm (t : Triple) (e x : Edge) : Edge :=
  if e = t.a then exchange t.b t.c x
  else if e = t.b then exchange t.a t.c x
  else if e = t.c then exchange t.a t.b x
  else x

theorem perm_perm (t : Triple) (e x : Edge) : perm t e (perm t e x) = x := by
  unfold perm
  split_ifs <;> first | exact exchange_twice .. | rfl

private theorem cross_rev {e f : Edge} (h : Cross e f) : Cross f e :=
  (theta2610SimpleGraph.mustCross_symm _ _).trans h

theorem perm_cross {t : Triple} (ht : t.Valid) {e x : Edge} (hx : Cross e x) :
    Cross e (perm t e x) := by
  obtain ⟨_, _, ab, ac, bc⟩ := ht
  unfold perm
  split
  · subst e
    exact exchange_cross ab ac hx
  split
  · subst e
    exact exchange_cross (cross_rev ab) bc hx
  split
  · subst e
    exact exchange_cross (cross_rev ac) (cross_rev bc) hx
  exact hx

def flip (P : Pattern) (t : Triple) (ht : t.Valid) : Pattern :=
  { P with
    crossOrder := fun e x y => P.crossOrder e (perm t e x) (perm t e y)
    crossOrder_irrefl := fun e x => P.crossOrder_irrefl e (perm t e x)
    crossOrder_asym := fun e _ _ hx hy =>
      P.crossOrder_asym e _ _ (perm_cross ht hx) (perm_cross ht hy)
    crossOrder_trans := fun e _ _ _ hx hy hz =>
      P.crossOrder_trans e _ _ _ (perm_cross ht hx) (perm_cross ht hy) (perm_cross ht hz)
    crossOrder_total := fun e x y hx hy ne =>
      P.crossOrder_total e _ _ (perm_cross ht hx) (perm_cross ht hy)
        (fun eq => ne ((perm_perm t e x).symm.trans
          ((congrArg (perm t e) eq).trans (perm_perm t e y)))) }

theorem flip_sgn (P : Pattern) (t : Triple) (ht : t.Valid) : (flip P t ht).sgn = P.sgn := rfl

theorem flip_rot (P : Pattern) (t : Triple) (ht : t.Valid) : (flip P t ht).rot = P.rot := rfl

theorem flip_rotInv (P : Pattern) (t : Triple) (ht : t.Valid) :
    (flip P t ht).rotInv = P.rotInv := rfl

theorem flip_flip (P : Pattern) (t : Triple) (ht : t.Valid) : flip (flip P t ht) t ht = P := by
  have ext (A B : Pattern) (hs : A.sgn = B.sgn) (ho : A.crossOrder = B.crossOrder)
      (hr : A.rot = B.rot) (hi : A.rotInv = B.rotInv) : A = B := by
    cases A
    cases B
    congr
  refine ext _ _ rfl ?_ rfl rfl
  funext e x y
  change P.crossOrder e (perm t e (perm t e x)) (perm t e (perm t e y)) = _
  exact congr (congrArg (P.crossOrder e) (perm_perm t e x)) (perm_perm t e y)

private theorem exchange_order {P : Pattern} {e i j x y : Edge}
    (adj : Adj P e i j) (ne : i ≠ j) (hi : Cross e i) (hj : Cross e j)
    (hx : Cross e x) (hy : Cross e y) :
    P.crossOrder e (exchange i j x) (exchange i j y) =
      if Pair i j x y then !(P.crossOrder e x y) else P.crossOrder e x y := by
  by_cases xi : x = i
  · subst x
    by_cases yi : y = i
    · subst y
      simp [Pair, exchange, ne]
      exact (P.crossOrder_irrefl e j).trans (P.crossOrder_irrefl e i).symm
    by_cases yj : y = j
    · subst y
      simpa [Pair, exchange, ne.symm] using P.crossOrder_swap e j i hj hi ne.symm
    simpa [Pair, exchange, ne, yi, yj] using (adj y hy yi yj).symm
  by_cases xj : x = j
  · subst x
    by_cases yi : y = i
    · subst y
      simpa [Pair, exchange, ne.symm] using P.crossOrder_swap e i j hi hj ne
    by_cases yj : y = j
    · subst y
      simp [Pair, exchange, ne.symm]
      exact (P.crossOrder_irrefl e i).trans (P.crossOrder_irrefl e j).symm
    simpa [Pair, exchange, ne.symm, yi, yj] using adj y hy yi yj
  have same : P.crossOrder e x i = P.crossOrder e x j :=
    (P.crossOrder_swap e x i hx hi xi).trans
      ((congrArg Bool.not (adj x hx xi xj)).trans (P.crossOrder_swap e x j hx hj xj).symm)
  by_cases yi : y = i
  · subst y
    simpa [Pair, exchange, xi, xj] using same.symm
  by_cases yj : y = j
  · subst y
    simpa [Pair, exchange, xi, xj, ne.symm] using same
  simp [Pair, exchange, xi, xj, yi, yj]

/-- For a free triple the transpositions alter only the three pairs of
crossings bounding the triangle, in either order of the arguments. -/
theorem flip_order (P : Pattern) (t : Triple) (ht : t.Valid) (hf : Free P t)
    (e x y : Edge) (hx : Cross e x) (hy : Cross e y) :
    (flip P t ht).crossOrder e x y =
      if Affected t e x y then !(P.crossOrder e x y) else P.crossOrder e x y := by
  obtain ⟨ab, bc, hab, hac, hbc⟩ := ht
  have ac := ab.trans bc
  change P.crossOrder e (perm t e x) (perm t e y) = _
  by_cases ha : e = t.a
  · subst e
    simpa [perm, Affected, ab.ne, ac.ne] using exchange_order hf.1 bc.ne hab hac hx hy
  by_cases hb : e = t.b
  · subst e
    simpa [perm, Affected, ab.ne', bc.ne] using
      exchange_order hf.2.1 ac.ne (cross_rev hab) hbc hx hy
  by_cases hc : e = t.c
  · subst e
    simpa [perm, Affected, ac.ne', bc.ne'] using
      exchange_order hf.2.2 ab.ne (cross_rev hac) (cross_rev hbc) hx hy
  simp [perm, Affected, ha, hb, hc]

theorem affected_main (t : Triple) (ht : t.Valid) (u : Triple) (hu : u.Valid) :
    Affected t u.a u.b u.c ↔ u = t := by
  obtain ⟨ab, bc, _⟩ := ht
  obtain ⟨xy, yz, _⟩ := hu
  constructor
  · rintro (⟨h, ⟨i, j⟩ | ⟨i, j⟩⟩ | ⟨h, ⟨i, j⟩ | ⟨i, j⟩⟩ | ⟨h, ⟨i, j⟩ | ⟨i, j⟩⟩)
    · cases t
      cases u
      congr
    all_goals
      rw [h, i] at xy
      rw [i, j] at yz
      first
      | exact (bc.asymm yz).elim
      | exact (ab.asymm xy).elim
      | exact ((ab.trans bc).asymm yz).elim
      | exact ((ab.trans bc).asymm xy).elim
      | exact (bc.asymm xy).elim
  · rintro rfl
    exact .inl ⟨rfl, .inl ⟨rfl, rfl⟩⟩

/-- Among the increasing triples used for normalization, exactly the
flipped triple changes its distinguished comparison. -/
theorem flip_main (P : Pattern) (t : Triple) (ht : t.Valid) (hf : Free P t)
    (u : Triple) (hu : u.Valid) :
    (flip P t ht).crossOrder u.a u.b u.c =
      if u = t then !(P.crossOrder u.a u.b u.c) else P.crossOrder u.a u.b u.c := by
  rw [flip_order P t ht hf _ _ _ hu.2.2.1 hu.2.2.2.1]
  simp only [affected_main t ht u hu]

theorem flip_free (P : Pattern) (t : Triple) (ht : t.Valid) (hf : Free P t) :
    Free (flip P t ht) t := by
  obtain ⟨ab, bc, _⟩ := ht
  have ac := ab.trans bc
  refine ⟨?_, ?_, ?_⟩
  · intro f h n m
    simpa [flip, perm, exchange, bc.ne', n, m] using (hf.1 f h n m).symm
  · intro f h n m
    simpa [flip, perm, exchange, ab.ne', ac.ne', n, m] using (hf.2.1 f h n m).symm
  · intro f h n m
    simpa [flip, perm, exchange, ac.ne', bc.ne', ab.ne', n, m] using (hf.2.2 f h n m).symm

end Db666.R3

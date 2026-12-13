import BReverse
import BPacking
import BForward

/-!
# Certifying the minimum size of a disjunction of cubes

For each pair of covered points provide a discarded leaf compatible with
all bits shared by the points. Any cube holding at both endpoints also
holds at every point obtained by choosing one endpoint at each bit.
This applies to all Boolean variables, even those absent from the tree.
-/

namespace Db666.ThetaT.LBatch.B

def point (x : Nat) : Assign := fun v => x.testBit v

def between (x y : Nat) (h : Clause) : Assign := fun v =>
  if point x v = point y v then point x v else h.contains (posLit v)

theorem convex {x y : Nat} {c : Clause} (h : Clause)
    (hx : cubeSat (point x) c = true) (hy : cubeSat (point y) c = true) :
    cubeSat (between x y h) c = true := by
  apply List.all_eq_true.mpr
  intro l hl
  have px : point x l.var = l.pol := beq_iff_eq.mp (List.all_eq_true.mp hx l hl)
  have py : point y l.var = l.pol := beq_iff_eq.mp (List.all_eq_true.mp hy l hl)
  simp only [Lit.eval, between, px, py, ite_true, beq_self_eq_true]

def edge (x y k : Nat) : Bool :=
  match holes[k]? with
  | some h => cubeSat (between x y h) h
  | none => false

def row (x : Nat) : List Nat → List Nat → Bool
  | [], [] => true
  | y :: ys, k :: ks => edge x y k && row x ys ks
  | _, _ => false

def triangle : List Nat → List (List Nat) → Bool
  | [], [] => true
  | x :: xs, r :: rs => row x xs r && triangle xs rs
  | _, _ => false

private theorem row_ok {x : Nat} {xs ks : List Nat} (ok : row x xs ks = true) :
    ∀ y ∈ xs, ∃ k, edge x y k = true := by
  induction xs generalizing ks with
  | nil => simp
  | cons y ys ih =>
    cases ks with
    | nil => contradiction
    | cons k ks =>
      rw [row, Bool.and_eq_true] at ok
      intro z hz
      rcases List.mem_cons.mp hz with rfl | hm
      · exact ⟨k,ok.1⟩
      · exact ih ok.2 z hm

private theorem triangle_ok {xs : List Nat} {rs : List (List Nat)}
    (ok : triangle xs rs = true) :
    xs.Pairwise (fun x y => ∃ k, edge x y k = true) := by
  induction xs generalizing rs with
  | nil => exact List.Pairwise.nil
  | cons x xs ih =>
    cases rs with
    | nil => contradiction
    | cons r rs =>
      rw [triangle, Bool.and_eq_true] at ok
      exact List.pairwise_cons.mpr ⟨row_ok ok.1,ih ok.2⟩

def Covers (cs : List Clause) (a : Assign) : Prop :=
  ∃ c ∈ cs, cubeSat a c = true

def Exact (cs : List Clause) : Prop :=
  ∀ a : Assign, Covers cs a ↔ ∃ p ∈ W.remaining, cubeSat a p.2 = true

theorem exact_cover : Exact blocks := fun _ => ⟨backward,forward⟩

theorem certificate_bound {xs : List Nat} {rs : List (List Nat)}
    (valid : triangle xs rs = true)
    (covered : (xs.all fun x => blocks.any (cubeSat (point x))) = true)
    {cs : List Clause} (eq : Exact cs) : xs.length ≤ cs.length := by
  apply packing_bound (val := point)
  · refine (triangle_ok valid).imp ?_
    intro x y h c hc hx hy
    obtain ⟨k, ok⟩ := h
    unfold edge at ok
    cases look : holes[k]? with
    | none => simp [look] at ok
    | some d =>
      rw [look] at ok
      exact avoids (List.mem_of_getElem? look) ok
        ((exact_cover _).mpr ((eq _).mp ⟨c,hc,convex d hx hy⟩))
  · intro x hx
    exact (eq _).mpr ((exact_cover _).mp (List.any_eq_true.mp (List.all_eq_true.mp covered x hx)))

end Db666.ThetaT.LBatch.B

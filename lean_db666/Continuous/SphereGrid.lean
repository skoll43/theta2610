import SphereCells

/-!
# Two enumerations of the same pairs of legs

Count once by original edges and once by exterior vertices. Each of the
two longer paths is closed by the leg of edge 1 at the common pole.
-/

namespace Db666.D2Geometry.PoleParity

open KCompare Theta2610Encoder KSignedSum

variable {α β : Type}

theorem parity_cons (a : α) (s : List α) (f : α → Bool) :
    parity (a :: s) f = (f a ^^ parity s f) := rfl

theorem parity_congr {s : List α} {f g : α → Bool} (h : ∀ a ∈ s, f a = g a) :
    parity s f = parity s g := by
  induction s with
  | nil => rfl
  | cons a s ih =>
    rw [parity_cons, parity_cons, h a (.head _), ih fun b hb => h b (.tail _ hb)]

theorem parity_zero (s : List α) (f : α → Bool) (h : ∀ a ∈ s, f a = false) :
    parity s f = false := by
  induction s with
  | nil => rfl
  | cons a s ih =>
    rw [parity_cons,h a (.head _),Bool.false_xor,ih fun b hb => h b (.tail _ hb)]

theorem parity_perm {s t : List α} (f : α → Bool) (h : s.Perm t) :
    parity s f = parity t f :=
  h.foldr_eq' (f := fun a b => f a ^^ b) (fun _ _ _ _ _ => Bool.xor_left_comm ..) false

theorem parity_add (s : List α) (f g : α → Bool) :
    parity s (fun x => f x ^^ g x) = (parity s f ^^ parity s g) := by
  induction s with
  | nil => rfl
  | cons a s ih =>
    rw [parity_cons,parity_cons,parity_cons,ih,Bool.xor_assoc,Bool.xor_assoc,
      Bool.xor_left_comm (g a)]

theorem parity_map (s : List α) (k : α → List β) (f : β → Bool) :
    parity (s.flatMap k) f = parity s (fun x => parity (k x) f) := by
  have append (u v : List β) : parity (u ++ v) f = (parity u f ^^ parity v f) := by
    induction u with
    | nil => exact (Bool.false_xor _).symm
    | cons a u ih =>
      rw [List.cons_append,parity_cons,parity_cons,ih,Bool.xor_assoc]
  induction s with
  | nil => rfl
  | cons a s ih => rw [List.flatMap_cons,append,ih,parity_cons]

theorem parity_swap (s : List α) (t : List β) (f : α → β → Bool) :
    parity s (fun x => parity t (f x)) = parity t (fun y => parity s (fun x => f x y)) := by
  induction s with
  | nil =>
    exact (parity_zero t _ fun _ _ => rfl).symm
  | cons a s ih =>
    simp only [parity_cons,ih]
    exact (parity_add t _ _).symm

def grid (p : Pattern) (s t : List Label) : Bool :=
  parity s fun x => parity t (cell p x)

theorem grid_perm (p : Pattern) {s t u v : List Label} (a : s.Perm u) (b : t.Perm v) :
    grid p s t = grid p u v := by
  unfold grid
  rw [parity_perm _ a]
  exact parity_congr fun _ _ => parity_perm _ b

theorem grid_map (p : Pattern) (s t : List α) (k : α → List Label) :
    grid p (s.flatMap k) (t.flatMap k) =
      parity s (fun i => parity t (fun j => grid p (k i) (k j))) := by
  rw [grid,parity_map]
  apply parity_congr
  intro i _
  simp only [parity_map]
  exact parity_swap (k i) t (fun x j => parity (k j) (cell p x))

abbrev Pair := Label × Label

def spread (a : Pair) := [a.1,a.2]

def longSix : List Edge := [1,2,3,4,5,6,7]
def longTen : List Edge := [1,8,9,10,11,12,13,14,15,16,17]
def atSix : List Pair := [((2,3),(3,3)),((3,4),(4,4)),((4,5),(5,5)),
  ((5,6),(6,6)),((6,7),(7,7))]
def atTen : List Pair := [((8,8),(9,8)),((9,9),(10,9)),((10,10),(11,10)),
  ((11,11),(12,11)),((12,12),(13,12)),((13,13),(14,13)),
  ((14,14),(15,14)),((15,15),(16,15)),((16,16),(17,16))]

def six : List Pair := (anchor,left) :: atSix
def ten : List Pair := (anchor,right) :: atTen

theorem group_six : (longSix.flatMap group).Perm (six.flatMap spread) := by
  have h : longSix.flatMap group = anchor :: (atSix.flatMap spread ++ [left]) := by decide
  rw [h]
  exact (List.perm_middle (l₁ := atSix.flatMap spread) (l₂ := []) (a := left)).cons anchor
    |>.trans (by simp [six,spread])

theorem group_ten : (longTen.flatMap group).Perm (ten.flatMap spread) := by
  have h : longTen.flatMap group = anchor :: (atTen.flatMap spread ++ [right]) := by decide
  rw [h]
  exact (List.perm_middle (l₁ := atTen.flatMap spread) (l₂ := []) (a := right)).cons anchor
    |>.trans (by simp [ten,spread])

private theorem valid_rows :
    (∀ i ∈ six, row i.1 i.2) ∧ (∀ j ∈ ten, row j.1 j.2) := by
  simp only [six,ten,atSix,atTen,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
  have eq (p : Label) : Valid 0 p ↔
      (p.2 = tail p.1 ∨ p.2 = head p.1) ∧ ¬ (p.2 = tail 0 ∨ p.2 = head 0) := Iff.rfl
  simp only [row,eq]
  repeat' first | apply And.intro | decide

private theorem distinct :
    (∀ i ∈ atSix, ∀ j ∈ ten, i.1.2 ≠ j.1.2) ∧ (∀ j ∈ atTen, anchor.2 ≠ j.1.2) := by
  simp only [ten,atSix,atTen,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
  repeat' first | apply And.intro | decide

theorem grid_vertices (p : Pattern)
    (law : ∀ {x z y w}, row x z → row y w → x.2 ≠ y.2 → rect p x z y w = false) :
    grid p (six.flatMap spread) (ten.flatMap spread) = rect p anchor left anchor right := by
  have eq (i j : Pair) : grid p (spread i) (spread j) = rect p i.1 i.2 j.1 j.2 := by
    simp [grid,spread,parity,rect]
  rw [grid_map]
  simp only [eq]
  rw [six,parity_cons]
  have skip (i : Pair) (hi : i ∈ atSix) :
      parity ten (fun j => rect p i.1 i.2 j.1 j.2) = false :=
    parity_zero _ _ fun j hj => law (valid_rows.1 i (.tail _ hi)) (valid_rows.2 j hj)
      (distinct.1 i hi j hj)
  rw [parity_zero _ _ skip, Bool.xor_false, ten, parity_cons]
  rw [parity_zero _ _ (fun j hj => law (valid_rows.1 _ (.head _))
      (valid_rows.2 j (.tail _ hj)) (distinct.2 j hj)), Bool.xor_false]

end Db666.D2Geometry.PoleParity

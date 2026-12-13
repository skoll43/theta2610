import Db666Verify.ThetaLpsParity

/-!
# ThetaFaceColorParity: Combinatorial Double-Counting & Telescoping Proof of `rot0` Impossibility from Face 2-Coloring

Closes **Piece B** of the combinatorial $S^2$ parity bridge in pure Lean 4 core
(`0 sorry`, `0` custom axioms, `0 native_decide`, `0` warnings, zero modifications to
`ContinuousTopologyBridge.lean`):

1. **`FaceColoring T z`**:
   A face 2-coloring `color : Fin (2 * T.numPlanarEdges) → Bool` of the planarization $G^\times$
   of any `T : TopologicalS2Thrackle S G` whose coboundary across edges equals `z : Fin G.numEdges → Bool`:
   - `face_const : ∀ d, color (T.sigmaInv (alphaFin d)) = color d`
   - `edge_jump : ∀ d, Bool.xor (color d) (color (alphaFin d)) = z (T.dartEdge d)`
2. **Vertex-Turn Identity (`FaceColoring.sigma_jump`)**:
   `Bool.xor (C.color d) (C.color (T.sigma d)) = z (T.dartEdge (T.sigma d))`.
3. **Double-Counting Edge-Jump Identity (`FaceColoring.edge_endpoint_xor`)**:
   By counting `⨁_{d : dartEdge d = e} C.color d` in two ways (paired by `alphaFin` sub-arcs
   vs. partitioned by `dartVert` into endpoints + degree-4 `crossDart`s), proves without any
   sub-arc ordering hypothesis:
   `Bool.xor (C.color (T.endpointDart e false)) (C.color (T.endpointDart e true))`
   `= Bool.xor (z e) (xorMustCross G e z)`.
4. **Telescoping Around $C_2 = A + C$ (`theta2610_faceColoring_forbids_rot0`,
   `theta288_faceColoring_forbids_rot0`)**:
   Combining `edge_endpoint_xor` along paths $A$ and $C$ with `extractTheta2610_matches_poleRotation` /
   `extractTheta288_matches_poleRotation` at poles `0` and `1` derives `theta2610RotOf T ≠ .rot0`
   and `theta288RotOf T ≠ .rot0` directly from `FaceColoring T z`.
-/

namespace Db666

/-! ## 1. Boolean XOR & Counting Helpers over Finite Ranges -/

/-- Fold XOR over `List α`. -/
def xorList {α : Type} (f : α → Bool) (l : List α) : Bool :=
  l.foldl (fun acc x => Bool.xor acc (f x)) false

theorem xor_assoc (a b c : Bool) : Bool.xor (Bool.xor a b) c = Bool.xor a (Bool.xor b c) := by
  cases a <;> cases b <;> cases c <;> rfl

theorem xor_comm (a b : Bool) : Bool.xor a b = Bool.xor b a := by
  cases a <;> cases b <;> rfl

theorem xor_self (a : Bool) : Bool.xor a a = false := by
  cases a <;> rfl

theorem xor_false_left (a : Bool) : Bool.xor false a = a := by
  cases a <;> rfl

theorem xor_false_right (a : Bool) : Bool.xor a false = a := by
  cases a <;> rfl

private theorem foldl_xor_init {α : Type} (f : α → Bool) (l : List α) (init : Bool) :
    l.foldl (fun acc x => Bool.xor acc (f x)) init =
      Bool.xor init (xorList f l) := by
  induction l generalizing init with
  | nil => simp [xorList]
  | cons a rest ih =>
    simp only [List.foldl_cons, xorList]
    rw [ih (Bool.xor init (f a)), ih (Bool.xor false (f a)), xor_false_left, xor_assoc]

theorem xorList_nil {α : Type} (f : α → Bool) : xorList f [] = false := rfl

theorem xorList_cons {α : Type} (f : α → Bool) (a : α) (l : List α) :
    xorList f (a :: l) = Bool.xor (f a) (xorList f l) := by
  unfold xorList
  simp only [List.foldl_cons, xor_false_left]
  exact foldl_xor_init f l (f a)

theorem xorList_append {α : Type} (f : α → Bool) (l₁ l₂ : List α) :
    xorList f (l₁ ++ l₂) = Bool.xor (xorList f l₁) (xorList f l₂) := by
  induction l₁ with
  | nil => simp [xorList_nil]
  | cons a rest ih =>
    rw [List.cons_append, xorList_cons, xorList_cons, ih, xor_assoc]

theorem xorList_xor {α : Type} (f g : α → Bool) (l : List α) :
    xorList (fun x => Bool.xor (f x) (g x)) l = Bool.xor (xorList f l) (xorList g l) := by
  induction l with
  | nil => rfl
  | cons a rest ih =>
    rw [xorList_cons, xorList_cons, xorList_cons, ih]
    cases f a <;> cases g a <;> cases xorList f rest <;> cases xorList g rest <;> rfl

theorem xorList_congr {α : Type} {f g : α → Bool} {l : List α}
    (h : ∀ x ∈ l, f x = g x) : xorList f l = xorList g l := by
  induction l with
  | nil => rfl
  | cons a rest ih =>
    rw [xorList_cons, xorList_cons, h a (List.mem_cons_self ..),
        ih (fun x hx => h x (List.mem_cons_of_mem _ hx))]

theorem xorList_map {α β : Type} (f : β → Bool) (g : α → β) (l : List α) :
    xorList f (l.map g) = xorList (fun x => f (g x)) l := by
  induction l with
  | nil => rfl
  | cons a rest ih =>
    rw [List.map_cons, xorList_cons, xorList_cons, ih]

theorem xorList_false_of_all {α : Type} (f : α → Bool) (l : List α)
    (h : ∀ x ∈ l, f x = false) : xorList f l = false := by
  induction l with
  | nil => rfl
  | cons a rest ih =>
    rw [xorList_cons, h a (List.mem_cons_self ..), xor_false_left,
        ih (fun x hx => h x (List.mem_cons_of_mem _ hx))]

theorem xorList_eq_single {α : Type} (f : α → Bool) (l : List α) (x0 : α)
    (hnd : l.Nodup) (hmem : x0 ∈ l) (hother : ∀ x ∈ l, x ≠ x0 → f x = false) :
    xorList f l = f x0 := by
  induction l with
  | nil => cases hmem
  | cons a rest ih =>
    rw [List.nodup_cons] at hnd
    rw [xorList_cons]
    by_cases ha : a = x0
    · subst ha
      have hrest : xorList f rest = false :=
        xorList_false_of_all f rest (fun x hx =>
          hother x (List.mem_cons_of_mem _ hx) (fun heq => hnd.1 (heq ▸ hx)))
      rw [hrest, xor_false_right]
    · have hxrest : x0 ∈ rest := (List.mem_cons.mp hmem).resolve_left (Ne.symm ha)
      rw [hother a (List.mem_cons_self ..) ha, xor_false_left]
      exact ih hnd.2 hxrest (fun x hx hne => hother x (List.mem_cons_of_mem _ hx) hne)

theorem xorList_swap {α β : Type} (l₁ : List α) (l₂ : List β) (F : α → β → Bool) :
    xorList (fun a => xorList (fun b => F a b) l₂) l₁ =
    xorList (fun b => xorList (fun a => F a b) l₁) l₂ := by
  induction l₁ with
  | nil =>
    rw [xorList_nil]
    exact (xorList_false_of_all _ l₂ (fun _ _ => rfl)).symm
  | cons a rest ih =>
    rw [xorList_cons, ih]
    have : xorList (fun b => xorList (fun a' => F a' b) (a :: rest)) l₂ =
           xorList (fun b => Bool.xor (F a b) (xorList (fun a' => F a' b) rest)) l₂ :=
      xorList_congr (fun b _ => xorList_cons (fun a' => F a' b) a rest)
    rw [this, xorList_xor]

/-- XOR over `Fin n`. -/
def xorFin {n : Nat} (f : Fin n → Bool) : Bool :=
  xorList f (List.finRange n)

theorem xorFin_xor {n : Nat} (f g : Fin n → Bool) :
    xorFin (fun x => Bool.xor (f x) (g x)) = Bool.xor (xorFin f) (xorFin g) :=
  xorList_xor f g (List.finRange n)

theorem xorFin_congr {n : Nat} {f g : Fin n → Bool} (h : ∀ x, f x = g x) :
    xorFin f = xorFin g :=
  xorList_congr (fun x _ => h x)

private theorem xorFin_eq_range (n : Nat) (g : Fin n → Bool) :
    xorFin g = xorList (fun j => if hj : j < n then g ⟨j, hj⟩ else false) (List.range n) := by
  unfold xorFin
  have hzip : List.finRange n = (List.range n).attach.map (fun ⟨j, hj⟩ => ⟨j, List.mem_range.mp hj⟩) := by
    apply List.ext_getElem <;> simp
  rw [hzip, xorList_map]
  have hattach : ∀ (l : List Nat) (hl : ∀ j ∈ l, j < n),
      xorList (fun x : { j // j ∈ l } => g ⟨x.1, hl x.1 x.2⟩) l.attach =
      xorList (fun j => if hj : j < n then g ⟨j, hj⟩ else false) l := by
    intro l
    induction l with
    | nil => intro _; rfl
    | cons a rest ih =>
      intro hl
      rw [List.attach_cons, xorList_cons, xorList_cons, xorList_map]
      have ha : a < n := hl a (List.mem_cons_self ..)
      simp only [ha, ↓reduceDIte]
      congr 1
      exact ih (fun j hj => hl j (List.mem_cons_of_mem _ hj))
  exact hattach (List.range n) (fun _ hj => List.mem_range.mp hj)

/-- Pairing `Fin (2 * m)` into `m` twin pairs `(2*i, 2*i+1)` preserves `xorFin`. -/
theorem xorFin_double {m : Nat} (f : Fin (2 * m) → Bool) :
    xorFin f = xorFin (fun i : Fin m =>
      Bool.xor (f ⟨2 * i.val, by omega⟩) (f ⟨2 * i.val + 1, by omega⟩)) := by
  rw [xorFin_eq_range (2 * m) f, xorFin_eq_range m _]
  suffices h : ∀ (k : Nat) (hk : k ≤ m),
      xorList (fun j => if hj : j < 2 * m then f ⟨j, hj⟩ else false) (List.range (2 * k)) =
      xorList (fun i => if hi : i < m then
        Bool.xor (f ⟨2 * i, by omega⟩) (f ⟨2 * i + 1, by omega⟩) else false) (List.range k) from
    h m (Nat.le_refl m)
  intro k
  induction k with
  | zero => intro _; rfl
  | succ k ih =>
    intro hk
    have h2 : 2 * (k + 1) = (2 * k + 1) + 1 := by omega
    rw [h2, List.range_succ, List.range_succ, List.range_succ]
    rw [xorList_append, xorList_append, xorList_append, ih (by omega)]
    simp only [xorList_cons, xorList_nil, xor_false_right]
    have hk_lt : k < m := by omega
    have h2k_lt : 2 * k < 2 * m := by omega
    have h2k1_lt : 2 * k + 1 < 2 * m := by omega
    simp only [hk_lt, h2k_lt, h2k1_lt, ↓reduceDIte, xor_assoc]

private theorem alphaFin_even {m k : Nat} (h0 : 2 * k < 2 * m) (h1 : 2 * k + 1 < 2 * m) :
    alphaFin (⟨2 * k, h0⟩ : Fin (2 * m)) = ⟨2 * k + 1, h1⟩ := by
  apply Fin.ext
  simp [alphaFin, dartTwin]

private theorem filter_finRange_eq_range (n : Nat) (P : Fin n → Bool) :
    ((List.finRange n).filter P).length =
    ((List.range n).filter (fun j => if hj : j < n then P ⟨j, hj⟩ else false)).length := by
  have hzip : List.finRange n = (List.range n).attach.map (fun ⟨j, hj⟩ => ⟨j, List.mem_range.mp hj⟩) := by
    apply List.ext_getElem <;> simp
  rw [hzip, List.filter_map, List.length_map]
  have hatt : ∀ (l : List Nat) (hl : ∀ j ∈ l, j < n),
      (l.attach.filter (fun x => P ⟨x.1, hl x.1 x.2⟩)).length =
      (l.filter (fun j => if hj : j < n then P ⟨j, hj⟩ else false)).length := by
    intro l
    induction l with
    | nil => intro _; rfl
    | cons a rest ih =>
      intro hl
      have ha : a < n := hl a (List.mem_cons_self ..)
      rw [List.attach_cons, List.filter_cons, List.filter_cons]
      simp only [ha, ↓reduceDIte]
      have hrest : ((rest.attach.map fun x => (⟨x.1, List.mem_cons_of_mem a x.2⟩ : { j // j ∈ a :: rest })).filter
          (fun x => P ⟨x.1, hl x.1 x.2⟩)).length =
          (rest.attach.filter (fun x => P ⟨x.1, hl x.1 (List.mem_cons_of_mem a x.2)⟩)).length := by
        rw [List.filter_map, List.length_map]
        rfl
      cases hPa : P ⟨a, ha⟩ <;> simp [hrest, ih (fun j hj => hl j (List.mem_cons_of_mem _ hj))]
  exact hatt (List.range n) (fun _ hj => List.mem_range.mp hj)

private theorem filter_eq_one_len {α : Type} [BEq α] [LawfulBEq α] (l : List α) (z : α)
    (hnd : l.Nodup) (hz : z ∈ l) : (l.filter (fun w => w == z)).length = 1 := by
  induction l with
  | nil => cases hz
  | cons a rest ih =>
    rw [List.nodup_cons] at hnd
    rw [List.filter_cons]
    by_cases haz : a = z
    · subst haz
      have hnil : rest.filter (fun w => w == a) = [] := by
        rw [List.filter_eq_nil_iff]
        intro w hw
        simp only [beq_iff_eq]
        exact fun h => hnd.1 (h ▸ hw)
      simp [hnil]
    · have hzr : z ∈ rest := (List.mem_cons.mp hz).resolve_left (Ne.symm haz)
      simp [beq_false_of_ne haz, ih hnd.2 hzr]

private theorem filter_eq_two_len {α : Type} [BEq α] [LawfulBEq α] (l : List α) (x y : α)
    (hnd : l.Nodup) (hx : x ∈ l) (hy : y ∈ l) (hne : x ≠ y) :
    (l.filter (fun w => w == x || w == y)).length = 2 := by
  induction l with
  | nil => cases hx
  | cons a rest ih =>
    rw [List.nodup_cons] at hnd
    rw [List.filter_cons]
    by_cases hax : a = x
    · subst hax
      have hyr : y ∈ rest := (List.mem_cons.mp hy).resolve_left (Ne.symm hne)
      have hsame : rest.filter (fun w => w == a || w == y) = rest.filter (fun w => w == y) := by
        apply List.filter_congr
        intro w hw
        have hwa : w ≠ a := fun h => hnd.1 (h ▸ hw)
        simp only [beq_false_of_ne hwa, Bool.false_or]
      simp only [beq_self_eq_true, Bool.true_or, ↓reduceIte, List.length_cons, hsame,
                 filter_eq_one_len rest y hnd.2 hyr]
    · by_cases hay : a = y
      · subst hay
        have hxr : x ∈ rest := (List.mem_cons.mp hx).resolve_left (Ne.symm hax)
        have hsame : rest.filter (fun w => w == x || w == a) = rest.filter (fun w => w == x) := by
          apply List.filter_congr
          intro w hw
          have hwa : w ≠ a := fun h => hnd.1 (h ▸ hw)
          simp only [beq_false_of_ne hwa, Bool.or_false]
        simp only [beq_self_eq_true, Bool.or_true, ↓reduceIte, List.length_cons, hsame,
                   filter_eq_one_len rest x hnd.2 hxr]
      · have hxr : x ∈ rest := (List.mem_cons.mp hx).resolve_left (Ne.symm hax)
        have hyr : y ∈ rest := (List.mem_cons.mp hy).resolve_left (Ne.symm hay)
        simp only [beq_false_of_ne hax, beq_false_of_ne hay, Bool.or_self, Bool.false_eq_true,
                   ↓reduceIte, ih hnd.2 hxr hyr]

private theorem sum_filter_swap {α β : Type} (l₁ : List α) (l₂ : List β) (R : α → β → Bool) :
    (l₁.map (fun a => (l₂.filter (fun b => R a b)).length)).sum =
    (l₂.map (fun b => (l₁.filter (fun a => R a b)).length)).sum := by
  induction l₁ with
  | nil =>
    simp only [List.map_nil, List.sum_nil]
    symm
    induction l₂ with
    | nil => rfl
    | cons b bs ih2 =>
      simp only [List.filter_nil, List.length_nil, List.map_cons, List.sum_cons, Nat.zero_add]
      exact ih2
  | cons a rest ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    clear ih
    induction l₂ with
    | nil => simp
    | cons b bs ih2 =>
      rw [List.filter_cons, List.map_cons, List.sum_cons, List.map_cons, List.sum_cons]
      rw [List.filter_cons]
      cases hR : R a b <;> simp only [Bool.false_eq_true, ↓reduceIte, List.length_cons] <;> omega

private theorem xorList_ite_true {α : Type} (l : List α) (P : α → Bool) :
    xorList (fun a => if P a then true else false) l = decide ((l.filter P).length % 2 = 1) := by
  induction l with
  | nil => rfl
  | cons a rest ih =>
    rw [xorList_cons, ih, List.filter_cons]
    cases hPa : P a
    · simp only [Bool.false_eq_true, ↓reduceIte, xor_false_left]
    · simp only [↓reduceIte, List.length_cons]
      generalize (rest.filter P).length = k
      have hk : k % 2 = 0 ∨ k % 2 = 1 := by omega
      rcases hk with h0 | h1
      · have h1' : (k + 1) % 2 = 1 := by omega
        simp [h0, h1']
      · have h0' : (k + 1) % 2 = 0 := by omega
        simp [h1, h0']

/-! ## 2. `FaceColoring T z` & Local Turn/Crossing Identities -/

/-- A face 2-coloring of the planarization $G^\times$ of `T` whose coboundary across
    each planarized edge equals `z (T.dartEdge d)`. -/
structure FaceColoring {S : S2JordanSchoenfliesModel} {G : SimpleGraphFin}
    (T : TopologicalS2Thrackle S G) (z : Fin G.numEdges → Bool) where
  color : Fin (2 * T.numPlanarEdges) → Bool
  face_const : ∀ d, color (T.sigmaInv (alphaFin d)) = color d
  edge_jump : ∀ d, Bool.xor (color d) (color (alphaFin d)) = z (T.dartEdge d)

namespace FaceColoring

variable {S : S2JordanSchoenfliesModel} {G : SimpleGraphFin}
variable {T : TopologicalS2Thrackle S G} {z : Fin G.numEdges → Bool}

/-- Stepping by `T.sigma` around a vertex flips `C.color` by `z (T.dartEdge (T.sigma d))`. -/
theorem sigma_jump (C : FaceColoring T z) (d : Fin (2 * T.numPlanarEdges)) :
    Bool.xor (C.color d) (C.color (T.sigma d)) = z (T.dartEdge (T.sigma d)) := by
  have h1 : C.color (alphaFin (T.sigma d)) = C.color d := by
    have hf := C.face_const (alphaFin (T.sigma d))
    rw [alphaFin_involutive, T.sigma_left_inv] at hf
    exact hf.symm
  have h2 := C.edge_jump (T.sigma d)
  rw [h1, xor_comm] at h2
  exact h2

private theorem crossDart_edge_0 (T : TopologicalS2Thrackle S G) (x : Fin T.numCrossVerts) :
    T.dartEdge (T.crossDart x ⟨0, by decide⟩) = (T.crossingPair x).1 := by
  have h := T.crossDart_edge x ⟨0, by decide⟩
  simpa using h

private theorem crossDart_edge_1 (T : TopologicalS2Thrackle S G) (x : Fin T.numCrossVerts) :
    T.dartEdge (T.crossDart x ⟨1, by decide⟩) = (T.crossingPair x).2 := by
  have h := T.crossDart_edge x ⟨1, by decide⟩
  simpa using h

private theorem crossDart_edge_2 (T : TopologicalS2Thrackle S G) (x : Fin T.numCrossVerts) :
    T.dartEdge (T.crossDart x ⟨2, by decide⟩) = (T.crossingPair x).1 := by
  have h := T.crossDart_edge x ⟨2, by decide⟩
  simpa using h

private theorem crossDart_edge_3 (T : TopologicalS2Thrackle S G) (x : Fin T.numCrossVerts) :
    T.dartEdge (T.crossDart x ⟨3, by decide⟩) = (T.crossingPair x).2 := by
  have h := T.crossDart_edge x ⟨3, by decide⟩
  simpa using h

/-- Opposite darts of the first crossing edge at crossing `x` differ in `C.color` by
    `z e₂ ⊕ z e₁`. -/
theorem crossDart_jump_02 (C : FaceColoring T z) (x : Fin T.numCrossVerts) :
    Bool.xor (C.color (T.crossDart x ⟨0, by decide⟩))
             (C.color (T.crossDart x ⟨2, by decide⟩)) =
      Bool.xor (z (T.crossingPair x).2) (z (T.crossingPair x).1) := by
  have hs0 : T.sigma (T.crossDart x ⟨0, by decide⟩) = T.crossDart x ⟨1, by decide⟩ :=
    T.crossDart_sigma x ⟨0, by decide⟩
  have hs1 : T.sigma (T.crossDart x ⟨1, by decide⟩) = T.crossDart x ⟨2, by decide⟩ :=
    T.crossDart_sigma x ⟨1, by decide⟩
  have h01 := C.sigma_jump (T.crossDart x ⟨0, by decide⟩)
  have h12 := C.sigma_jump (T.crossDart x ⟨1, by decide⟩)
  rw [hs0, crossDart_edge_1] at h01
  rw [hs1, crossDart_edge_2] at h12
  have hcomb : Bool.xor (Bool.xor (C.color (T.crossDart x ⟨0, by decide⟩))
                                  (C.color (T.crossDart x ⟨1, by decide⟩)))
                        (Bool.xor (C.color (T.crossDart x ⟨1, by decide⟩))
                                  (C.color (T.crossDart x ⟨2, by decide⟩))) =
               Bool.xor (z (T.crossingPair x).2) (z (T.crossingPair x).1) := by
    rw [h01, h12]
  have hcancel : ∀ a b c : Bool, Bool.xor (Bool.xor a b) (Bool.xor b c) = Bool.xor a c := by
    intro a b c; cases a <;> cases b <;> cases c <;> rfl
  rw [hcancel] at hcomb
  exact hcomb

/-- Opposite darts of the second crossing edge at crossing `x` differ in `C.color` by
    `z e₁ ⊕ z e₂`. -/
theorem crossDart_jump_13 (C : FaceColoring T z) (x : Fin T.numCrossVerts) :
    Bool.xor (C.color (T.crossDart x ⟨1, by decide⟩))
             (C.color (T.crossDart x ⟨3, by decide⟩)) =
      Bool.xor (z (T.crossingPair x).1) (z (T.crossingPair x).2) := by
  have hs1 : T.sigma (T.crossDart x ⟨1, by decide⟩) = T.crossDart x ⟨2, by decide⟩ :=
    T.crossDart_sigma x ⟨1, by decide⟩
  have hs2 : T.sigma (T.crossDart x ⟨2, by decide⟩) = T.crossDart x ⟨3, by decide⟩ :=
    T.crossDart_sigma x ⟨2, by decide⟩
  have h12 := C.sigma_jump (T.crossDart x ⟨1, by decide⟩)
  have h23 := C.sigma_jump (T.crossDart x ⟨2, by decide⟩)
  rw [hs1, crossDart_edge_2] at h12
  rw [hs2, crossDart_edge_3] at h23
  have hcomb : Bool.xor (Bool.xor (C.color (T.crossDart x ⟨1, by decide⟩))
                                  (C.color (T.crossDart x ⟨2, by decide⟩)))
                        (Bool.xor (C.color (T.crossDart x ⟨2, by decide⟩))
                                  (C.color (T.crossDart x ⟨3, by decide⟩))) =
               Bool.xor (z (T.crossingPair x).1) (z (T.crossingPair x).2) := by
    rw [h12, h23]
  have hcancel : ∀ a b c : Bool, Bool.xor (Bool.xor a b) (Bool.xor b c) = Bool.xor a c := by
    intro a b c; cases a <;> cases b <;> cases c <;> rfl
  rw [hcancel] at hcomb
  exact hcomb

/-! ## 3. Double-Counting Edge-Endpoint XOR Identity -/

/-- XOR of `z e'` over all edges `e'` that must cross `e` in `G`. -/
def xorMustCross (G : SimpleGraphFin) (e : Fin G.numEdges) (z : Fin G.numEdges → Bool) : Bool :=
  xorFin (fun e' : Fin G.numEdges => if G.mustCross e e' then z e' else false)

private def xorOverCrossingsOfEdge (T : TopologicalS2Thrackle S G) (e : Fin G.numEdges)
    (f : Fin G.numEdges → Bool) : Bool :=
  xorFin (fun x : Fin T.numCrossVerts =>
    if (T.crossingPair x).1 == e then f (T.crossingPair x).2
    else if (T.crossingPair x).2 == e then f (T.crossingPair x).1
    else false)

private theorem crossingPair_mustCross (T : TopologicalS2Thrackle S G) (x : Fin T.numCrossVerts) :
    G.mustCross (T.crossingPair x).1 (T.crossingPair x).2 = true := by
  obtain ⟨hlt, htr⟩ := T.crossingPair_geom x
  have hne : (T.crossingPair x).1 ≠ (T.crossingPair x).2 :=
    fun h => Nat.ne_of_lt hlt (congrArg Fin.val h)
  cases hmc : G.mustCross (T.crossingPair x).1 (T.crossingPair x).2 with
  | true => rfl
  | false =>
    exfalso
    exact T.adj_no_interior_intersection _ _ _ hne hmc (S.transverse_in_interior _ _ _ htr)

private theorem mustCross_iff_exists_crossingPair (T : TopologicalS2Thrackle S G)
    (e e' : Fin G.numEdges) :
    G.mustCross e e' = true ↔
      ∃ x : Fin T.numCrossVerts,
        ((T.crossingPair x).1 = e ∧ (T.crossingPair x).2 = e') ∨
        ((T.crossingPair x).1 = e' ∧ (T.crossingPair x).2 = e) := by
  constructor
  · intro hmc
    obtain ⟨p, htr⟩ := T.disjoint_exists_transverse e e' hmc
    obtain ⟨x, hx⟩ := T.crossPos_surj e e' p htr
    refine ⟨x, ?_⟩
    obtain ⟨hlt, htr_x⟩ := T.crossingPair_geom x
    rw [← hx] at htr
    have h1 := S.transverse_in_interior _ _ _ htr
    have h2 := S.transverse_in_interior _ _ _ htr_x
    have hene : e ≠ e' := by
      intro heq; subst heq; exact S.transverse_irrefl _ _ htr
    have hxne : (T.crossingPair x).1 ≠ (T.crossingPair x).2 :=
      fun h => Nat.ne_of_lt hlt (congrArg Fin.val h)
    by_cases h1e : (T.crossingPair x).1 = e
    · by_cases h2e' : (T.crossingPair x).2 = e'
      · exact Or.inl ⟨h1e, h2e'⟩
      · exfalso
        have h2e : (T.crossingPair x).2 ≠ e := fun h => hxne (h1e.trans h.symm)
        exact T.no_triple_crossing e e' (T.crossingPair x).2 (T.crossPos x) hene
          (Ne.symm h2e) (Ne.symm h2e') h1.1 h1.2 h2.2
    · by_cases h1e' : (T.crossingPair x).1 = e'
      · by_cases h2e : (T.crossingPair x).2 = e
        · exact Or.inr ⟨h1e', h2e⟩
        · exfalso
          have h2e' : (T.crossingPair x).2 ≠ e' := fun h => hxne (h1e'.trans h.symm)
          exact T.no_triple_crossing e e' (T.crossingPair x).2 (T.crossPos x) hene
            (Ne.symm h2e) (Ne.symm h2e') h1.1 h1.2 h2.2
      · exfalso
        exact T.no_triple_crossing e e' (T.crossingPair x).1 (T.crossPos x) hene
          (Ne.symm h1e) (Ne.symm h1e') h1.1 h1.2 h2.1
  · rintro ⟨x, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
    · have hmc := crossingPair_mustCross T x
      rw [h1, h2] at hmc
      exact hmc
    · obtain ⟨_, htr⟩ := T.crossingPair_geom x
      rw [h1, h2] at htr
      have htr' := (S.transverse_symm _ _ _).mp htr
      have hne : e ≠ e' := fun h => by subst h; exact S.transverse_irrefl _ _ htr'
      cases hm : G.mustCross e e' with
      | true => rfl
      | false =>
        exfalso
        exact T.adj_no_interior_intersection e e' (T.crossPos x) hne hm
          (S.transverse_in_interior _ _ _ htr')

private theorem crossingPair_unique (T : TopologicalS2Thrackle S G)
    (e e' : Fin G.numEdges) (x y : Fin T.numCrossVerts)
    (hx : ((T.crossingPair x).1 = e ∧ (T.crossingPair x).2 = e') ∨
          ((T.crossingPair x).1 = e' ∧ (T.crossingPair x).2 = e))
    (hy : ((T.crossingPair y).1 = e ∧ (T.crossingPair y).2 = e') ∨
          ((T.crossingPair y).1 = e' ∧ (T.crossingPair y).2 = e)) :
    x = y := by
  have hmc : G.mustCross e e' = true :=
    (mustCross_iff_exists_crossingPair T e e').mpr ⟨x, hx⟩
  have hix : S.arcInterior (T.edgeArc e) (T.crossPos x) ∧
             S.arcInterior (T.edgeArc e') (T.crossPos x) := by
    obtain ⟨_, htr⟩ := T.crossingPair_geom x
    have hi := S.transverse_in_interior _ _ _ htr
    rcases hx with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1, h2] at hi; exact hi
    · rw [h1, h2] at hi; exact ⟨hi.2, hi.1⟩
  have hiy : S.arcInterior (T.edgeArc e) (T.crossPos y) ∧
             S.arcInterior (T.edgeArc e') (T.crossPos y) := by
    obtain ⟨_, htr⟩ := T.crossingPair_geom y
    have hi := S.transverse_in_interior _ _ _ htr
    rcases hy with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1, h2] at hi; exact hi
    · rw [h1, h2] at hi; exact ⟨hi.2, hi.1⟩
  exact T.crossPos_inj x y
    (T.disjoint_unique_intersection e e' (T.crossPos x) (T.crossPos y) hmc hix.1 hix.2 hiy.1 hiy.2)

private theorem xorOverCrossingsOfEdge_eq_xorMustCross (T : TopologicalS2Thrackle S G)
    (e : Fin G.numEdges) (f : Fin G.numEdges → Bool) :
    xorOverCrossingsOfEdge T e f =
      xorFin (fun e' : Fin G.numEdges => if G.mustCross e e' then f e' else false) := by
  let M : Fin T.numCrossVerts → Fin G.numEdges → Bool := fun x e' =>
    if ((T.crossingPair x).1 == e && (T.crossingPair x).2 == e') ||
       ((T.crossingPair x).2 == e && (T.crossingPair x).1 == e')
    then f e' else false
  have hL : ∀ x : Fin T.numCrossVerts,
      (if (T.crossingPair x).1 == e then f (T.crossingPair x).2
       else if (T.crossingPair x).2 == e then f (T.crossingPair x).1
       else false) = xorFin (fun e' => M x e') := by
    intro x
    obtain ⟨hlt, _⟩ := T.crossingPair_geom x
    have hne : (T.crossingPair x).1 ≠ (T.crossingPair x).2 :=
      fun h => Nat.ne_of_lt hlt (congrArg Fin.val h)
    by_cases h1 : (T.crossingPair x).1 = e
    · have h2 : (T.crossingPair x).2 ≠ e := fun h => hne (h1.trans h.symm)
      simp only [h1, beq_self_eq_true, ↓reduceIte]
      unfold xorFin
      rw [xorList_eq_single _ _ (T.crossingPair x).2 (List.nodup_finRange _) (List.mem_finRange _)]
      · simp only [M, h1, beq_self_eq_true, Bool.true_and, Bool.true_or, ↓reduceIte]
      · intro e' _ hne'
        simp only [M, beq_false_of_ne (Ne.symm hne'), beq_false_of_ne h2,
                   Bool.and_false, Bool.false_and, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
    · by_cases h2 : (T.crossingPair x).2 = e
      · have hbf1 : ((T.crossingPair x).1 == e) = false := beq_false_of_ne h1
        simp only [hbf1, Bool.false_eq_true, ↓reduceIte, h2, beq_self_eq_true]
        unfold xorFin
        rw [xorList_eq_single _ _ (T.crossingPair x).1 (List.nodup_finRange _) (List.mem_finRange _)]
        · simp only [M, h2, beq_self_eq_true, Bool.true_and, Bool.or_true, ↓reduceIte]
        · intro e' _ hne'
          simp only [M, hbf1, beq_false_of_ne (Ne.symm hne'),
                     Bool.false_and, Bool.and_false, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
      · have hbf1 : ((T.crossingPair x).1 == e) = false := beq_false_of_ne h1
        have hbf2 : ((T.crossingPair x).2 == e) = false := beq_false_of_ne h2
        simp only [hbf1, hbf2, Bool.false_eq_true, ↓reduceIte]
        refine (xorList_false_of_all _ _ (fun e' _ => ?_)).symm
        simp only [M, hbf1, hbf2, Bool.false_and, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
  have hR : ∀ e' : Fin G.numEdges,
      (if G.mustCross e e' then f e' else false) = xorFin (fun x => M x e') := by
    intro e'
    by_cases hmc : G.mustCross e e' = true
    · simp only [hmc, ↓reduceIte]
      obtain ⟨x0, hx0⟩ := (mustCross_iff_exists_crossingPair T e e').mp hmc
      unfold xorFin
      rw [xorList_eq_single _ _ x0 (List.nodup_finRange _) (List.mem_finRange _)]
      · rcases hx0 with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · simp only [M, h1, h2, beq_self_eq_true, Bool.and_self, Bool.true_or, ↓reduceIte]
        · simp only [M, h1, h2, beq_self_eq_true, Bool.and_self, Bool.or_true, ↓reduceIte]
      · intro x _ hne
        have hnot : ¬(((T.crossingPair x).1 = e ∧ (T.crossingPair x).2 = e') ∨
                      ((T.crossingPair x).1 = e' ∧ (T.crossingPair x).2 = e)) := fun hx =>
          hne (crossingPair_unique T e e' x x0 hx hx0)
        have hcond : (((T.crossingPair x).1 == e && (T.crossingPair x).2 == e') ||
                      ((T.crossingPair x).2 == e && (T.crossingPair x).1 == e')) = false := by
          cases hc : (((T.crossingPair x).1 == e && (T.crossingPair x).2 == e') ||
                      ((T.crossingPair x).2 == e && (T.crossingPair x).1 == e')) with
          | false => rfl
          | true =>
            exfalso; apply hnot
            simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hc
            rcases hc with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · exact Or.inl ⟨h1, h2⟩
            · exact Or.inr ⟨h2, h1⟩
        simp only [M, hcond, Bool.false_eq_true, ↓reduceIte]
    · have hbf : G.mustCross e e' = false := Bool.eq_false_iff.mpr hmc
      simp only [hbf, Bool.false_eq_true, ↓reduceIte]
      refine (xorList_false_of_all _ _ (fun x _ => ?_)).symm
      have hcond : (((T.crossingPair x).1 == e && (T.crossingPair x).2 == e') ||
                    ((T.crossingPair x).2 == e && (T.crossingPair x).1 == e')) = false := by
        cases hc : (((T.crossingPair x).1 == e && (T.crossingPair x).2 == e') ||
                    ((T.crossingPair x).2 == e && (T.crossingPair x).1 == e')) with
        | false => rfl
        | true =>
          exfalso; apply hmc
          simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hc
          apply (mustCross_iff_exists_crossingPair T e e').mpr
          rcases hc with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact ⟨x, Or.inl ⟨h1, h2⟩⟩
          · exact ⟨x, Or.inr ⟨h2, h1⟩⟩
      simp only [M, hcond, Bool.false_eq_true, ↓reduceIte]
  unfold xorOverCrossingsOfEdge
  calc
    xorFin (fun x => if (T.crossingPair x).1 == e then f (T.crossingPair x).2
                     else if (T.crossingPair x).2 == e then f (T.crossingPair x).1
                     else false)
        = xorFin (fun x => xorFin (fun e' => M x e')) := xorFin_congr hL
    _   = xorFin (fun e' => xorFin (fun x => M x e')) := xorList_swap _ _ M
    _   = xorFin (fun e' => if G.mustCross e e' then f e' else false) :=
          xorFin_congr (fun e' => (hR e').symm)

/-- **Double-Counting Edge-Endpoint XOR Identity**:
    For ANY `T : TopologicalS2Thrackle S G`, ANY `C : FaceColoring T z`, and ANY original edge `e`:
    `C.color (T.endpointDart e false) ⊕ C.color (T.endpointDart e true) = z e ⊕ xorMustCross G e z`. -/
theorem edge_endpoint_xor (C : FaceColoring T z) (e : Fin G.numEdges) :
    Bool.xor (C.color (T.endpointDart e false)) (C.color (T.endpointDart e true)) =
      Bool.xor (z e) (xorMustCross G e z) := by
  let F : Fin (2 * T.numPlanarEdges) → Bool :=
    fun d => if T.dartEdge d == e then C.color d else false
  -- Way 1: pair darts by alphaFin (sub-arcs of e)
  have hWay1 : xorFin F =
      xorFin (fun i : Fin T.numPlanarEdges =>
        if T.dartEdge ⟨2 * i.val, by omega⟩ == e then z e else false) := by
    rw [xorFin_double F]
    apply xorFin_congr
    intro i
    have ha := alphaFin_even (m := T.numPlanarEdges) (k := i.val) (by omega) (by omega)
    have ht : T.dartEdge ⟨2 * i.val + 1, by omega⟩ = T.dartEdge ⟨2 * i.val, by omega⟩ := by
      rw [← ha, T.dartEdge_twin]
    by_cases he : T.dartEdge ⟨2 * i.val, by omega⟩ = e
    · simp only [F, ht, he, beq_self_eq_true, ↓reduceIte]
      have hj := C.edge_jump ⟨2 * i.val, by omega⟩
      rw [ha, he] at hj
      exact hj
    · simp only [F, ht, beq_false_of_ne he, Bool.false_eq_true, ↓reduceIte, xor_self]
  -- Partition any g over Fin (2 * numPlanarEdges) into endpointDarts + crossDarts
  have hPart : ∀ (g : Fin (2 * T.numPlanarEdges) → Bool),
      xorFin g =
        Bool.xor
          (xorFin (fun d0 : Fin (2 * G.numEdges) =>
            g (T.endpointDart (unpackOrigDart d0).1 (unpackOrigDart d0).2)))
          (xorFin (fun x : Fin T.numCrossVerts =>
            Bool.xor
              (Bool.xor (g (T.crossDart x ⟨0, by decide⟩)) (g (T.crossDart x ⟨2, by decide⟩)))
              (Bool.xor (g (T.crossDart x ⟨1, by decide⟩)) (g (T.crossDart x ⟨3, by decide⟩))))) := by
    intro g
    let gOrig : Fin (2 * T.numPlanarEdges) → Bool := fun d =>
      match T.dartVert d with | Sum.inl _ => g d | Sum.inr _ => false
    let gCross : Fin (2 * T.numPlanarEdges) → Bool := fun d =>
      match T.dartVert d with | Sum.inl _ => false | Sum.inr _ => g d
    have hsplit : xorFin g = Bool.xor (xorFin gOrig) (xorFin gCross) := by
      rw [← xorFin_xor]
      apply xorFin_congr
      intro d
      cases hv : T.dartVert d <;> simp [gOrig, gCross, hv]
    rw [hsplit]
    congr 1
    · let M : Fin (2 * T.numPlanarEdges) → Fin (2 * G.numEdges) → Bool := fun d d0 =>
        if d == T.endpointDart (unpackOrigDart d0).1 (unpackOrigDart d0).2 then g d else false
      have h1 : ∀ d, gOrig d = xorFin (fun d0 => M d d0) := by
        intro d
        cases hv : T.dartVert d with
        | inr x =>
          simp only [gOrig, hv]
          refine (xorList_false_of_all _ _ (fun d0 _ => ?_)).symm
          have hne : d ≠ T.endpointDart (unpackOrigDart d0).1 (unpackOrigDart d0).2 := by
            intro heq; rw [heq, T.endpointDart_vert] at hv; cases hv
          simp only [M, beq_false_of_ne hne, Bool.false_eq_true, ↓reduceIte]
        | inl v =>
          simp only [gOrig, hv]
          let d0 := packOrigDart (T.endpointDartInv d ⟨v, hv⟩)
          unfold xorFin
          rw [xorList_eq_single _ _ d0 (List.nodup_finRange _) (List.mem_finRange _)]
          · have hr : T.endpointDart (unpackOrigDart d0).1 (unpackOrigDart d0).2 = d := by
              simp only [d0, unpack_packOrigDart]
              exact T.endpointDart_right_inv d ⟨v, hv⟩
            simp only [M, hr, beq_self_eq_true, ↓reduceIte]
          · intro d0' _ hne
            have hne' : d ≠ T.endpointDart (unpackOrigDart d0').1 (unpackOrigDart d0').2 := by
              intro heq
              apply hne
              have hr : T.endpointDart (unpackOrigDart d0).1 (unpackOrigDart d0).2 = d := by
                simp only [d0, unpack_packOrigDart]; exact T.endpointDart_right_inv d ⟨v, hv⟩
              exact T.endpointDart_pack_inj (heq.symm.trans hr.symm)
            simp only [M, beq_false_of_ne hne', Bool.false_eq_true, ↓reduceIte]
      have h2 : ∀ d0, g (T.endpointDart (unpackOrigDart d0).1 (unpackOrigDart d0).2) =
                      xorFin (fun d => M d d0) := by
        intro d0
        let target := T.endpointDart (unpackOrigDart d0).1 (unpackOrigDart d0).2
        unfold xorFin
        rw [xorList_eq_single _ _ target (List.nodup_finRange _) (List.mem_finRange _)]
        · simp only [M, target, beq_self_eq_true, ↓reduceIte]
        · intro d _ hne
          dsimp only [target] at hne
          simp only [M, beq_false_of_ne hne, Bool.false_eq_true, ↓reduceIte]
      calc
        xorFin gOrig = xorFin (fun d => xorFin (fun d0 => M d d0)) := xorFin_congr h1
        _ = xorFin (fun d0 => xorFin (fun d => M d d0)) := xorList_swap _ _ M
        _ = xorFin (fun d0 => g (T.endpointDart (unpackOrigDart d0).1 (unpackOrigDart d0).2)) :=
            xorFin_congr (fun d0 => (h2 d0).symm)
    · let M : Fin (2 * T.numPlanarEdges) → Fin T.numCrossVerts → Bool := fun d x =>
        if T.dartVert d == Sum.inr x then g d else false
      have h1 : ∀ d, gCross d = xorFin (fun x => M d x) := by
        intro d
        cases hv : T.dartVert d with
        | inl v =>
          simp only [gCross, hv]
          refine (xorList_false_of_all _ _ (fun x _ => ?_)).symm
          have hne : (Sum.inl v : Fin G.numVerts ⊕ Fin T.numCrossVerts) ≠ Sum.inr x := by intro h; cases h
          simp only [M, hv, beq_false_of_ne hne, Bool.false_eq_true, ↓reduceIte]
        | inr x0 =>
          simp only [gCross, hv]
          unfold xorFin
          rw [xorList_eq_single _ _ x0 (List.nodup_finRange _) (List.mem_finRange _)]
          · simp only [M, hv, beq_self_eq_true, ↓reduceIte]
          · intro x _ hne
            have hne' : (Sum.inr x0 : Fin G.numVerts ⊕ Fin T.numCrossVerts) ≠ Sum.inr x :=
              fun h => hne (Sum.inr.inj h).symm
            simp only [M, hv, beq_false_of_ne hne', Bool.false_eq_true, ↓reduceIte]
      have h2 : ∀ x,
          Bool.xor
            (Bool.xor (g (T.crossDart x ⟨0, by decide⟩)) (g (T.crossDart x ⟨2, by decide⟩)))
            (Bool.xor (g (T.crossDart x ⟨1, by decide⟩)) (g (T.crossDart x ⟨3, by decide⟩))) =
          xorFin (fun d => M d x) := by
        intro x
        let c0 := T.crossDart x ⟨0, by decide⟩
        let c1 := T.crossDart x ⟨1, by decide⟩
        let c2 := T.crossDart x ⟨2, by decide⟩
        let c3 := T.crossDart x ⟨3, by decide⟩
        have h01 : c0 ≠ c1 := fun h => by have := T.crossDart_inj x _ _ h; cases this
        have h02 : c0 ≠ c2 := fun h => by have := T.crossDart_inj x _ _ h; cases this
        have h03 : c0 ≠ c3 := fun h => by have := T.crossDart_inj x _ _ h; cases this
        have h12 : c1 ≠ c2 := fun h => by have := T.crossDart_inj x _ _ h; cases this
        have h13 : c1 ≠ c3 := fun h => by have := T.crossDart_inj x _ _ h; cases this
        have h23 : c2 ≠ c3 := fun h => by have := T.crossDart_inj x _ _ h; cases this
        let f0 : Fin (2 * T.numPlanarEdges) → Bool := fun d => if d == c0 then g d else false
        let f1 : Fin (2 * T.numPlanarEdges) → Bool := fun d => if d == c1 then g d else false
        let f2 : Fin (2 * T.numPlanarEdges) → Bool := fun d => if d == c2 then g d else false
        let f3 : Fin (2 * T.numPlanarEdges) → Bool := fun d => if d == c3 then g d else false
        have hsum : ∀ d, M d x = Bool.xor (Bool.xor (f0 d) (f2 d)) (Bool.xor (f1 d) (f3 d)) := by
          intro d
          by_cases hv : T.dartVert d = Sum.inr x
          · obtain ⟨k, hk⟩ := T.crossDart_surj x d hv
            have hk_cases : k = ⟨0, by decide⟩ ∨ k = ⟨1, by decide⟩ ∨ k = ⟨2, by decide⟩ ∨ k = ⟨3, by decide⟩ := by
              rcases k with ⟨kv, hkv⟩
              match kv with
              | 0 => exact Or.inl rfl | 1 => exact Or.inr (Or.inl rfl)
              | 2 => exact Or.inr (Or.inr (Or.inl rfl)) | 3 => exact Or.inr (Or.inr (Or.inr rfl))
              | _ + 4 => omega
            rcases hk_cases with rfl | rfl | rfl | rfl <;> subst hk
            · simp only [M, hv, beq_self_eq_true, ↓reduceIte, f0, f1, f2, f3, c0, c1, c2, c3,
                         beq_false_of_ne h01, beq_false_of_ne h02, beq_false_of_ne h03,
                         Bool.false_eq_true, xor_false_right, xor_self]
            · simp only [M, hv, beq_self_eq_true, ↓reduceIte, f0, f1, f2, f3, c0, c1, c2, c3,
                         beq_false_of_ne h01.symm, beq_false_of_ne h12, beq_false_of_ne h13,
                         Bool.false_eq_true, xor_false_left, xor_false_right, xor_self]
            · simp only [M, hv, beq_self_eq_true, ↓reduceIte, f0, f1, f2, f3, c0, c1, c2, c3,
                         beq_false_of_ne h02.symm, beq_false_of_ne h12.symm, beq_false_of_ne h23,
                         Bool.false_eq_true, xor_false_left, xor_false_right, xor_self]
            · simp only [M, hv, beq_self_eq_true, ↓reduceIte, f0, f1, f2, f3, c0, c1, c2, c3,
                         beq_false_of_ne h03.symm, beq_false_of_ne h13.symm, beq_false_of_ne h23.symm,
                         Bool.false_eq_true, xor_false_left, xor_self]
          · have hneq : ∀ k : Fin 4, d ≠ T.crossDart x k := fun k heq => hv (heq ▸ T.crossDart_vert x k)
            simp only [M, beq_false_of_ne hv, f0, f1, f2, f3, c0, c1, c2, c3,
                       beq_false_of_ne (hneq ⟨0, by decide⟩), beq_false_of_ne (hneq ⟨1, by decide⟩),
                       beq_false_of_ne (hneq ⟨2, by decide⟩), beq_false_of_ne (hneq ⟨3, by decide⟩),
                       Bool.false_eq_true, ↓reduceIte, xor_self]
        have hM : xorFin (fun d => M d x) =
            Bool.xor (Bool.xor (xorFin f0) (xorFin f2)) (Bool.xor (xorFin f1) (xorFin f3)) := by
          rw [xorFin_congr hsum, xorFin_xor, xorFin_xor, xorFin_xor]
        have hf0 : xorFin f0 = g c0 := by
          unfold xorFin; rw [xorList_eq_single _ _ c0 (List.nodup_finRange _) (List.mem_finRange _)]
          · simp only [f0, beq_self_eq_true, ↓reduceIte]
          · intro d _ hne; simp only [f0, beq_false_of_ne hne, Bool.false_eq_true, ↓reduceIte]
        have hf1 : xorFin f1 = g c1 := by
          unfold xorFin; rw [xorList_eq_single _ _ c1 (List.nodup_finRange _) (List.mem_finRange _)]
          · simp only [f1, beq_self_eq_true, ↓reduceIte]
          · intro d _ hne; simp only [f1, beq_false_of_ne hne, Bool.false_eq_true, ↓reduceIte]
        have hf2 : xorFin f2 = g c2 := by
          unfold xorFin; rw [xorList_eq_single _ _ c2 (List.nodup_finRange _) (List.mem_finRange _)]
          · simp only [f2, beq_self_eq_true, ↓reduceIte]
          · intro d _ hne; simp only [f2, beq_false_of_ne hne, Bool.false_eq_true, ↓reduceIte]
        have hf3 : xorFin f3 = g c3 := by
          unfold xorFin; rw [xorList_eq_single _ _ c3 (List.nodup_finRange _) (List.mem_finRange _)]
          · simp only [f3, beq_self_eq_true, ↓reduceIte]
          · intro d _ hne; simp only [f3, beq_false_of_ne hne, Bool.false_eq_true, ↓reduceIte]
        rw [hM, hf0, hf1, hf2, hf3]
      calc
        xorFin gCross = xorFin (fun d => xorFin (fun x => M d x)) := xorFin_congr h1
        _ = xorFin (fun x => xorFin (fun d => M d x)) := xorList_swap _ _ M
        _ = xorFin (fun x =>
              Bool.xor
                (Bool.xor (g (T.crossDart x ⟨0, by decide⟩)) (g (T.crossDart x ⟨2, by decide⟩)))
                (Bool.xor (g (T.crossDart x ⟨1, by decide⟩)) (g (T.crossDart x ⟨3, by decide⟩)))) :=
            xorFin_congr (fun x => (h2 x).symm)
  -- Apply hPart to F
  have hWay2 := hPart F
  have hEnd : xorFin (fun d0 : Fin (2 * G.numEdges) =>
        F (T.endpointDart (unpackOrigDart d0).1 (unpackOrigDart d0).2)) =
      Bool.xor (C.color (T.endpointDart e false)) (C.color (T.endpointDart e true)) := by
    rw [xorFin_double]
    unfold xorFin
    rw [xorList_eq_single _ _ e (List.nodup_finRange _) (List.mem_finRange _)]
    · have hu0 : unpackOrigDart (⟨2 * e.val, by omega⟩ : Fin (2 * G.numEdges)) = (e, false) := by
        apply Prod.ext
        · apply Fin.ext; simp [unpackOrigDart]
        · simp [unpackOrigDart]
      have hu1 : unpackOrigDart (⟨2 * e.val + 1, by omega⟩ : Fin (2 * G.numEdges)) = (e, true) := by
        apply Prod.ext
        · apply Fin.ext; simp [unpackOrigDart]; omega
        · simp [unpackOrigDart]
      simp only [F, hu0, hu1, T.endpointDart_edge, beq_self_eq_true, ↓reduceIte]
    · intro e' _ hne
      have hu0 : (unpackOrigDart (⟨2 * e'.val, by omega⟩ : Fin (2 * G.numEdges))).1 = e' := by
        apply Fin.ext; simp [unpackOrigDart]
      have hu1 : (unpackOrigDart (⟨2 * e'.val + 1, by omega⟩ : Fin (2 * G.numEdges))).1 = e' := by
        apply Fin.ext; simp [unpackOrigDart]; omega
      simp only [F, T.endpointDart_edge, hu0, hu1, beq_false_of_ne hne, Bool.false_eq_true,
                 ↓reduceIte, xor_self]
  have hCross : xorFin (fun x : Fin T.numCrossVerts =>
        Bool.xor
          (Bool.xor (F (T.crossDart x ⟨0, by decide⟩)) (F (T.crossDart x ⟨2, by decide⟩)))
          (Bool.xor (F (T.crossDart x ⟨1, by decide⟩)) (F (T.crossDart x ⟨3, by decide⟩)))) =
      xorOverCrossingsOfEdge T e (fun e' => Bool.xor (z e') (z e)) := by
    unfold xorOverCrossingsOfEdge
    apply xorFin_congr
    intro x
    obtain ⟨hlt, _⟩ := T.crossingPair_geom x
    have hne : (T.crossingPair x).1 ≠ (T.crossingPair x).2 :=
      fun h => Nat.ne_of_lt hlt (congrArg Fin.val h)
    have he0 := crossDart_edge_0 T x
    have he1 := crossDart_edge_1 T x
    have he2 := crossDart_edge_2 T x
    have he3 := crossDart_edge_3 T x
    by_cases h1 : (T.crossingPair x).1 = e
    · have h2 : (T.crossingPair x).2 ≠ e := fun h => hne (h1.trans h.symm)
      simp only [F, he0, he1, he2, he3, h1, beq_self_eq_true, beq_false_of_ne h2,
                 Bool.false_eq_true, ↓reduceIte, xor_self, xor_false_right]
      have hj := C.crossDart_jump_02 x
      rw [h1] at hj
      exact hj
    · by_cases h2 : (T.crossingPair x).2 = e
      · simp only [F, he0, he1, he2, he3, h2, beq_self_eq_true, beq_false_of_ne h1,
                   Bool.false_eq_true, ↓reduceIte, xor_self, xor_false_left]
        have hj := C.crossDart_jump_13 x
        rw [h2] at hj
        exact hj
      · simp only [F, he0, he1, he2, he3, beq_false_of_ne h1, beq_false_of_ne h2,
                   Bool.false_eq_true, ↓reduceIte, xor_self]
  -- Count sub-arcs of e = 1 + #crossings(e) (mod 2)
  have hSubCount :
      xorFin (fun i : Fin T.numPlanarEdges =>
        if T.dartEdge ⟨2 * i.val, by omega⟩ == e then z e else false) =
      Bool.xor (z e) (xorOverCrossingsOfEdge T e (fun _ => z e)) := by
    cases hze : z e with
    | false =>
      have hL : xorFin (fun i : Fin T.numPlanarEdges =>
          if T.dartEdge ⟨2 * i.val, by omega⟩ == e then false else false) = false :=
        xorList_false_of_all _ _ (fun i _ => by simp)
      have hR : xorOverCrossingsOfEdge T e (fun _ => false) = false :=
        xorList_false_of_all _ _ (fun x _ => by split <;> (try split) <;> rfl)
      rw [hL, hR]; rfl
    | true =>
      have hNatCount :
          ((List.finRange T.numPlanarEdges).filter (fun i => T.dartEdge ⟨2 * i.val, by omega⟩ == e)).length =
          1 + ((List.finRange T.numCrossVerts).filter (fun x =>
            (T.crossingPair x).1 == e || (T.crossingPair x).2 == e)).length := by
        let countAll := ((List.finRange (2 * T.numPlanarEdges)).filter (fun d => T.dartEdge d == e)).length
        have hC1 : countAll = 2 * ((List.finRange T.numPlanarEdges).filter (fun i => T.dartEdge ⟨2 * i.val, by omega⟩ == e)).length := by
          have hgen : ∀ (k : Nat) (hk : k ≤ T.numPlanarEdges),
              ((List.range (2 * k)).filter (fun j => if hj : j < 2 * T.numPlanarEdges then T.dartEdge ⟨j, hj⟩ == e else false)).length =
              2 * ((List.range k).filter (fun i => if hi : i < T.numPlanarEdges then T.dartEdge ⟨2 * i, by omega⟩ == e else false)).length := by
            intro k
            induction k with
            | zero => intro _; rfl
            | succ k ih =>
              intro hk
              have h2 : 2 * (k + 1) = (2 * k + 1) + 1 := by omega
              rw [h2, List.range_succ, List.range_succ, List.range_succ]
              simp only [List.filter_append, List.length_append, List.filter_cons, List.filter_nil]
              rw [ih (by omega)]
              have hk_lt : k < T.numPlanarEdges := by omega
              have h2k_lt : 2 * k < 2 * T.numPlanarEdges := by omega
              have h2k1_lt : 2 * k + 1 < 2 * T.numPlanarEdges := by omega
              have ha := alphaFin_even (m := T.numPlanarEdges) (k := k) h2k_lt h2k1_lt
              have ht : T.dartEdge ⟨2 * k + 1, h2k1_lt⟩ = T.dartEdge ⟨2 * k, h2k_lt⟩ := by
                rw [← ha, T.dartEdge_twin]
              simp only [hk_lt, h2k_lt, h2k1_lt, ↓reduceDIte, ht]
              cases (T.dartEdge ⟨2 * k, h2k_lt⟩ == e) <;> simp <;> omega
          change ((List.finRange (2 * T.numPlanarEdges)).filter (fun d => T.dartEdge d == e)).length = _
          rw [filter_finRange_eq_range, filter_finRange_eq_range]
          exact hgen T.numPlanarEdges (Nat.le_refl _)
        have hC2 : countAll = 2 + 2 * ((List.finRange T.numCrossVerts).filter (fun x =>
            (T.crossingPair x).1 == e || (T.crossingPair x).2 == e)).length := by
          have hsplit_len : ∀ {α : Type} (l : List α) (P Q : α → Bool),
              (l.filter P).length = (l.filter (fun x => P x && Q x)).length + (l.filter (fun x => P x && !Q x)).length := by
            intro α l P Q
            induction l with
            | nil => rfl
            | cons a rest ih =>
              simp only [List.filter_cons]
              cases P a <;> cases Q a <;> simp [ih] <;> omega
          have hsp := hsplit_len (List.finRange (2 * T.numPlanarEdges))
            (fun d => T.dartEdge d == e)
            (fun d => match T.dartVert d with | Sum.inl _ => true | Sum.inr _ => false)
          have hOrigLen : ((List.finRange (2 * T.numPlanarEdges)).filter (fun d =>
              (T.dartEdge d == e) && (match T.dartVert d with | Sum.inl _ => true | Sum.inr _ => false))).length = 2 := by
            let a0 := T.endpointDart e false
            let a1 := T.endpointDart e true
            have ha01 : a0 ≠ a1 := by
              intro h
              have h1 := T.endpointDart_left_inv e false
              have h2 := T.endpointDart_left_inv e true
              have hinv : T.endpointDartInv a0 ⟨_, T.endpointDart_vert e false⟩ =
                          T.endpointDartInv a1 ⟨_, T.endpointDart_vert e true⟩ := by congr 1
              rw [h1, h2] at hinv
              cases hinv
            have hpred : ∀ d : Fin (2 * T.numPlanarEdges),
                ((T.dartEdge d == e) && (match T.dartVert d with | Sum.inl _ => true | Sum.inr _ => false)) =
                (d == a0 || d == a1) := by
              intro d
              cases hv : T.dartVert d with
              | inr x =>
                simp only [Bool.and_false]
                have hne0 : d ≠ a0 := fun h => by rw [h, T.endpointDart_vert] at hv; cases hv
                have hne1 : d ≠ a1 := fun h => by rw [h, T.endpointDart_vert] at hv; cases hv
                simp only [beq_false_of_ne hne0, beq_false_of_ne hne1, Bool.or_self]
              | inl v =>
                simp only [Bool.and_true]
                have hr := T.endpointDart_right_inv d ⟨v, hv⟩
                have hed : T.dartEdge d = (T.endpointDartInv d ⟨v, hv⟩).1 := by
                  have := congrArg T.dartEdge hr
                  rw [T.endpointDart_edge] at this
                  exact this.symm
                by_cases heq : T.dartEdge d = e
                · rw [heq, beq_self_eq_true]
                  have he1 : (T.endpointDartInv d ⟨v, hv⟩).1 = e := hed.symm.trans heq
                  cases hb : (T.endpointDartInv d ⟨v, hv⟩).2 with
                  | false =>
                    have hd : d = a0 := by rw [← hr, he1, hb]
                    simp only [hd, beq_self_eq_true, Bool.true_or]
                  | true =>
                    have hd : d = a1 := by rw [← hr, he1, hb]
                    simp only [hd, beq_self_eq_true, Bool.or_true]
                · rw [beq_false_of_ne heq]
                  have hne0 : d ≠ a0 := fun h => heq (by rw [h]; exact T.endpointDart_edge e false)
                  have hne1 : d ≠ a1 := fun h => heq (by rw [h]; exact T.endpointDart_edge e true)
                  simp only [beq_false_of_ne hne0, beq_false_of_ne hne1, Bool.or_self]
            have hfilt : (List.finRange (2 * T.numPlanarEdges)).filter (fun d =>
                (T.dartEdge d == e) && (match T.dartVert d with | Sum.inl _ => true | Sum.inr _ => false)) =
                (List.finRange (2 * T.numPlanarEdges)).filter (fun d => d == a0 || d == a1) := by
              congr 1; funext d; exact hpred d
            rw [hfilt]
            exact filter_eq_two_len (List.finRange _) a0 a1 (List.nodup_finRange _)
              (List.mem_finRange _) (List.mem_finRange _) ha01
          have hCrossLen : ((List.finRange (2 * T.numPlanarEdges)).filter (fun d =>
              (T.dartEdge d == e) && !(match T.dartVert d with | Sum.inl _ => true | Sum.inr _ => false))).length =
              2 * ((List.finRange T.numCrossVerts).filter (fun x =>
                (T.crossingPair x).1 == e || (T.crossingPair x).2 == e)).length := by
            let Q : Fin (2 * T.numPlanarEdges) → Fin T.numCrossVerts → Bool :=
              fun d x => (T.dartEdge d == e) && (T.dartVert d == Sum.inr x)
            have hsum_L : ((List.finRange (2 * T.numPlanarEdges)).map (fun d =>
                ((List.finRange T.numCrossVerts).filter (fun x => Q d x)).length)).sum =
                ((List.finRange (2 * T.numPlanarEdges)).filter (fun d =>
                  (T.dartEdge d == e) && !(match T.dartVert d with | Sum.inl _ => true | Sum.inr _ => false))).length := by
              have hpt : ∀ d, ((List.finRange T.numCrossVerts).filter (fun x => Q d x)).length =
                  if (T.dartEdge d == e) && !(match T.dartVert d with | Sum.inl _ => true | Sum.inr _ => false)
                  then 1 else 0 := by
                intro d
                cases hv : T.dartVert d with
                | inl v =>
                  have hnil : (List.finRange T.numCrossVerts).filter (fun x => Q d x) = [] := by
                    rw [List.filter_eq_nil_iff]; intro x _; simp [Q, hv]
                  simp [hnil]
                | inr x0 =>
                  by_cases he : T.dartEdge d = e
                  · have hfilt : (List.finRange T.numCrossVerts).filter (fun x => Q d x) =
                                 (List.finRange T.numCrossVerts).filter (fun x => x == x0) := by
                      congr 1; funext x
                      by_cases hx : x = x0
                      · subst hx; simp [Q, he, hv]
                      · have hne : (Sum.inr x0 : Fin G.numVerts ⊕ Fin T.numCrossVerts) ≠ Sum.inr x :=
                          fun h => hx (Sum.inr.inj h).symm
                        simp only [Q, he, hv, beq_self_eq_true, Bool.true_and,
                                   beq_false_of_ne hx, beq_false_of_ne hne]
                    rw [hfilt, filter_eq_one_len (List.finRange _) x0 (List.nodup_finRange _) (List.mem_finRange _)]
                    simp [he]
                  · have hnil : (List.finRange T.numCrossVerts).filter (fun x => Q d x) = [] := by
                      rw [List.filter_eq_nil_iff]; intro x _
                      simp only [Q, beq_false_of_ne he, Bool.false_and, Bool.false_eq_true, not_false_eq_true]
                    simp only [hnil, List.length_nil, beq_false_of_ne he, Bool.false_and,
                               Bool.false_eq_true, ↓reduceIte]
              have hsum_ite : ∀ {α : Type} (l : List α) (P : α → Bool),
                  (l.map (fun a => if P a then 1 else 0)).sum = (l.filter P).length := by
                intro α l P
                induction l with
                | nil => rfl
                | cons a rest ih =>
                  simp only [List.map_cons, List.sum_cons, List.filter_cons]
                  cases P a <;> simp [ih] <;> omega
              rw [← hsum_ite]
              congr 1; apply List.map_congr_left; intro d _; exact hpt d
            have hsum_R : ((List.finRange T.numCrossVerts).map (fun x =>
                ((List.finRange (2 * T.numPlanarEdges)).filter (fun d => Q d x)).length)).sum =
                2 * ((List.finRange T.numCrossVerts).filter (fun x =>
                  (T.crossingPair x).1 == e || (T.crossingPair x).2 == e)).length := by
              have hpt : ∀ x, ((List.finRange (2 * T.numPlanarEdges)).filter (fun d => Q d x)).length =
                  if (T.crossingPair x).1 == e || (T.crossingPair x).2 == e then 2 else 0 := by
                intro x
                obtain ⟨hlt, _⟩ := T.crossingPair_geom x
                have hne : (T.crossingPair x).1 ≠ (T.crossingPair x).2 :=
                  fun h => Nat.ne_of_lt hlt (congrArg Fin.val h)
                have he0 := crossDart_edge_0 T x
                have he1 := crossDart_edge_1 T x
                have he2 := crossDart_edge_2 T x
                have he3 := crossDart_edge_3 T x
                by_cases h1 : (T.crossingPair x).1 = e
                · have h2 : (T.crossingPair x).2 ≠ e := fun h => hne (h1.trans h.symm)
                  simp only [h1, beq_self_eq_true, Bool.true_or, ↓reduceIte]
                  have hfilt : (List.finRange (2 * T.numPlanarEdges)).filter (fun d => Q d x) =
                               (List.finRange (2 * T.numPlanarEdges)).filter (fun d =>
                                 d == T.crossDart x ⟨0, by decide⟩ || d == T.crossDart x ⟨2, by decide⟩) := by
                    congr 1; funext d
                    by_cases hv : T.dartVert d = Sum.inr x
                    · obtain ⟨k, hk⟩ := T.crossDart_surj x d hv
                      have hk_cases : k = ⟨0, by decide⟩ ∨ k = ⟨1, by decide⟩ ∨ k = ⟨2, by decide⟩ ∨ k = ⟨3, by decide⟩ := by
                        rcases k with ⟨kv, hkv⟩
                        match kv with
                        | 0 => exact Or.inl rfl | 1 => exact Or.inr (Or.inl rfl)
                        | 2 => exact Or.inr (Or.inr (Or.inl rfl)) | 3 => exact Or.inr (Or.inr (Or.inr rfl))
                        | _ + 4 => omega
                      rcases hk_cases with rfl | rfl | rfl | rfl <;> subst hk
                      · simp only [Q, hv, he0, h1, beq_self_eq_true, Bool.and_self, Bool.true_or]
                      · have hne0 : T.crossDart x ⟨1, by decide⟩ ≠ T.crossDart x ⟨0, by decide⟩ := fun h => by cases T.crossDart_inj x _ _ h
                        have hne2 : T.crossDart x ⟨1, by decide⟩ ≠ T.crossDart x ⟨2, by decide⟩ := fun h => by cases T.crossDart_inj x _ _ h
                        simp only [Q, hv, he1, beq_false_of_ne h2, beq_self_eq_true, Bool.false_and,
                                   beq_false_of_ne hne0, beq_false_of_ne hne2, Bool.or_self]
                      · simp only [Q, hv, he2, h1, beq_self_eq_true, Bool.and_self, Bool.or_true]
                      · have hne0 : T.crossDart x ⟨3, by decide⟩ ≠ T.crossDart x ⟨0, by decide⟩ := fun h => by cases T.crossDart_inj x _ _ h
                        have hne2 : T.crossDart x ⟨3, by decide⟩ ≠ T.crossDart x ⟨2, by decide⟩ := fun h => by cases T.crossDart_inj x _ _ h
                        simp only [Q, hv, he3, beq_false_of_ne h2, beq_self_eq_true, Bool.false_and,
                                   beq_false_of_ne hne0, beq_false_of_ne hne2, Bool.or_self]
                    · have hne0 : d ≠ T.crossDart x ⟨0, by decide⟩ := fun h => hv (h ▸ T.crossDart_vert x _)
                      have hne2 : d ≠ T.crossDart x ⟨2, by decide⟩ := fun h => hv (h ▸ T.crossDart_vert x _)
                      simp only [Q, beq_false_of_ne hv, Bool.and_false,
                                 beq_false_of_ne hne0, beq_false_of_ne hne2, Bool.or_self]
                  rw [hfilt]
                  exact filter_eq_two_len (List.finRange _) _ _ (List.nodup_finRange _)
                    (List.mem_finRange _) (List.mem_finRange _) (fun h => by cases T.crossDart_inj x _ _ h)
                · by_cases h2 : (T.crossingPair x).2 = e
                  · simp only [h2, beq_self_eq_true, Bool.or_true, ↓reduceIte]
                    have hfilt : (List.finRange (2 * T.numPlanarEdges)).filter (fun d => Q d x) =
                                 (List.finRange (2 * T.numPlanarEdges)).filter (fun d =>
                                   d == T.crossDart x ⟨1, by decide⟩ || d == T.crossDart x ⟨3, by decide⟩) := by
                      congr 1; funext d
                      by_cases hv : T.dartVert d = Sum.inr x
                      · obtain ⟨k, hk⟩ := T.crossDart_surj x d hv
                        have hk_cases : k = ⟨0, by decide⟩ ∨ k = ⟨1, by decide⟩ ∨ k = ⟨2, by decide⟩ ∨ k = ⟨3, by decide⟩ := by
                          rcases k with ⟨kv, hkv⟩
                          match kv with
                          | 0 => exact Or.inl rfl | 1 => exact Or.inr (Or.inl rfl)
                          | 2 => exact Or.inr (Or.inr (Or.inl rfl)) | 3 => exact Or.inr (Or.inr (Or.inr rfl))
                          | _ + 4 => omega
                        rcases hk_cases with rfl | rfl | rfl | rfl <;> subst hk
                        · have hne1 : T.crossDart x ⟨0, by decide⟩ ≠ T.crossDart x ⟨1, by decide⟩ := fun h => by cases T.crossDart_inj x _ _ h
                          have hne3 : T.crossDart x ⟨0, by decide⟩ ≠ T.crossDart x ⟨3, by decide⟩ := fun h => by cases T.crossDart_inj x _ _ h
                          simp only [Q, hv, he0, beq_false_of_ne h1, beq_self_eq_true, Bool.false_and,
                                     beq_false_of_ne hne1, beq_false_of_ne hne3, Bool.or_self]
                        · simp only [Q, hv, he1, h2, beq_self_eq_true, Bool.and_self, Bool.true_or]
                        · have hne1 : T.crossDart x ⟨2, by decide⟩ ≠ T.crossDart x ⟨1, by decide⟩ := fun h => by cases T.crossDart_inj x _ _ h
                          have hne3 : T.crossDart x ⟨2, by decide⟩ ≠ T.crossDart x ⟨3, by decide⟩ := fun h => by cases T.crossDart_inj x _ _ h
                          simp only [Q, hv, he2, beq_false_of_ne h1, beq_self_eq_true, Bool.false_and,
                                     beq_false_of_ne hne1, beq_false_of_ne hne3, Bool.or_self]
                        · simp only [Q, hv, he3, h2, beq_self_eq_true, Bool.and_self, Bool.or_true]
                      · have hne1 : d ≠ T.crossDart x ⟨1, by decide⟩ := fun h => hv (h ▸ T.crossDart_vert x _)
                        have hne3 : d ≠ T.crossDart x ⟨3, by decide⟩ := fun h => hv (h ▸ T.crossDart_vert x _)
                        simp only [Q, beq_false_of_ne hv, Bool.and_false,
                                   beq_false_of_ne hne1, beq_false_of_ne hne3, Bool.or_self]
                    rw [hfilt]
                    exact filter_eq_two_len (List.finRange _) _ _ (List.nodup_finRange _)
                      (List.mem_finRange _) (List.mem_finRange _) (fun h => by cases T.crossDart_inj x _ _ h)
                  · simp only [beq_false_of_ne h1, beq_false_of_ne h2, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
                    have hnil : (List.finRange (2 * T.numPlanarEdges)).filter (fun d => Q d x) = [] := by
                      rw [List.filter_eq_nil_iff]
                      intro d _
                      by_cases hv : T.dartVert d = Sum.inr x
                      · obtain ⟨k, hk⟩ := T.crossDart_surj x d hv
                        subst hk
                        have hed := T.crossDart_edge x k
                        by_cases hm : k.val % 2 = 0
                        · simp only [hm, ↓reduceIte] at hed
                          simp only [Q, hed, beq_false_of_ne h1, Bool.false_and, Bool.false_eq_true, not_false_eq_true]
                        · simp only [hm, ↓reduceIte] at hed
                          simp only [Q, hed, beq_false_of_ne h2, Bool.false_and, Bool.false_eq_true, not_false_eq_true]
                      · simp only [Q, beq_false_of_ne hv, Bool.and_false, Bool.false_eq_true, not_false_eq_true]
                    simp [hnil]
              have hsum_ite2 : ∀ {α : Type} (l : List α) (P : α → Bool),
                  (l.map (fun a => if P a then 2 else 0)).sum = 2 * (l.filter P).length := by
                intro α l P
                induction l with
                | nil => rfl
                | cons a rest ih =>
                  simp only [List.map_cons, List.sum_cons, List.filter_cons]
                  cases P a <;> simp [ih] <;> omega
              rw [← hsum_ite2]
              congr 1; apply List.map_congr_left; intro x _; exact hpt x
            rw [← hsum_L, sum_filter_swap, hsum_R]
          change ((List.finRange (2 * T.numPlanarEdges)).filter (fun d => T.dartEdge d == e)).length = _
          rw [hsp, hOrigLen, hCrossLen]
        omega
      have hL : xorFin (fun i : Fin T.numPlanarEdges =>
            if T.dartEdge ⟨2 * i.val, by omega⟩ == e then true else false) =
          decide (((List.finRange T.numPlanarEdges).filter (fun i => T.dartEdge ⟨2 * i.val, by omega⟩ == e)).length % 2 = 1) :=
        xorList_ite_true _ _
      have hR : xorOverCrossingsOfEdge T e (fun _ => true) =
          decide (((List.finRange T.numCrossVerts).filter (fun x =>
            (T.crossingPair x).1 == e || (T.crossingPair x).2 == e)).length % 2 = 1) := by
        unfold xorOverCrossingsOfEdge xorFin
        rw [← xorList_ite_true]
        apply xorList_congr
        intro x _
        cases (T.crossingPair x).1 == e <;> cases (T.crossingPair x).2 == e <;> rfl
      rw [hL, hR, hNatCount]
      generalize ((List.finRange T.numCrossVerts).filter _).length = k
      have hk : k % 2 = 0 ∨ k % 2 = 1 := by omega
      rcases hk with h0 | h1
      · have h1' : (1 + k) % 2 = 1 := by omega
        simp [h0, h1']
      · have h0' : (1 + k) % 2 = 0 := by omega
        simp [h1, h0']
  have hEq : Bool.xor (z e) (xorOverCrossingsOfEdge T e (fun _ => z e)) =
             Bool.xor
               (Bool.xor (C.color (T.endpointDart e false)) (C.color (T.endpointDart e true)))
               (xorOverCrossingsOfEdge T e (fun e' => Bool.xor (z e') (z e))) := by
    rw [← hSubCount, ← hWay1, hWay2, hEnd, hCross]
  have hSplitCross : xorOverCrossingsOfEdge T e (fun e' => Bool.xor (z e') (z e)) =
      Bool.xor (xorOverCrossingsOfEdge T e z) (xorOverCrossingsOfEdge T e (fun _ => z e)) := by
    unfold xorOverCrossingsOfEdge
    rw [← xorFin_xor]
    apply xorFin_congr
    intro x
    cases (T.crossingPair x).1 == e <;> cases (T.crossingPair x).2 == e <;> rfl
  rw [hSplitCross] at hEq
  have hCancel : ∀ a b c k : Bool, Bool.xor a k = Bool.xor b (Bool.xor c k) → b = Bool.xor a c := by
    intro a b c k h; cases a <;> cases b <;> cases c <;> cases k <;> simp_all
  have hres := hCancel (z e)
    (Bool.xor (C.color (T.endpointDart e false)) (C.color (T.endpointDart e true)))
    (xorOverCrossingsOfEdge T e z)
    (xorOverCrossingsOfEdge T e (fun _ => z e)) hEq
  rw [xorOverCrossingsOfEdge_eq_xorMustCross] at hres
  exact hres

/-! ## 4. Telescoping Around $C_2 = A + C$ on $\Theta(2,6,10)$ and $\Theta(2,8,8)$ -/

/-- Edge indicator of cycle $C_1 = A + B$ on $\Theta(2,6,10)$ (`A = [0,1]`, `B = [2..7]`). -/
def z2610AB (e : Fin theta2610SimpleGraph.numEdges) : Bool := decide (e.val < 8)

/-- Edge indicator of cycle $C_1 = A + B$ on $\Theta(2,8,8)$ (`A = [0,1]`, `B = [2..9]`). -/
def z288AB (e : Fin theta288SimpleGraph.numEdges) : Bool := decide (e.val < 10)

private theorem deg2_turn_xor {S : S2JordanSchoenfliesModel} {G : SimpleGraphFin}
    {T : TopologicalS2Thrackle S G} {z : Fin G.numEdges → Bool}
    (C : FaceColoring T z) (e₁ e₂ : Fin G.numEdges)
    (hnext : T.sigma (T.endpointDart e₁ true) = T.endpointDart e₂ false) :
    Bool.xor (C.color (T.endpointDart e₁ true)) (C.color (T.endpointDart e₂ false)) = z e₂ := by
  have hj := C.sigma_jump (T.endpointDart e₁ true)
  rw [hnext, T.endpointDart_edge] at hj
  exact hj

/-- **Main Theorem ($\Theta(2,6,10)$ `rot0` Impossibility from Face 2-Coloring)**:
    For ANY `T : TopologicalS2Thrackle S theta2610SimpleGraph`, if the cycle $C_1 = A + B$
    admits a face 2-coloring `C : FaceColoring T z2610AB`, then `theta2610RotOf T ≠ .rot0`. -/
theorem theta2610_faceColoring_forbids_rot0 {S : S2JordanSchoenfliesModel}
    (T : TopologicalS2Thrackle S theta2610SimpleGraph)
    (C : FaceColoring T z2610AB) :
    theta2610RotOf T ≠ .rot0 := by
  have hsig : ∀ (e₁ e₂ : Fin theta2610SimpleGraph.numEdges) (b₁ b₂ : Bool),
      (thetaPoleRotation (extractTheta2610PoleBits T).1 (extractTheta2610PoleBits T).2)[(packOrigDart (e₁, b₁)).val]! =
        (packOrigDart (e₂, b₂)).val →
      T.sigma (T.endpointDart e₁ b₁) = T.endpointDart e₂ b₂ := by
    intro e₁ e₂ b₁ b₂ hval
    have hm := extractTheta2610_matches_poleRotation T (packOrigDart (e₁, b₁))
    have hfin : T.origSigmaFin (packOrigDart (e₁, b₁)) = packOrigDart (e₂, b₂) :=
      Fin.ext (hm.trans hval)
    have hcomm := T.endpointDart_origSigmaFin (packOrigDart (e₁, b₁))
    rw [hfin] at hcomm
    have hu1 : unpackOrigDart (packOrigDart (e₁, b₁)) = (e₁, b₁) := unpack_packOrigDart (e₁, b₁)
    have hu2 : unpackOrigDart (packOrigDart (e₂, b₂)) = (e₂, b₂) := unpack_packOrigDart (e₂, b₂)
    rw [hu1, hu2] at hcomm
    exact hcomm.symm
  have hA_turn : T.sigma (T.endpointDart ⟨0, by decide⟩ true) = T.endpointDart ⟨1, by decide⟩ false :=
    hsig _ _ _ _ (by cases (extractTheta2610PoleBits T).1 <;> cases (extractTheta2610PoleBits T).2 <;> decide)
  have hA0 := C.edge_endpoint_xor ⟨0, by decide⟩
  have hA1 := C.edge_endpoint_xor ⟨1, by decide⟩
  have hAt := deg2_turn_xor C ⟨0, by decide⟩ ⟨1, by decide⟩ hA_turn
  have hC_turn : ∀ (k : Nat) (hk : 8 ≤ k) (hk1 : k + 1 < 18),
      T.sigma (T.endpointDart ⟨k, by change k < 18; omega⟩ true) =
        T.endpointDart ⟨k + 1, hk1⟩ false := by
    intro k hk hk1
    apply hsig
    have hall : ∀ (r0 r1 : Bool), (List.range 18).all (fun k =>
        !(8 ≤ k && k + 1 < 18) ||
        ((thetaPoleRotation r0 r1)[2 * k + 1]! == 2 * (k + 1))) = true := by
      intro r0 r1; cases r0 <;> cases r1 <;> decide
    have hm := (List.all_eq_true.mp (hall (extractTheta2610PoleBits T).1 (extractTheta2610PoleBits T).2)) k
      (List.mem_range.mpr (by omega))
    simp only [Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff,
               decide_eq_false_iff_not, beq_iff_eq] at hm
    rcases hm with (h | h) | h
    · exact absurd hk h
    · exact absurd hk1 h
    · simpa [packOrigDart] using h
  have hC_walk : ∀ (k : Nat) (hk : 8 ≤ k) (hk18 : k < 18),
      Bool.xor (C.color (T.endpointDart ⟨8, by decide⟩ false))
               (C.color (T.endpointDart ⟨k, hk18⟩ true)) =
      xorList (fun j => if hj : j < 18 then xorMustCross theta2610SimpleGraph ⟨j, hj⟩ z2610AB else false)
        (List.range' 8 (k - 8 + 1)) := by
    intro k
    induction k with
    | zero => intro hk; omega
    | succ k ih =>
      intro hk hk18
      by_cases h8 : k + 1 = 8
      · have hk7 : k = 7 := by omega
        subst hk7
        have h8e := C.edge_endpoint_xor ⟨8, by decide⟩
        have hz8 : z2610AB ⟨8, by decide⟩ = false := rfl
        rw [hz8, xor_false_left] at h8e
        rw [h8e]
        simp [List.range', xorList_cons, xorList_nil]
      · have ih' := ih (by omega) (by omega)
        have hturn := deg2_turn_xor C ⟨k, by change k < 18; omega⟩ ⟨k + 1, hk18⟩ (hC_turn k (by omega) hk18)
        have hedge := C.edge_endpoint_xor ⟨k + 1, hk18⟩
        have hz0 : z2610AB ⟨k + 1, hk18⟩ = false := by
          simp only [z2610AB, decide_eq_false_iff_not]; omega
        rw [hz0, xor_false_left] at hedge
        rw [hz0] at hturn
        have hstep : Bool.xor (C.color (T.endpointDart ⟨8, by decide⟩ false))
                              (C.color (T.endpointDart ⟨k + 1, hk18⟩ true)) =
                     Bool.xor (Bool.xor (C.color (T.endpointDart ⟨8, by decide⟩ false))
                                        (C.color (T.endpointDart ⟨k, by change k < 18; omega⟩ true)))
                              (Bool.xor (Bool.xor (C.color (T.endpointDart ⟨k, by change k < 18; omega⟩ true))
                                                  (C.color (T.endpointDart ⟨k + 1, hk18⟩ false)))
                                        (Bool.xor (C.color (T.endpointDart ⟨k + 1, hk18⟩ false))
                                                  (C.color (T.endpointDart ⟨k + 1, hk18⟩ true)))) := by
          generalize C.color (T.endpointDart ⟨8, by decide⟩ false) = a
          generalize C.color (T.endpointDart ⟨k, by change k < 18; omega⟩ true) = b
          generalize C.color (T.endpointDart ⟨k + 1, hk18⟩ false) = c
          generalize C.color (T.endpointDart ⟨k + 1, hk18⟩ true) = d
          cases a <;> cases b <;> cases c <;> cases d <;> rfl
        rw [hstep, ih', hturn, hedge, xor_false_left]
        have hr : List.range' 8 (k + 1 - 8 + 1) = List.range' 8 (k - 8 + 1) ++ [k + 1] := by
          have h1 : k + 1 - 8 + 1 = (k - 8 + 1) + 1 := by omega
          have h2 : 8 + (k - 8 + 1) = k + 1 := by omega
          rw [h1, List.range'_concat, Nat.one_mul, h2]
        rw [hr, xorList_append, xorList_cons, xorList_nil, xor_false_right]
        simp [hk18]
  have hC_total := hC_walk 17 (by omega) (by decide)
  have hP1 : Bool.xor (C.color (T.endpointDart ⟨1, by decide⟩ true))
                      (C.color (T.endpointDart ⟨17, by decide⟩ true)) =
             !(extractTheta2610PoleBits T).2 := by
    cases hr1 : (extractTheta2610PoleBits T).2 with
    | true =>
      have hs : T.sigma (T.endpointDart ⟨1, by decide⟩ true) = T.endpointDart ⟨17, by decide⟩ true :=
        hsig _ _ _ _ (by rw [hr1]; cases (extractTheta2610PoleBits T).1 <;> decide)
      have hj := C.sigma_jump (T.endpointDart ⟨1, by decide⟩ true)
      rw [hs, T.endpointDart_edge] at hj
      exact hj
    | false =>
      have hs1 : T.sigma (T.endpointDart ⟨1, by decide⟩ true) = T.endpointDart ⟨7, by decide⟩ true :=
        hsig _ _ _ _ (by rw [hr1]; cases (extractTheta2610PoleBits T).1 <;> decide)
      have hs2 : T.sigma (T.endpointDart ⟨7, by decide⟩ true) = T.endpointDart ⟨17, by decide⟩ true :=
        hsig _ _ _ _ (by rw [hr1]; cases (extractTheta2610PoleBits T).1 <;> decide)
      have hj1 := C.sigma_jump (T.endpointDart ⟨1, by decide⟩ true)
      have hj2 := C.sigma_jump (T.endpointDart ⟨7, by decide⟩ true)
      rw [hs1, T.endpointDart_edge] at hj1
      rw [hs2, T.endpointDart_edge] at hj2
      have hcomb : Bool.xor (C.color (T.endpointDart ⟨1, by decide⟩ true))
                            (C.color (T.endpointDart ⟨17, by decide⟩ true)) =
                   Bool.xor (Bool.xor (C.color (T.endpointDart ⟨1, by decide⟩ true))
                                      (C.color (T.endpointDart ⟨7, by decide⟩ true)))
                            (Bool.xor (C.color (T.endpointDart ⟨7, by decide⟩ true))
                                      (C.color (T.endpointDart ⟨17, by decide⟩ true))) := by
        generalize C.color (T.endpointDart ⟨1, by decide⟩ true) = a
        generalize C.color (T.endpointDart ⟨7, by decide⟩ true) = b
        generalize C.color (T.endpointDart ⟨17, by decide⟩ true) = c
        cases a <;> cases b <;> cases c <;> rfl
      rw [hcomb, hj1, hj2]; rfl
  have hP0 : Bool.xor (C.color (T.endpointDart ⟨8, by decide⟩ false))
                      (C.color (T.endpointDart ⟨0, by decide⟩ false)) =
             !(extractTheta2610PoleBits T).1 := by
    cases hr0 : (extractTheta2610PoleBits T).1 with
    | false =>
      have hs : T.sigma (T.endpointDart ⟨8, by decide⟩ false) = T.endpointDart ⟨0, by decide⟩ false :=
        hsig _ _ _ _ (by rw [hr0]; cases (extractTheta2610PoleBits T).2 <;> decide)
      have hj := C.sigma_jump (T.endpointDart ⟨8, by decide⟩ false)
      rw [hs, T.endpointDart_edge] at hj
      exact hj
    | true =>
      have hs1 : T.sigma (T.endpointDart ⟨8, by decide⟩ false) = T.endpointDart ⟨2, by decide⟩ false :=
        hsig _ _ _ _ (by rw [hr0]; cases (extractTheta2610PoleBits T).2 <;> decide)
      have hs2 : T.sigma (T.endpointDart ⟨2, by decide⟩ false) = T.endpointDart ⟨0, by decide⟩ false :=
        hsig _ _ _ _ (by rw [hr0]; cases (extractTheta2610PoleBits T).2 <;> decide)
      have hj1 := C.sigma_jump (T.endpointDart ⟨8, by decide⟩ false)
      have hj2 := C.sigma_jump (T.endpointDart ⟨2, by decide⟩ false)
      rw [hs1, T.endpointDart_edge] at hj1
      rw [hs2, T.endpointDart_edge] at hj2
      have hcomb : Bool.xor (C.color (T.endpointDart ⟨8, by decide⟩ false))
                            (C.color (T.endpointDart ⟨0, by decide⟩ false)) =
                   Bool.xor (Bool.xor (C.color (T.endpointDart ⟨8, by decide⟩ false))
                                      (C.color (T.endpointDart ⟨2, by decide⟩ false)))
                            (Bool.xor (C.color (T.endpointDart ⟨2, by decide⟩ false))
                                      (C.color (T.endpointDart ⟨0, by decide⟩ false))) := by
        generalize C.color (T.endpointDart ⟨8, by decide⟩ false) = a
        generalize C.color (T.endpointDart ⟨2, by decide⟩ false) = b
        generalize C.color (T.endpointDart ⟨0, by decide⟩ false) = c
        cases a <;> cases b <;> cases c <;> rfl
      rw [hcomb, hj1, hj2]; rfl
  have hTele : Bool.xor
      (Bool.xor (Bool.xor (C.color (T.endpointDart ⟨0, by decide⟩ false))
                          (C.color (T.endpointDart ⟨0, by decide⟩ true)))
                (Bool.xor (Bool.xor (C.color (T.endpointDart ⟨0, by decide⟩ true))
                                    (C.color (T.endpointDart ⟨1, by decide⟩ false)))
                          (Bool.xor (C.color (T.endpointDart ⟨1, by decide⟩ false))
                                    (C.color (T.endpointDart ⟨1, by decide⟩ true)))))
      (Bool.xor (Bool.xor (C.color (T.endpointDart ⟨1, by decide⟩ true))
                          (C.color (T.endpointDart ⟨17, by decide⟩ true)))
                (Bool.xor (Bool.xor (C.color (T.endpointDart ⟨8, by decide⟩ false))
                                    (C.color (T.endpointDart ⟨17, by decide⟩ true)))
                          (Bool.xor (C.color (T.endpointDart ⟨8, by decide⟩ false))
                                    (C.color (T.endpointDart ⟨0, by decide⟩ false))))) = false := by
    generalize C.color (T.endpointDart ⟨0, by decide⟩ false) = a0
    generalize C.color (T.endpointDart ⟨0, by decide⟩ true) = a1
    generalize C.color (T.endpointDart ⟨1, by decide⟩ false) = a2
    generalize C.color (T.endpointDart ⟨1, by decide⟩ true) = a3
    generalize C.color (T.endpointDart ⟨17, by decide⟩ true) = c1
    generalize C.color (T.endpointDart ⟨8, by decide⟩ false) = c0
    cases a0 <;> cases a1 <;> cases a2 <;> cases a3 <;> cases c1 <;> cases c0 <;> rfl
  rw [hA0, hAt, hA1, hP1, hC_total, hP0] at hTele
  have hAC : Bool.xor
      (Bool.xor (xorMustCross theta2610SimpleGraph ⟨0, by decide⟩ z2610AB)
                (xorMustCross theta2610SimpleGraph ⟨1, by decide⟩ z2610AB))
      (xorList (fun j => if hj : j < 18 then xorMustCross theta2610SimpleGraph ⟨j, hj⟩ z2610AB else false)
        (List.range' 8 (17 - 8 + 1))) = false := by
    decide
  have hdiff : (extractTheta2610PoleBits T).1 ≠ (extractTheta2610PoleBits T).2 := by
    have hz0 : z2610AB ⟨0, by decide⟩ = true := rfl
    have hz1 : z2610AB ⟨1, by decide⟩ = true := rfl
    rw [hz0, hz1] at hTele
    intro heq
    rw [heq] at hTele
    generalize xorMustCross theta2610SimpleGraph ⟨0, by decide⟩ z2610AB = x0 at hTele hAC
    generalize xorMustCross theta2610SimpleGraph ⟨1, by decide⟩ z2610AB = x1 at hTele hAC
    generalize xorList (fun j => if hj : j < 18 then xorMustCross theta2610SimpleGraph ⟨j, hj⟩ z2610AB else false)
      (List.range' 8 (17 - 8 + 1)) = xc at hTele hAC
    cases (extractTheta2610PoleBits T).2 <;> cases x0 <;> cases x1 <;> cases xc <;> simp_all
  intro hrot
  unfold theta2610RotOf at hrot
  cases h1 : (extractTheta2610PoleBits T).1 <;> cases h2 : (extractTheta2610PoleBits T).2 <;>
    simp_all

/-- **Main Theorem ($\Theta(2,8,8)$ `rot0` Impossibility from Face 2-Coloring)**:
    For ANY `T : TopologicalS2Thrackle S theta288SimpleGraph`, if the cycle $C_1 = A + B$
    admits a face 2-coloring `C : FaceColoring T z288AB`, then `theta288RotOf T ≠ .rot0`. -/
theorem theta288_faceColoring_forbids_rot0 {S : S2JordanSchoenfliesModel}
    (T : TopologicalS2Thrackle S theta288SimpleGraph)
    (C : FaceColoring T z288AB) :
    theta288RotOf T ≠ .rot0 := by
  have hsig : ∀ (e₁ e₂ : Fin theta288SimpleGraph.numEdges) (b₁ b₂ : Bool),
      (theta288PoleRotation (extractTheta288PoleBits T).1 (extractTheta288PoleBits T).2)[(packOrigDart (e₁, b₁)).val]! =
        (packOrigDart (e₂, b₂)).val →
      T.sigma (T.endpointDart e₁ b₁) = T.endpointDart e₂ b₂ := by
    intro e₁ e₂ b₁ b₂ hval
    have hm := extractTheta288_matches_poleRotation T (packOrigDart (e₁, b₁))
    have hfin : T.origSigmaFin (packOrigDart (e₁, b₁)) = packOrigDart (e₂, b₂) :=
      Fin.ext (hm.trans hval)
    have hcomm := T.endpointDart_origSigmaFin (packOrigDart (e₁, b₁))
    rw [hfin] at hcomm
    have hu1 : unpackOrigDart (packOrigDart (e₁, b₁)) = (e₁, b₁) := unpack_packOrigDart (e₁, b₁)
    have hu2 : unpackOrigDart (packOrigDart (e₂, b₂)) = (e₂, b₂) := unpack_packOrigDart (e₂, b₂)
    rw [hu1, hu2] at hcomm
    exact hcomm.symm
  have hA_turn : T.sigma (T.endpointDart ⟨0, by decide⟩ true) = T.endpointDart ⟨1, by decide⟩ false :=
    hsig _ _ _ _ (by cases (extractTheta288PoleBits T).1 <;> cases (extractTheta288PoleBits T).2 <;> decide)
  have hA0 := C.edge_endpoint_xor ⟨0, by decide⟩
  have hA1 := C.edge_endpoint_xor ⟨1, by decide⟩
  have hAt := deg2_turn_xor C ⟨0, by decide⟩ ⟨1, by decide⟩ hA_turn
  have hC_turn : ∀ (k : Nat) (hk : 10 ≤ k) (hk1 : k + 1 < 18),
      T.sigma (T.endpointDart ⟨k, by change k < 18; omega⟩ true) =
        T.endpointDart ⟨k + 1, hk1⟩ false := by
    intro k hk hk1
    apply hsig
    have hall : ∀ (r0 r1 : Bool), (List.range 18).all (fun k =>
        !(10 ≤ k && k + 1 < 18) ||
        ((theta288PoleRotation r0 r1)[2 * k + 1]! == 2 * (k + 1))) = true := by
      intro r0 r1; cases r0 <;> cases r1 <;> decide
    have hm := (List.all_eq_true.mp (hall (extractTheta288PoleBits T).1 (extractTheta288PoleBits T).2)) k
      (List.mem_range.mpr (by omega))
    simp only [Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff,
               decide_eq_false_iff_not, beq_iff_eq] at hm
    rcases hm with (h | h) | h
    · exact absurd hk h
    · exact absurd hk1 h
    · simpa [packOrigDart] using h
  have hC_walk : ∀ (k : Nat) (hk : 10 ≤ k) (hk18 : k < 18),
      Bool.xor (C.color (T.endpointDart ⟨10, by decide⟩ false))
               (C.color (T.endpointDart ⟨k, hk18⟩ true)) =
      xorList (fun j => if hj : j < 18 then xorMustCross theta288SimpleGraph ⟨j, hj⟩ z288AB else false)
        (List.range' 10 (k - 10 + 1)) := by
    intro k
    induction k with
    | zero => intro hk; omega
    | succ k ih =>
      intro hk hk18
      by_cases h10 : k + 1 = 10
      · have hk9 : k = 9 := by omega
        subst hk9
        have h10e := C.edge_endpoint_xor ⟨10, by decide⟩
        have hz10 : z288AB ⟨10, by decide⟩ = false := rfl
        rw [hz10, xor_false_left] at h10e
        rw [h10e]
        simp [List.range', xorList_cons, xorList_nil]
      · have ih' := ih (by omega) (by omega)
        have hturn := deg2_turn_xor C ⟨k, by change k < 18; omega⟩ ⟨k + 1, hk18⟩ (hC_turn k (by omega) hk18)
        have hedge := C.edge_endpoint_xor ⟨k + 1, hk18⟩
        have hz0 : z288AB ⟨k + 1, hk18⟩ = false := by
          simp only [z288AB, decide_eq_false_iff_not]; omega
        rw [hz0, xor_false_left] at hedge
        rw [hz0] at hturn
        have hstep : Bool.xor (C.color (T.endpointDart ⟨10, by decide⟩ false))
                              (C.color (T.endpointDart ⟨k + 1, hk18⟩ true)) =
                     Bool.xor (Bool.xor (C.color (T.endpointDart ⟨10, by decide⟩ false))
                                        (C.color (T.endpointDart ⟨k, by change k < 18; omega⟩ true)))
                              (Bool.xor (Bool.xor (C.color (T.endpointDart ⟨k, by change k < 18; omega⟩ true))
                                                  (C.color (T.endpointDart ⟨k + 1, hk18⟩ false)))
                                        (Bool.xor (C.color (T.endpointDart ⟨k + 1, hk18⟩ false))
                                                  (C.color (T.endpointDart ⟨k + 1, hk18⟩ true)))) := by
          generalize C.color (T.endpointDart ⟨10, by decide⟩ false) = a
          generalize C.color (T.endpointDart ⟨k, by change k < 18; omega⟩ true) = b
          generalize C.color (T.endpointDart ⟨k + 1, hk18⟩ false) = c
          generalize C.color (T.endpointDart ⟨k + 1, hk18⟩ true) = d
          cases a <;> cases b <;> cases c <;> cases d <;> rfl
        rw [hstep, ih', hturn, hedge, xor_false_left]
        have hr : List.range' 10 (k + 1 - 10 + 1) = List.range' 10 (k - 10 + 1) ++ [k + 1] := by
          have h1 : k + 1 - 10 + 1 = (k - 10 + 1) + 1 := by omega
          have h2 : 10 + (k - 10 + 1) = k + 1 := by omega
          rw [h1, List.range'_concat, Nat.one_mul, h2]
        rw [hr, xorList_append, xorList_cons, xorList_nil, xor_false_right]
        simp [hk18]
  have hC_total := hC_walk 17 (by omega) (by decide)
  have hP1 : Bool.xor (C.color (T.endpointDart ⟨1, by decide⟩ true))
                      (C.color (T.endpointDart ⟨17, by decide⟩ true)) =
             !(extractTheta288PoleBits T).2 := by
    cases hr1 : (extractTheta288PoleBits T).2 with
    | true =>
      have hs : T.sigma (T.endpointDart ⟨1, by decide⟩ true) = T.endpointDart ⟨17, by decide⟩ true :=
        hsig _ _ _ _ (by rw [hr1]; cases (extractTheta288PoleBits T).1 <;> decide)
      have hj := C.sigma_jump (T.endpointDart ⟨1, by decide⟩ true)
      rw [hs, T.endpointDart_edge] at hj
      exact hj
    | false =>
      have hs1 : T.sigma (T.endpointDart ⟨1, by decide⟩ true) = T.endpointDart ⟨9, by decide⟩ true :=
        hsig _ _ _ _ (by rw [hr1]; cases (extractTheta288PoleBits T).1 <;> decide)
      have hs2 : T.sigma (T.endpointDart ⟨9, by decide⟩ true) = T.endpointDart ⟨17, by decide⟩ true :=
        hsig _ _ _ _ (by rw [hr1]; cases (extractTheta288PoleBits T).1 <;> decide)
      have hj1 := C.sigma_jump (T.endpointDart ⟨1, by decide⟩ true)
      have hj2 := C.sigma_jump (T.endpointDart ⟨9, by decide⟩ true)
      rw [hs1, T.endpointDart_edge] at hj1
      rw [hs2, T.endpointDart_edge] at hj2
      have hcomb : Bool.xor (C.color (T.endpointDart ⟨1, by decide⟩ true))
                            (C.color (T.endpointDart ⟨17, by decide⟩ true)) =
                   Bool.xor (Bool.xor (C.color (T.endpointDart ⟨1, by decide⟩ true))
                                      (C.color (T.endpointDart ⟨9, by decide⟩ true)))
                            (Bool.xor (C.color (T.endpointDart ⟨9, by decide⟩ true))
                                      (C.color (T.endpointDart ⟨17, by decide⟩ true))) := by
        generalize C.color (T.endpointDart ⟨1, by decide⟩ true) = a
        generalize C.color (T.endpointDart ⟨9, by decide⟩ true) = b
        generalize C.color (T.endpointDart ⟨17, by decide⟩ true) = c
        cases a <;> cases b <;> cases c <;> rfl
      rw [hcomb, hj1, hj2]; rfl
  have hP0 : Bool.xor (C.color (T.endpointDart ⟨10, by decide⟩ false))
                      (C.color (T.endpointDart ⟨0, by decide⟩ false)) =
             !(extractTheta288PoleBits T).1 := by
    cases hr0 : (extractTheta288PoleBits T).1 with
    | false =>
      have hs : T.sigma (T.endpointDart ⟨10, by decide⟩ false) = T.endpointDart ⟨0, by decide⟩ false :=
        hsig _ _ _ _ (by rw [hr0]; cases (extractTheta288PoleBits T).2 <;> decide)
      have hj := C.sigma_jump (T.endpointDart ⟨10, by decide⟩ false)
      rw [hs, T.endpointDart_edge] at hj
      exact hj
    | true =>
      have hs1 : T.sigma (T.endpointDart ⟨10, by decide⟩ false) = T.endpointDart ⟨2, by decide⟩ false :=
        hsig _ _ _ _ (by rw [hr0]; cases (extractTheta288PoleBits T).2 <;> decide)
      have hs2 : T.sigma (T.endpointDart ⟨2, by decide⟩ false) = T.endpointDart ⟨0, by decide⟩ false :=
        hsig _ _ _ _ (by rw [hr0]; cases (extractTheta288PoleBits T).2 <;> decide)
      have hj1 := C.sigma_jump (T.endpointDart ⟨10, by decide⟩ false)
      have hj2 := C.sigma_jump (T.endpointDart ⟨2, by decide⟩ false)
      rw [hs1, T.endpointDart_edge] at hj1
      rw [hs2, T.endpointDart_edge] at hj2
      have hcomb : Bool.xor (C.color (T.endpointDart ⟨10, by decide⟩ false))
                            (C.color (T.endpointDart ⟨0, by decide⟩ false)) =
                   Bool.xor (Bool.xor (C.color (T.endpointDart ⟨10, by decide⟩ false))
                                      (C.color (T.endpointDart ⟨2, by decide⟩ false)))
                            (Bool.xor (C.color (T.endpointDart ⟨2, by decide⟩ false))
                                      (C.color (T.endpointDart ⟨0, by decide⟩ false))) := by
        generalize C.color (T.endpointDart ⟨10, by decide⟩ false) = a
        generalize C.color (T.endpointDart ⟨2, by decide⟩ false) = b
        generalize C.color (T.endpointDart ⟨0, by decide⟩ false) = c
        cases a <;> cases b <;> cases c <;> rfl
      rw [hcomb, hj1, hj2]; rfl
  have hTele : Bool.xor
      (Bool.xor (Bool.xor (C.color (T.endpointDart ⟨0, by decide⟩ false))
                          (C.color (T.endpointDart ⟨0, by decide⟩ true)))
                (Bool.xor (Bool.xor (C.color (T.endpointDart ⟨0, by decide⟩ true))
                                    (C.color (T.endpointDart ⟨1, by decide⟩ false)))
                          (Bool.xor (C.color (T.endpointDart ⟨1, by decide⟩ false))
                                    (C.color (T.endpointDart ⟨1, by decide⟩ true)))))
      (Bool.xor (Bool.xor (C.color (T.endpointDart ⟨1, by decide⟩ true))
                          (C.color (T.endpointDart ⟨17, by decide⟩ true)))
                (Bool.xor (Bool.xor (C.color (T.endpointDart ⟨10, by decide⟩ false))
                                    (C.color (T.endpointDart ⟨17, by decide⟩ true)))
                          (Bool.xor (C.color (T.endpointDart ⟨10, by decide⟩ false))
                                    (C.color (T.endpointDart ⟨0, by decide⟩ false))))) = false := by
    generalize C.color (T.endpointDart ⟨0, by decide⟩ false) = a0
    generalize C.color (T.endpointDart ⟨0, by decide⟩ true) = a1
    generalize C.color (T.endpointDart ⟨1, by decide⟩ false) = a2
    generalize C.color (T.endpointDart ⟨1, by decide⟩ true) = a3
    generalize C.color (T.endpointDart ⟨17, by decide⟩ true) = c1
    generalize C.color (T.endpointDart ⟨10, by decide⟩ false) = c0
    cases a0 <;> cases a1 <;> cases a2 <;> cases a3 <;> cases c1 <;> cases c0 <;> rfl
  rw [hA0, hAt, hA1, hP1, hC_total, hP0] at hTele
  have hAC : Bool.xor
      (Bool.xor (xorMustCross theta288SimpleGraph ⟨0, by decide⟩ z288AB)
                (xorMustCross theta288SimpleGraph ⟨1, by decide⟩ z288AB))
      (xorList (fun j => if hj : j < 18 then xorMustCross theta288SimpleGraph ⟨j, hj⟩ z288AB else false)
        (List.range' 10 (17 - 10 + 1))) = false := by
    decide
  have hdiff : (extractTheta288PoleBits T).1 ≠ (extractTheta288PoleBits T).2 := by
    have hz0 : z288AB ⟨0, by decide⟩ = true := rfl
    have hz1 : z288AB ⟨1, by decide⟩ = true := rfl
    rw [hz0, hz1] at hTele
    intro heq
    rw [heq] at hTele
    generalize xorMustCross theta288SimpleGraph ⟨0, by decide⟩ z288AB = x0 at hTele hAC
    generalize xorMustCross theta288SimpleGraph ⟨1, by decide⟩ z288AB = x1 at hTele hAC
    generalize xorList (fun j => if hj : j < 18 then xorMustCross theta288SimpleGraph ⟨j, hj⟩ z288AB else false)
      (List.range' 10 (17 - 10 + 1)) = xc at hTele hAC
    cases (extractTheta288PoleBits T).2 <;> cases x0 <;> cases x1 <;> cases xc <;> simp_all
  intro hrot
  unfold theta288RotOf at hrot
  cases h1 : (extractTheta288PoleBits T).1 <;> cases h2 : (extractTheta288PoleBits T).2 <;>
    simp_all

end FaceColoring

end Db666

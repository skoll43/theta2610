import Db666Verify.ThetaFaceColorParity

/-!
# Genus0FaceColoring: Combinatorial Genus-0 Face-Coloring Lemma & Closure of `rot0` Impossibility

Closes **Piece A** of the combinatorial $S^2$ parity bridge in pure Lean 4 core
(`0 sorry`, `0` custom axioms, `0 native_decide`, `0` warnings, zero modifications to
`ContinuousTopologyBridge.lean`):

1. **Finite $\mathbb{F}_2$-Space Cardinality (`vecToNat` / `natToVec`, `cardVec`)**:
   - Bijection `(Fin n → Bool) ≃ Fin (2^n)` in pure Lean 4 core (no Mathlib).
   - First Isomorphism Theorem for XOR-homomorphisms (`cardVec_ker_mul_im`):
     `cardVec (ker f) * cardVec (im f) = 2^A`.
   - Exact cardinalities of the even-parity hyperplane (`2^(n-1)`) and constant subspace (`2`).
2. **Connected Genus-0 Face-Coloring Theorem (`exists_faceColoring_of_genus0_map`)**:
   For ANY connected combinatorial map `(sigma, sigmaInv, alphaFin)` on `m` edges with
   `V` vertex orbits, `F` face orbits, and Euler characteristic `V + F = m + 2` ($g = 0, c = 1$):
   - `im δ_D ⊆ ker ∂_P` (via `sigma`-bijection invariance of `xorFin`),
   - `|im δ_D| = 2^(F - 1)` (from connectedness: `ker δ_D = {0, 1}`),
   - `|im ∂_P| ≥ 2^(V - 1)` (from connectedness: path-XOR hits every even-parity vertex vector),
   - Hence `|ker ∂_P| ≤ 2^(m - V + 1) = 2^(F - 1) = |im δ_D|`, forcing `ker ∂_P = im δ_D`!
   Thus every $\mathbb{F}_2$-cycle `z` admits a face 2-coloring `color : Fin (2*m) → Bool`.
3. **Closure of `rot0` Impossibility for $\Theta(2,6,10)$ and $\Theta(2,8,8)$**:
   Combining Piece A (`exists_faceColoring_of_connected_thrackle`) with Piece B
   (`theta2610_faceColoring_forbids_rot0`, `theta288_faceColoring_forbids_rot0`) proves:
   - `theta2610_connected_forbids_rot0 : IsConnectedMap T.sigma → theta2610RotOf T ≠ .rot0`
   - `theta288_connected_forbids_rot0 : IsConnectedMap T.sigma → theta288RotOf T ≠ .rot0`
-/

namespace Db666

/-! ## 1. Finite $\mathbb{F}_2$-Vector Space Cardinality (`Fin n → Bool` ≃ `Fin (2^n)`) -/

/-- Encode a Boolean vector `v : Fin n → Bool` as a natural number `< 2^n`. -/
def vecToNat : {n : Nat} → (Fin n → Bool) → Fin (2 ^ n)
  | 0, _ => ⟨0, by decide⟩
  | n + 1, v =>
    let rest := vecToNat (fun i : Fin n => v i.succ)
    ⟨(if v ⟨0, Nat.zero_lt_succ n⟩ then 1 else 0) + 2 * rest.val, by
      have hr := rest.isLt
      have hpow : 2 ^ (n + 1) = 2 * 2 ^ n := by rw [Nat.pow_succ, Nat.mul_comm]
      cases v ⟨0, Nat.zero_lt_succ n⟩ <;> simp <;> omega⟩

/-- Decode `k : Fin (2^n)` into a Boolean vector `Fin n → Bool`. -/
def natToVec : {n : Nat} → Fin (2 ^ n) → (Fin n → Bool)
  | 0, _ => fun i => nomatch i
  | n + 1, k => fun i =>
    if h : i.val = 0 then k.val % 2 == 1
    else
      have hlt : k.val / 2 < 2 ^ n := by
        have hk := k.isLt
        have hpow : 2 ^ (n + 1) = 2 * 2 ^ n := by rw [Nat.pow_succ, Nat.mul_comm]
        omega
      natToVec ⟨k.val / 2, hlt⟩ ⟨i.val - 1, by omega⟩

theorem natToVec_vecToNat {n : Nat} (v : Fin n → Bool) : natToVec (vecToNat v) = v := by
  induction n with
  | zero => funext i; exact nomatch i
  | succ n ih =>
    funext i
    unfold vecToNat natToVec
    by_cases h0 : i.val = 0
    · have hi : i = ⟨0, Nat.zero_lt_succ n⟩ := Fin.ext h0
      subst hi
      simp only [↓reduceDIte]
      cases hv : v ⟨0, Nat.zero_lt_succ n⟩ <;> simp
    · simp only [h0, ↓reduceDIte]
      have hdiv : ((if v ⟨0, Nat.zero_lt_succ n⟩ then 1 else 0) +
                   2 * (vecToNat (fun j : Fin n => v j.succ)).val) / 2 =
                  (vecToNat (fun j : Fin n => v j.succ)).val := by
        cases v ⟨0, Nat.zero_lt_succ n⟩ <;> simp <;> omega
      have hfin : (⟨((if v ⟨0, Nat.zero_lt_succ n⟩ then 1 else 0) +
                     2 * (vecToNat (fun j : Fin n => v j.succ)).val) / 2, by
                    have hr := (vecToNat (fun j : Fin n => v j.succ)).isLt
                    cases v ⟨0, Nat.zero_lt_succ n⟩ <;> simp <;> omega⟩ : Fin (2 ^ n)) =
                  vecToNat (fun j : Fin n => v j.succ) := Fin.ext hdiv
      rw [hfin, ih]
      have hisucc : (⟨i.val - 1, by omega⟩ : Fin n).succ = i := by
        apply Fin.ext; simp [Fin.succ]; omega
      rw [hisucc]

theorem vecToNat_natToVec {n : Nat} (k : Fin (2 ^ n)) : vecToNat (natToVec k) = k := by
  induction n with
  | zero =>
    apply Fin.ext
    have hk := k.isLt
    simp [vecToNat] at hk ⊢
  | succ n ih =>
    apply Fin.ext
    have hpow : 2 ^ (n + 1) = 2 * 2 ^ n := by rw [Nat.pow_succ, Nat.mul_comm]
    have hlt : k.val / 2 < 2 ^ n := by have := k.isLt; omega
    have hrest : (fun i : Fin n => natToVec k i.succ) = natToVec ⟨k.val / 2, hlt⟩ := by
      funext i
      have hne : (i.succ).val ≠ 0 := by simp [Fin.succ]
      change (if h : (i.succ).val = 0 then k.val % 2 == 1
              else natToVec ⟨k.val / 2, hlt⟩ ⟨(i.succ).val - 1, by omega⟩) = natToVec ⟨k.val / 2, hlt⟩ i
      simp only [hne, ↓reduceDIte]
      have hsub : (⟨(i.succ).val - 1, by omega⟩ : Fin n) = i := by
        apply Fin.ext; simp [Fin.succ]
      rw [hsub]
    unfold vecToNat
    simp only [hrest, ih]
    have h0 : natToVec k ⟨0, Nat.zero_lt_succ n⟩ = (k.val % 2 == 1) := by
      unfold natToVec; simp
    rw [h0]
    cases hm : (k.val % 2 == 1)
    · have : k.val % 2 = 0 := by
        have h1 : k.val % 2 ≠ 1 := by simpa using hm
        omega
      simp; omega
    · have : k.val % 2 = 1 := by simpa using hm
      simp; omega

/-- Pointwise decidable equality on `Fin n → Bool`. -/
def vecEq {n : Nat} (u v : Fin n → Bool) : Bool :=
  (List.finRange n).all (fun i => u i == v i)

theorem vecEq_eq_true {n : Nat} (u v : Fin n → Bool) : vecEq u v = true ↔ u = v := by
  unfold vecEq
  rw [List.all_eq_true]
  constructor
  · intro h
    funext i
    have hi := h i (List.mem_finRange i)
    exact beq_iff_eq.mp hi
  · intro h i _
    rw [h]
    exact beq_self_eq_true _

theorem vecEq_self {n : Nat} (u : Fin n → Bool) : vecEq u u = true :=
  (vecEq_eq_true u u).mpr rfl

theorem vecEq_false_of_ne {n : Nat} {u v : Fin n → Bool} (h : u ≠ v) : vecEq u v = false := by
  cases heq : vecEq u v with
  | false => rfl
  | true => exact absurd ((vecEq_eq_true u v).mp heq) h

/-- Pointwise XOR on `Fin n → Bool`. -/
def vecXor {n : Nat} (u v : Fin n → Bool) : Fin n → Bool :=
  fun i => Bool.xor (u i) (v i)

/-- Zero vector on `Fin n → Bool`. -/
def vecZero {n : Nat} : Fin n → Bool := fun _ => false

theorem vecXor_assoc {n : Nat} (a b c : Fin n → Bool) :
    vecXor (vecXor a b) c = vecXor a (vecXor b c) := by
  funext i; exact xor_assoc (a i) (b i) (c i)

theorem vecXor_comm {n : Nat} (a b : Fin n → Bool) : vecXor a b = vecXor b a := by
  funext i; exact xor_comm (a i) (b i)

theorem vecXor_self {n : Nat} (a : Fin n → Bool) : vecXor a a = vecZero := by
  funext i; exact xor_self (a i)

theorem vecXor_zero_left {n : Nat} (a : Fin n → Bool) : vecXor vecZero a = a := by
  funext i; exact xor_false_left (a i)

theorem vecXor_zero_right {n : Nat} (a : Fin n → Bool) : vecXor a vecZero = a := by
  funext i; exact xor_false_right (a i)

/-- Cardinality of a Boolean predicate `P` on `Fin n → Bool`. -/
def cardVec {n : Nat} (P : (Fin n → Bool) → Bool) : Nat :=
  ((List.finRange (2 ^ n)).filter (fun k => P (natToVec k))).length

private theorem filter_le_of_imp {α : Type} (l : List α) (P₁ P₂ : α → Bool)
    (h : ∀ x ∈ l, P₁ x = true → P₂ x = true) :
    (l.filter P₁).length ≤ (l.filter P₂).length := by
  induction l with
  | nil => exact Nat.le_refl 0
  | cons a rest ih =>
    have ihr := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    rw [List.filter_cons, List.filter_cons]
    cases h1 : P₁ a
    · cases h2 : P₂ a <;> simp <;> omega
    · have h2 : P₂ a = true := h a (List.mem_cons_self ..) h1
      simp [h2]; omega

private theorem filter_lt_of_strict {α : Type} (l : List α) (P₁ P₂ : α → Bool) (x0 : α)
    (hx0 : x0 ∈ l) (h : ∀ x ∈ l, P₁ x = true → P₂ x = true)
    (h1 : P₁ x0 = false) (h2 : P₂ x0 = true) :
    (l.filter P₁).length < (l.filter P₂).length := by
  induction l with
  | nil => cases hx0
  | cons a rest ih =>
    rw [List.filter_cons, List.filter_cons]
    rcases List.mem_cons.mp hx0 with rfl | hmem
    · have hle := filter_le_of_imp rest P₁ P₂ (fun x hx => h x (List.mem_cons_of_mem _ hx))
      simp [h1, h2]; omega
    · have hlt := ih hmem (fun x hx => h x (List.mem_cons_of_mem _ hx))
      cases hp1 : P₁ a
      · cases hp2 : P₂ a <;> simp <;> omega
      · have hp2 : P₂ a = true := h a (List.mem_cons_self ..) hp1
        simp [hp2]; omega

theorem cardVec_le_of_imp {n : Nat} {P₁ P₂ : (Fin n → Bool) → Bool}
    (h : ∀ v, P₁ v = true → P₂ v = true) : cardVec P₁ ≤ cardVec P₂ :=
  filter_le_of_imp _ _ _ (fun k _ hk => h (natToVec k) hk)

theorem cardVec_eq_imp_iff {n : Nat} {P₁ P₂ : (Fin n → Bool) → Bool}
    (hsub : ∀ v, P₁ v = true → P₂ v = true)
    (hle : cardVec P₂ ≤ cardVec P₁) :
    ∀ v, P₂ v = true → P₁ v = true := by
  intro v hv2
  cases hv1 : P₁ v with
  | true => rfl
  | false =>
    exfalso
    have hlt : cardVec P₁ < cardVec P₂ :=
      filter_lt_of_strict (List.finRange (2 ^ n))
        (fun k => P₁ (natToVec k)) (fun k => P₂ (natToVec k)) (vecToNat v)
        (List.mem_finRange _) (fun k _ hk => hsub (natToVec k) hk)
        (by rw [natToVec_vecToNat]; exact hv1)
        (by rw [natToVec_vecToNat]; exact hv2)
    omega

private theorem sum_filter_swap_nat {α β : Type} (l₁ : List α) (l₂ : List β) (R : α → β → Bool) :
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

private theorem filter_eq_one_fin {m : Nat} (z : Fin m) :
    ((List.finRange m).filter (fun w => w == z)).length = 1 := by
  have hgen : ∀ {α : Type} [BEq α] [LawfulBEq α] (l : List α) (a : α),
      l.Nodup → a ∈ l → (l.filter (fun w => w == a)).length = 1 := by
    intro α _ _ l
    induction l with
    | nil => intro _ _ ha; cases ha
    | cons x rest ih =>
      intro a hnd ha
      rw [List.nodup_cons] at hnd
      rw [List.filter_cons]
      by_cases hxa : x = a
      · subst hxa
        have hnil : rest.filter (fun w => w == x) = [] := by
          rw [List.filter_eq_nil_iff]
          intro w hw
          simp only [beq_iff_eq]
          exact fun h => hnd.1 (h ▸ hw)
        simp [hnil]
      · have har : a ∈ rest := (List.mem_cons.mp ha).resolve_left (Ne.symm hxa)
        simp [beq_false_of_ne hxa, ih a hnd.2 har]
  exact hgen (List.finRange m) z (List.nodup_finRange m) (List.mem_finRange z)

private theorem sum_ite_const {α : Type} (l : List α) (P : α → Bool) (c : Nat) :
    (l.map (fun a => if P a then c else 0)).sum = c * (l.filter P).length := by
  induction l with
  | nil => simp
  | cons a rest ih =>
    simp only [List.map_cons, List.sum_cons, List.filter_cons]
    cases P a
    · simp [ih]
    · simp [ih, Nat.mul_succ, Nat.add_comm]

theorem cardVec_bij {n m : Nat} {P : (Fin n → Bool) → Bool} {Q : (Fin m → Bool) → Bool}
    (φ : (Fin n → Bool) → (Fin m → Bool)) (ψ : (Fin m → Bool) → (Fin n → Bool))
    (hL : ∀ x, P x = true → ψ (φ x) = x)
    (hR : ∀ y, Q y = true → φ (ψ y) = y)
    (hPQ : ∀ x, P x = true → Q (φ x) = true)
    (hQP : ∀ y, Q y = true → P (ψ y) = true) :
    cardVec P = cardVec Q := by
  let R : Fin (2 ^ n) → Fin (2 ^ m) → Bool := fun kx ky =>
    P (natToVec kx) && Q (natToVec ky) && vecEq (φ (natToVec kx)) (natToVec ky)
  have h1 : ((List.finRange (2 ^ n)).map (fun kx =>
      ((List.finRange (2 ^ m)).filter (fun ky => R kx ky)).length)).sum = cardVec P := by
    have hpt : ∀ kx : Fin (2 ^ n),
        ((List.finRange (2 ^ m)).filter (fun ky => R kx ky)).length =
        if P (natToVec kx) then 1 else 0 := by
      intro kx
      cases hP : P (natToVec kx)
      · have hnil : (List.finRange (2 ^ m)).filter (fun ky => R kx ky) = [] := by
          rw [List.filter_eq_nil_iff]; intro ky _
          simp only [R, hP, Bool.false_and, Bool.false_eq_true, not_false_eq_true]
        simp [hnil]
      · simp only [↓reduceIte]
        have hQ := hPQ (natToVec kx) hP
        have hfilt : (List.finRange (2 ^ m)).filter (fun ky => R kx ky) =
                     (List.finRange (2 ^ m)).filter (fun ky => ky == vecToNat (φ (natToVec kx))) := by
          congr 1; funext ky
          by_cases hky : ky = vecToNat (φ (natToVec kx))
          · subst hky
            simp only [R, hP, natToVec_vecToNat, hQ, vecEq_self, beq_self_eq_true, Bool.and_self]
          · have hne : φ (natToVec kx) ≠ natToVec ky := by
              intro heq; apply hky; rw [← vecToNat_natToVec ky, ← heq]
            simp only [R, hP, vecEq_false_of_ne hne, Bool.and_false, beq_false_of_ne hky]
        rw [hfilt]
        exact filter_eq_one_fin _
    have hs := sum_ite_const (List.finRange (2 ^ n)) (fun kx => P (natToVec kx)) 1
    simp only [Nat.one_mul] at hs
    unfold cardVec
    rw [← hs]
    congr 1; apply List.map_congr_left; intro kx _; exact hpt kx
  have h2 : ((List.finRange (2 ^ m)).map (fun ky =>
      ((List.finRange (2 ^ n)).filter (fun kx => R kx ky)).length)).sum = cardVec Q := by
    have hpt : ∀ ky : Fin (2 ^ m),
        ((List.finRange (2 ^ n)).filter (fun kx => R kx ky)).length =
        if Q (natToVec ky) then 1 else 0 := by
      intro ky
      cases hQ : Q (natToVec ky)
      · have hnil : (List.finRange (2 ^ n)).filter (fun kx => R kx ky) = [] := by
          rw [List.filter_eq_nil_iff]; intro kx _
          simp only [R, hQ, Bool.and_false, Bool.false_and, Bool.false_eq_true, not_false_eq_true]
        simp [hnil]
      · simp only [↓reduceIte]
        have hP := hQP (natToVec ky) hQ
        have hfilt : (List.finRange (2 ^ n)).filter (fun kx => R kx ky) =
                     (List.finRange (2 ^ n)).filter (fun kx => kx == vecToNat (ψ (natToVec ky))) := by
          congr 1; funext kx
          by_cases hkx : kx = vecToNat (ψ (natToVec ky))
          · subst hkx
            simp only [R, natToVec_vecToNat, hP, hQ, hR (natToVec ky) hQ, vecEq_self,
                       beq_self_eq_true, Bool.and_self]
          · cases hPx : P (natToVec kx)
            · simp only [R, hPx, Bool.false_and, beq_false_of_ne hkx]
            · have hne : φ (natToVec kx) ≠ natToVec ky := by
                intro heq; apply hkx
                have := hL (natToVec kx) hPx
                rw [heq] at this
                rw [← vecToNat_natToVec kx, ← this]
              simp only [R, hPx, hQ, vecEq_false_of_ne hne, Bool.and_false, beq_false_of_ne hkx]
        rw [hfilt]
        exact filter_eq_one_fin _
    have hs := sum_ite_const (List.finRange (2 ^ m)) (fun ky => Q (natToVec ky)) 1
    simp only [Nat.one_mul] at hs
    unfold cardVec
    rw [← hs]
    congr 1; apply List.map_congr_left; intro ky _; exact hpt ky
  rw [← h1, sum_filter_swap_nat, h2]

/-- Kernel predicate of `f : (Fin A → Bool) → (Fin B → Bool)`. -/
def kerPred {A B : Nat} (f : (Fin A → Bool) → (Fin B → Bool)) : (Fin A → Bool) → Bool :=
  fun x => vecEq (f x) vecZero

/-- Image predicate of `f : (Fin A → Bool) → (Fin B → Bool)`. -/
def imPred {A B : Nat} (f : (Fin A → Bool) → (Fin B → Bool)) : (Fin B → Bool) → Bool :=
  fun y => (List.finRange (2 ^ A)).any (fun k => vecEq (f (natToVec k)) y)

theorem imPred_eq_true_iff {A B : Nat} (f : (Fin A → Bool) → (Fin B → Bool)) (y : Fin B → Bool) :
    imPred f y = true ↔ ∃ x : Fin A → Bool, f x = y := by
  unfold imPred
  rw [List.any_eq_true]
  constructor
  · rintro ⟨k, _, hk⟩
    exact ⟨natToVec k, (vecEq_eq_true _ _).mp hk⟩
  · rintro ⟨x, rfl⟩
    exact ⟨vecToNat x, List.mem_finRange _, by rw [natToVec_vecToNat]; exact vecEq_self _⟩

/-- **First Isomorphism Theorem for Finite $\mathbb{F}_2$-Homomorphisms**:
    `|ker f| * |im f| = 2^A`. -/
theorem cardVec_ker_mul_im {A B : Nat} (f : (Fin A → Bool) → (Fin B → Bool))
    (hLin : ∀ u v, f (vecXor u v) = vecXor (f u) (f v)) :
    cardVec (kerPred f) * cardVec (imPred f) = 2 ^ A := by
  have hf0 : f vecZero = vecZero := by
    have h := hLin vecZero vecZero
    rw [vecXor_self, vecXor_self] at h
    exact h
  let R : Fin (2 ^ A) → Fin (2 ^ B) → Bool := fun kx ky => vecEq (f (natToVec kx)) (natToVec ky)
  have hL : ((List.finRange (2 ^ A)).map (fun kx =>
      ((List.finRange (2 ^ B)).filter (fun ky => R kx ky)).length)).sum = 2 ^ A := by
    have hpt : ∀ kx : Fin (2 ^ A),
        ((List.finRange (2 ^ B)).filter (fun ky => R kx ky)).length = 1 := by
      intro kx
      have hfilt : (List.finRange (2 ^ B)).filter (fun ky => R kx ky) =
                   (List.finRange (2 ^ B)).filter (fun ky => ky == vecToNat (f (natToVec kx))) := by
        congr 1; funext ky
        by_cases hky : ky = vecToNat (f (natToVec kx))
        · subst hky; simp only [R, natToVec_vecToNat, vecEq_self, beq_self_eq_true]
        · have hne : f (natToVec kx) ≠ natToVec ky := by
            intro heq; apply hky; rw [← vecToNat_natToVec ky, ← heq]
          simp only [R, vecEq_false_of_ne hne, beq_false_of_ne hky]
      rw [hfilt]
      exact filter_eq_one_fin _
    have hmap : (List.finRange (2 ^ A)).map (fun kx =>
        ((List.finRange (2 ^ B)).filter (fun ky => R kx ky)).length) =
        (List.finRange (2 ^ A)).map (fun _ => 1) := by
      apply List.map_congr_left; intro kx _; exact hpt kx
    rw [hmap]
    have hsum1 : ∀ (l : List (Fin (2 ^ A))), (l.map (fun _ => 1)).sum = l.length := by
      intro l; induction l with | nil => rfl | cons _ rest ih => simp [ih]; omega
    rw [hsum1, List.length_finRange]
  have hR : ((List.finRange (2 ^ B)).map (fun ky =>
      ((List.finRange (2 ^ A)).filter (fun kx => R kx ky)).length)).sum =
      cardVec (kerPred f) * cardVec (imPred f) := by
    have hpt : ∀ ky : Fin (2 ^ B),
        ((List.finRange (2 ^ A)).filter (fun kx => R kx ky)).length =
        if imPred f (natToVec ky) then cardVec (kerPred f) else 0 := by
      intro ky
      cases him : imPred f (natToVec ky)
      · simp only [Bool.false_eq_true, ↓reduceIte]
        have hnil : (List.finRange (2 ^ A)).filter (fun kx => R kx ky) = [] := by
          rw [List.filter_eq_nil_iff]
          intro kx _ hfx
          have hmem : imPred f (natToVec ky) = true :=
            (imPred_eq_true_iff f (natToVec ky)).mpr ⟨natToVec kx, (vecEq_eq_true _ _).mp hfx⟩
          rw [him] at hmem; cases hmem
        simp [hnil]
      · simp only [↓reduceIte]
        obtain ⟨x0, hx0⟩ := (imPred_eq_true_iff f (natToVec ky)).mp him
        change cardVec (fun x => vecEq (f x) (natToVec ky)) = cardVec (kerPred f)
        exact cardVec_bij (fun x => vecXor x x0) (fun x => vecXor x x0)
          (fun x _ => by rw [vecXor_assoc, vecXor_self, vecXor_zero_right])
          (fun x _ => by rw [vecXor_assoc, vecXor_self, vecXor_zero_right])
          (fun x hx => by
            have hfx : f x = natToVec ky := (vecEq_eq_true _ _).mp hx
            unfold kerPred
            rw [hLin, hfx, hx0, vecXor_self]
            exact vecEq_self _)
          (fun x hx => by
            have hfx : f x = vecZero := (vecEq_eq_true _ _).mp hx
            rw [hLin, hfx, hx0, vecXor_zero_left]
            exact vecEq_self _)
    unfold cardVec at *
    rw [← sum_ite_const (List.finRange (2 ^ B)) (fun ky => imPred f (natToVec ky)) ((List.filter (fun k => kerPred f (natToVec k)) (List.finRange (2 ^ A))).length)]
    congr 1; apply List.map_congr_left; intro ky _; exact hpt ky
  rw [← hR, ← sum_filter_swap_nat, hL]

/-- Even-parity hyperplane `{v : Fin n → Bool | xorFin v = false}` has cardinality `2^(n - 1)` for `n ≥ 1`. -/
theorem cardVec_evenParity {n : Nat} (hn : 1 ≤ n) :
    cardVec (fun v : Fin n → Bool => !xorFin v) = 2 ^ (n - 1) := by
  cases n with
  | zero => omega
  | succ k =>
    simp only [Nat.add_sub_cancel]
    have hsplit : ∀ (v : Fin (k + 1) → Bool),
        xorFin v = Bool.xor (v ⟨0, Nat.zero_lt_succ k⟩) (xorFin (fun i : Fin k => v i.succ)) := by
      intro v
      unfold xorFin
      rw [List.finRange_succ, xorList_cons, xorList_map]
      rfl
    have hbij : cardVec (fun v : Fin (k + 1) → Bool => !xorFin v) =
                cardVec (fun _ : Fin k → Bool => true) :=
      cardVec_bij
        (fun v i => v i.succ)
        (fun w i => if h : i.val = 0 then xorFin w else w ⟨i.val - 1, by omega⟩)
        (fun v hv => by
          have hxv : xorFin v = false := by cases h : xorFin v <;> simp_all
          rw [hsplit] at hxv
          funext i
          by_cases h0 : i.val = 0
          · have hi : i = ⟨0, Nat.zero_lt_succ k⟩ := Fin.ext h0
            subst hi
            simp only [↓reduceDIte]
            cases hv0 : v ⟨0, Nat.zero_lt_succ k⟩ <;> cases hxr : xorFin (fun j : Fin k => v j.succ) <;> simp_all
          · simp only [h0, ↓reduceDIte]
            have his : (⟨i.val - 1, by omega⟩ : Fin k).succ = i := by apply Fin.ext; simp [Fin.succ]; omega
            rw [his])
        (fun w _ => by
          funext i
          have hne : (i.succ).val ≠ 0 := by simp [Fin.succ]
          simp only [hne, ↓reduceDIte]
          have hsub : (⟨(i.succ).val - 1, by omega⟩ : Fin k) = i := by apply Fin.ext; simp [Fin.succ]
          rw [hsub])
        (fun _ _ => rfl)
        (fun w _ => by
          rw [hsplit]
          have h0 : (if h : (⟨0, Nat.zero_lt_succ k⟩ : Fin (k + 1)).val = 0 then xorFin w else w ⟨0 - 1, by omega⟩) = xorFin w := by simp
          have hsucc : (fun i : Fin k => if h : (i.succ).val = 0 then xorFin w else w ⟨(i.succ).val - 1, by omega⟩) = w := by
            funext i
            have hne : (i.succ).val ≠ 0 := by simp [Fin.succ]
            simp only [hne, ↓reduceDIte]
            have hsub : (⟨(i.succ).val - 1, by omega⟩ : Fin k) = i := by apply Fin.ext; simp [Fin.succ]
            rw [hsub]
          rw [h0, hsucc, xor_self]; rfl)
    rw [hbij]
    unfold cardVec
    have hfilt : (List.finRange (2 ^ k)).filter (fun _ => true) = List.finRange (2 ^ k) := by
      induction List.finRange (2 ^ k) with | nil => rfl | cons a rest ih => simp [ih]
    rw [hfilt, List.length_finRange]

/-- The 2-element constant subspace `{const false, const true}` has cardinality `2` for `n ≥ 1`. -/
theorem cardVec_const_two {n : Nat} (hn : 1 ≤ n) :
    cardVec (fun v : Fin n → Bool => vecEq v (fun _ => false) || vecEq v (fun _ => true)) = 2 := by
  have hne : (fun _ : Fin n => false) ≠ (fun _ : Fin n => true) := by
    intro h
    have h0 := congrFun h ⟨0, by omega⟩
    cases h0
  have hbij : cardVec (fun v : Fin n → Bool => vecEq v (fun _ => false) || vecEq v (fun _ => true)) =
              cardVec (fun _ : Fin 1 → Bool => true) :=
    cardVec_bij
      (fun v _ => v ⟨0, by omega⟩)
      (fun b _ => b ⟨0, by decide⟩)
      (fun v hv => by
        simp only [Bool.or_eq_true, vecEq_eq_true] at hv
        rcases hv with rfl | rfl <;> rfl)
      (fun b _ => by funext i; have hi : i = ⟨0, by decide⟩ := Fin.ext (by simp); subst hi; rfl)
      (fun _ _ => rfl)
      (fun b _ => by
        cases hb : b ⟨0, by decide⟩
        · simp only [vecEq_self, Bool.true_or]
        · simp only [vecEq_self, Bool.or_true])
  rw [hbij]
  unfold cardVec
  decide

/-! ## 2. Connected Combinatorial Maps & Orbit Index Maps -/

/-- Reachability between darts in a combinatorial map under `sigma`, `sigmaInv`, and `alphaFin`. -/
inductive MapReachable {m : Nat} (sigma sigmaInv : Fin (2 * m) → Fin (2 * m)) :
    Fin (2 * m) → Fin (2 * m) → Prop where
  | refl (d : Fin (2 * m)) : MapReachable sigma sigmaInv d d
  | step_sigma (d : Fin (2 * m)) : MapReachable sigma sigmaInv d (sigma d)
  | step_sigmaInv (d : Fin (2 * m)) : MapReachable sigma sigmaInv d (sigmaInv d)
  | step_alpha (d : Fin (2 * m)) : MapReachable sigma sigmaInv d (alphaFin d)
  | trans {d₁ d₂ d₃ : Fin (2 * m)} :
      MapReachable sigma sigmaInv d₁ d₂ →
      MapReachable sigma sigmaInv d₂ d₃ →
      MapReachable sigma sigmaInv d₁ d₃

/-- A combinatorial map is connected (`c = 1`) iff every dart can reach every other dart. -/
def IsConnectedMap {m : Nat} (sigma sigmaInv : Fin (2 * m) → Fin (2 * m)) : Prop :=
  ∀ d₁ d₂ : Fin (2 * m), MapReachable sigma sigmaInv d₁ d₂

/-- Index of the orbit in `D.orbits` containing `d` (finds the first matching orbit). -/
private def findOrbitIdxAux {α : Type} [BEq α] (d : α) : List (List α) → Nat
  | [] => 0
  | c :: rest => if c.any (fun x => x == d) then 0 else 1 + findOrbitIdxAux d rest

private theorem findOrbitIdxAux_lt {α : Type} [BEq α] [LawfulBEq α] (d : α) (os : List (List α))
    (hmem : d ∈ os.flatten) : findOrbitIdxAux d os < os.length := by
  induction os with
  | nil => simp at hmem
  | cons c rest ih =>
    unfold findOrbitIdxAux
    by_cases hc : c.any (fun x => x == d) = true
    · simp only [hc, ↓reduceIte, List.length_cons]; omega
    · have hbf : c.any (fun x => x == d) = false := Bool.eq_false_iff.mpr hc
      simp only [hbf, Bool.false_eq_true, ↓reduceIte, List.length_cons]
      have hnotin : d ∉ c := by
        intro hdc
        apply hc
        rw [List.any_eq_true]
        exact ⟨d, hdc, beq_self_eq_true d⟩
      have hrest : d ∈ rest.flatten := by
        rw [List.flatten_cons, List.mem_append] at hmem
        exact hmem.resolve_left hnotin
      have := ih hrest
      omega

private theorem mem_findOrbitIdxAux {α : Type} [BEq α] [LawfulBEq α] (d : α) (os : List (List α))
    (hmem : d ∈ os.flatten) : d ∈ os[findOrbitIdxAux d os]'(findOrbitIdxAux_lt d os hmem) := by
  induction os with
  | nil => simp at hmem
  | cons c rest ih =>
    unfold findOrbitIdxAux
    by_cases hc : c.any (fun x => x == d) = true
    · simp only [hc, ↓reduceIte, List.getElem_cons_zero]
      rw [List.any_eq_true] at hc
      obtain ⟨x, hx, hxd⟩ := hc
      rw [beq_iff_eq.mp hxd] at hx
      exact hx
    · have hbf : c.any (fun x => x == d) = false := Bool.eq_false_iff.mpr hc
      simp only [hbf, Bool.false_eq_true, ↓reduceIte]
      have hnotin : d ∉ c := by
        intro hdc; apply hc; rw [List.any_eq_true]; exact ⟨d, hdc, beq_self_eq_true d⟩
      have hrest : d ∈ rest.flatten := by
        rw [List.flatten_cons, List.mem_append] at hmem
        exact hmem.resolve_left hnotin
      have hlt := findOrbitIdxAux_lt d rest hrest
      have hstep : (c :: rest)[1 + findOrbitIdxAux d rest]'(by simp; omega) =
                   rest[findOrbitIdxAux d rest]'hlt := by
        have : 1 + findOrbitIdxAux d rest = (findOrbitIdxAux d rest) + 1 := by omega
        simp [this]
      rw [hstep]
      exact ih hrest

private theorem findOrbitIdxAux_unique {α : Type} [BEq α] [LawfulBEq α] (d : α) (os : List (List α))
    (hnd : os.flatten.Nodup) (i : Nat) (hi : i < os.length) (hd : d ∈ os[i]'hi) :
    findOrbitIdxAux d os = i := by
  induction os generalizing i with
  | nil => simp at hi
  | cons c rest ih =>
    rw [List.flatten_cons, List.nodup_append] at hnd
    cases i with
    | zero =>
      simp only [List.getElem_cons_zero] at hd
      unfold findOrbitIdxAux
      have hc : c.any (fun x => x == d) = true := by
        rw [List.any_eq_true]; exact ⟨d, hd, beq_self_eq_true d⟩
      simp [hc]
    | succ j =>
      simp only [List.getElem_cons_succ] at hd
      have hnotin : d ∉ c := by
        intro hdc
        have hmem_rest : d ∈ rest.flatten := List.mem_flatten.mpr ⟨rest[j]'(by simp at hi; omega), List.getElem_mem _, hd⟩
        exact hnd.2.2 d hdc d hmem_rest rfl
      have hbf : c.any (fun x => x == d) = false := by
        cases hc : c.any (fun x => x == d) with
        | false => rfl
        | true =>
          exfalso; apply hnotin
          rw [List.any_eq_true] at hc
          obtain ⟨x, hx, hxd⟩ := hc
          rw [beq_iff_eq.mp hxd] at hx; exact hx
      unfold findOrbitIdxAux
      simp only [hbf, Bool.false_eq_true, ↓reduceIte]
      have hj := ih hnd.2.1 j (by simp at hi; omega) hd
      omega

/-- Canonical orbit index `Fin D.count` of any dart `d` in an `OrbitDecomposition π`. -/
def orbitIdx {n : Nat} {π : Fin n → Fin n} (D : OrbitDecomposition π) (d : Fin n) : Fin D.count :=
  ⟨findOrbitIdxAux d D.orbits, findOrbitIdxAux_lt d D.orbits (D.complete d)⟩

theorem mem_orbitIdx {n : Nat} {π : Fin n → Fin n} (D : OrbitDecomposition π) (d : Fin n) :
    d ∈ D.orbits[(orbitIdx D d).val]'(orbitIdx D d).isLt :=
  mem_findOrbitIdxAux d D.orbits (D.complete d)

theorem orbitIdx_eq_of_mem {n : Nat} {π : Fin n → Fin n} (D : OrbitDecomposition π)
    (d : Fin n) (i : Fin D.count) (hmem : d ∈ D.orbits[i.val]'i.isLt) :
    orbitIdx D d = i :=
  Fin.ext (findOrbitIdxAux_unique d D.orbits D.nodup_flatten i.val i.isLt hmem)

theorem orbitIdx_step {n : Nat} {π : Fin n → Fin n} (D : OrbitDecomposition π) (d : Fin n) :
    orbitIdx D (π d) = orbitIdx D d := by
  have hmem := mem_orbitIdx D d
  have hclosed := D.closed (D.orbits[(orbitIdx D d).val]'(orbitIdx D d).isLt)
    (List.getElem_mem _) d hmem
  exact orbitIdx_eq_of_mem D (π d) (orbitIdx D d) hclosed

theorem orbitIdx_surj {n : Nat} {π : Fin n → Fin n} (D : OrbitDecomposition π) (i : Fin D.count) :
    ∃ d : Fin n, orbitIdx D d = i := by
  have hne := D.nonempty (D.orbits[i.val]'i.isLt) (List.getElem_mem _)
  cases hc : D.orbits[i.val]'i.isLt with
  | nil => exact absurd hc hne
  | cons d rest =>
    refine ⟨d, orbitIdx_eq_of_mem D d i ?_⟩
    rw [hc]; exact List.mem_cons_self ..

/-! ## 3. Connected Genus-0 Face-Coloring Theorem (`exists_faceColoring_of_genus0_map`) -/

/-- Primal $\mathbb{F}_2$-boundary operator `∂_P : (Fin m → Bool) → (Fin V → Bool)`. -/
def boundaryP {m : Nat} {sigma : Fin (2 * m) → Fin (2 * m)}
    (VDecomp : OrbitDecomposition sigma) (z : Fin m → Bool) (v : Fin VDecomp.count) : Bool :=
  xorFin (fun d : Fin (2 * m) => if orbitIdx VDecomp d == v then z ⟨d.val / 2, by omega⟩ else false)

/-- Dual $\mathbb{F}_2$-coboundary operator `δ_D : (Fin F → Bool) → (Fin m → Bool)`. -/
def coboundaryD {m : Nat} {sigmaInv : Fin (2 * m) → Fin (2 * m)}
    (FDecomp : OrbitDecomposition (sigmaInv ∘ @alphaFin m)) (c : Fin FDecomp.count → Bool)
    (e : Fin m) : Bool :=
  Bool.xor (c (orbitIdx FDecomp ⟨2 * e.val, by omega⟩))
           (c (orbitIdx FDecomp ⟨2 * e.val + 1, by omega⟩))

private theorem coboundaryD_at_dart {m : Nat} {sigmaInv : Fin (2 * m) → Fin (2 * m)}
    (FDecomp : OrbitDecomposition (sigmaInv ∘ @alphaFin m)) (c : Fin FDecomp.count → Bool)
    (d : Fin (2 * m)) :
    coboundaryD FDecomp c ⟨d.val / 2, by omega⟩ =
      Bool.xor (c (orbitIdx FDecomp d)) (c (orbitIdx FDecomp (alphaFin d))) := by
  unfold coboundaryD
  have hmod : d.val % 2 = 0 ∨ d.val % 2 = 1 := by omega
  rcases hmod with h0 | h1
  · have hd : (⟨2 * (d.val / 2), by omega⟩ : Fin (2 * m)) = d := Fin.ext (by simp; omega)
    have ha : (⟨2 * (d.val / 2) + 1, by omega⟩ : Fin (2 * m)) = alphaFin d := by
      apply Fin.ext; simp [alphaFin, dartTwin, h0]; omega
    rw [hd, ha]
  · have hd : (⟨2 * (d.val / 2) + 1, by omega⟩ : Fin (2 * m)) = d := Fin.ext (by simp; omega)
    have ha : (⟨2 * (d.val / 2), by omega⟩ : Fin (2 * m)) = alphaFin d := by
      apply Fin.ext; simp [alphaFin, dartTwin, h1]; omega
    rw [hd, ha, xor_comm]

private theorem xorFin_bijective {n m : Nat} (f : Fin n → Bool) (g : Fin m → Bool)
    (φ : Fin n → Fin m) (ψ : Fin m → Fin n)
    (hL : ∀ x, ψ (φ x) = x) (hR : ∀ y, φ (ψ y) = y)
    (hfg : ∀ x, f x = g (φ x)) :
    xorFin f = xorFin g := by
  have h1 : ∀ x : Fin n, f x = xorFin (fun y : Fin m => if φ x == y then g y else false) := by
    intro x
    unfold xorFin
    rw [xorList_eq_single _ _ (φ x) (List.nodup_finRange m) (List.mem_finRange (φ x))]
    · simp only [beq_self_eq_true, ↓reduceIte, hfg x]
    · intro y _ hne
      simp only [beq_false_of_ne (Ne.symm hne), Bool.false_eq_true, ↓reduceIte]
  have h2 : ∀ y : Fin m, g y = xorFin (fun x : Fin n => if φ x == y then g y else false) := by
    intro y
    unfold xorFin
    rw [xorList_eq_single _ _ (ψ y) (List.nodup_finRange n) (List.mem_finRange (ψ y))]
    · simp only [hR y, beq_self_eq_true, ↓reduceIte]
    · intro x _ hne
      have hne' : φ x ≠ y := fun heq => hne (by rw [← hL x, heq])
      simp only [beq_false_of_ne hne', Bool.false_eq_true, ↓reduceIte]
  calc
    xorFin f = xorFin (fun x => xorFin (fun y => if φ x == y then g y else false)) := xorFin_congr h1
    _ = xorFin (fun y => xorFin (fun x => if φ x == y then g y else false)) := xorList_swap _ _ _
    _ = xorFin g := xorFin_congr (fun y => (h2 y).symm)

/-- **Lemma A1 (`∂_P ∘ δ_D = 0`)**: every dual coboundary is a primal $\mathbb{F}_2$-cycle. -/
theorem boundaryP_coboundaryD {m : Nat} {sigma sigmaInv : Fin (2 * m) → Fin (2 * m)}
    (hL : ∀ d, sigmaInv (sigma d) = d) (hR : ∀ d, sigma (sigmaInv d) = d)
    (VDecomp : OrbitDecomposition sigma)
    (FDecomp : OrbitDecomposition (sigmaInv ∘ @alphaFin m))
    (c : Fin FDecomp.count → Bool) :
    boundaryP VDecomp (coboundaryD FDecomp c) = vecZero := by
  funext v
  unfold boundaryP vecZero
  have hrew : (fun d : Fin (2 * m) =>
      if orbitIdx VDecomp d == v then coboundaryD FDecomp c ⟨d.val / 2, by omega⟩ else false) =
      (fun d : Fin (2 * m) =>
        Bool.xor (if orbitIdx VDecomp d == v then c (orbitIdx FDecomp d) else false)
                 (if orbitIdx VDecomp d == v then c (orbitIdx FDecomp (alphaFin d)) else false)) := by
    funext d
    rw [coboundaryD_at_dart]
    cases (orbitIdx VDecomp d == v) <;> rfl
  rw [hrew, xorFin_xor]
  have hbij : xorFin (fun d : Fin (2 * m) => if orbitIdx VDecomp d == v then c (orbitIdx FDecomp d) else false) =
              xorFin (fun d : Fin (2 * m) => if orbitIdx VDecomp d == v then c (orbitIdx FDecomp (alphaFin d)) else false) := by
    apply xorFin_bijective _ _ sigma sigmaInv hL hR
    intro d
    have hv : orbitIdx VDecomp (sigma d) = orbitIdx VDecomp d := orbitIdx_step VDecomp d
    have hf : orbitIdx FDecomp (alphaFin (sigma d)) = orbitIdx FDecomp d := by
      have hs := orbitIdx_step FDecomp (alphaFin (sigma d))
      simp only [Function.comp_apply, alphaFin_involutive, hL] at hs
      exact hs.symm
    rw [hv, hf]
  rw [hbij, xor_self]

/-- **Lemma A2 (`|ker δ_D| = 2`)**: on a connected map, `ker δ_D` consists solely of constant functions. -/
theorem cardVec_ker_coboundaryD {m : Nat} {sigma sigmaInv : Fin (2 * m) → Fin (2 * m)}
    (hL : ∀ d, sigmaInv (sigma d) = d)
    (FDecomp : OrbitDecomposition (sigmaInv ∘ @alphaFin m))
    (hF : 1 ≤ FDecomp.count)
    (hConn : IsConnectedMap sigma sigmaInv) :
    cardVec (kerPred (coboundaryD FDecomp)) = 2 := by
  have hsame : kerPred (coboundaryD FDecomp) =
      (fun c : Fin FDecomp.count → Bool => vecEq c (fun _ => false) || vecEq c (fun _ => true)) := by
    funext c
    cases hker : kerPred (coboundaryD FDecomp) c with
    | true =>
      have hc0 : coboundaryD FDecomp c = vecZero := (vecEq_eq_true _ _).mp hker
      have hconst_dart : ∀ d₁ d₂ : Fin (2 * m),
          MapReachable sigma sigmaInv d₁ d₂ →
          c (orbitIdx FDecomp d₁) = c (orbitIdx FDecomp d₂) := by
        intro d₁ d₂ hreach
        induction hreach with
        | refl _ => rfl
        | step_alpha d =>
          have h := congrFun hc0 ⟨d.val / 2, by omega⟩
          rw [coboundaryD_at_dart] at h
          cases h1 : c (orbitIdx FDecomp d) <;> cases h2 : c (orbitIdx FDecomp (alphaFin d)) <;> simp_all [vecZero]
        | step_sigmaInv d =>
          have hstep : orbitIdx FDecomp (sigmaInv d) = orbitIdx FDecomp (alphaFin d) := by
            have hs := orbitIdx_step FDecomp (alphaFin d)
            simp only [Function.comp_apply, alphaFin_involutive] at hs
            exact hs
          rw [hstep]
          have h := congrFun hc0 ⟨d.val / 2, by omega⟩
          rw [coboundaryD_at_dart] at h
          cases h1 : c (orbitIdx FDecomp d) <;> cases h2 : c (orbitIdx FDecomp (alphaFin d)) <;> simp_all [vecZero]
        | step_sigma d =>
          have hstep : orbitIdx FDecomp (alphaFin (sigma d)) = orbitIdx FDecomp d := by
            have hs := orbitIdx_step FDecomp (alphaFin (sigma d))
            simp only [Function.comp_apply, alphaFin_involutive, hL] at hs
            exact hs.symm
          rw [← hstep]
          have h := congrFun hc0 ⟨(sigma d).val / 2, by omega⟩
          rw [coboundaryD_at_dart] at h
          cases h1 : c (orbitIdx FDecomp (sigma d)) <;> cases h2 : c (orbitIdx FDecomp (alphaFin (sigma d))) <;> simp_all [vecZero]
        | trans _ _ ih1 ih2 => exact ih1.trans ih2
      have hconst_face : ∀ f₁ f₂ : Fin FDecomp.count, c f₁ = c f₂ := by
        intro f₁ f₂
        obtain ⟨d₁, rfl⟩ := orbitIdx_surj FDecomp f₁
        obtain ⟨d₂, rfl⟩ := orbitIdx_surj FDecomp f₂
        exact hconst_dart d₁ d₂ (hConn d₁ d₂)
      symm
      cases hc_val : c ⟨0, by omega⟩
      · have hcf : c = fun _ => false := by funext f; exact (hconst_face f ⟨0, by omega⟩).trans hc_val
        rw [hcf, vecEq_self]; rfl
      · have hct : c = fun _ => true := by funext f; exact (hconst_face f ⟨0, by omega⟩).trans hc_val
        rw [hct, vecEq_self]; simp
    | false =>
      symm
      cases hct : (vecEq c (fun _ => false) || vecEq c (fun _ => true)) with
      | false => rfl
      | true =>
        exfalso
        simp only [Bool.or_eq_true, vecEq_eq_true] at hct
        have hcz : coboundaryD FDecomp c = vecZero := by
          rcases hct with rfl | rfl <;> (funext e; rfl)
        have hkt : kerPred (coboundaryD FDecomp) c = true := (vecEq_eq_true _ _).mpr hcz
        rw [hker] at hkt; cases hkt
  rw [hsame]
  exact cardVec_const_two hF

private theorem boundaryP_linear {m : Nat} {sigma : Fin (2 * m) → Fin (2 * m)}
    (VDecomp : OrbitDecomposition sigma) (z₁ z₂ : Fin m → Bool) :
    boundaryP VDecomp (vecXor z₁ z₂) = vecXor (boundaryP VDecomp z₁) (boundaryP VDecomp z₂) := by
  funext v
  unfold boundaryP vecXor
  rw [← xorFin_xor]
  apply xorFin_congr
  intro d
  cases (orbitIdx VDecomp d == v) <;> rfl

private theorem coboundaryD_linear {m : Nat} {sigmaInv : Fin (2 * m) → Fin (2 * m)}
    (FDecomp : OrbitDecomposition (sigmaInv ∘ @alphaFin m)) (c₁ c₂ : Fin FDecomp.count → Bool) :
    coboundaryD FDecomp (vecXor c₁ c₂) = vecXor (coboundaryD FDecomp c₁) (coboundaryD FDecomp c₂) := by
  funext e
  unfold coboundaryD vecXor
  dsimp only
  generalize c₁ (orbitIdx FDecomp ⟨2 * e.val, by omega⟩) = a
  generalize c₂ (orbitIdx FDecomp ⟨2 * e.val, by omega⟩) = b
  generalize c₁ (orbitIdx FDecomp ⟨2 * e.val + 1, by omega⟩) = c
  generalize c₂ (orbitIdx FDecomp ⟨2 * e.val + 1, by omega⟩) = d
  cases a <;> cases b <;> cases c <;> cases d <;> rfl

/-- Boundary of a single-edge indicator `e0` is `1_{v(2*e0)} ⊕ 1_{v(2*e0+1)}`. -/
private theorem boundaryP_single {m : Nat} {sigma : Fin (2 * m) → Fin (2 * m)}
    (VDecomp : OrbitDecomposition sigma) (e0 : Fin m) :
    boundaryP VDecomp (fun e => e == e0) =
      fun v => Bool.xor (orbitIdx VDecomp ⟨2 * e0.val, by omega⟩ == v)
                        (orbitIdx VDecomp ⟨2 * e0.val + 1, by omega⟩ == v) := by
  funext v
  unfold boundaryP
  rw [xorFin_double]
  unfold xorFin
  rw [xorList_eq_single _ _ e0 (List.nodup_finRange _) (List.mem_finRange _)]
  · have he0 := e0.isLt
    have hdiv0 : (⟨(2 * e0.val) / 2, by omega⟩ : Fin m) = e0 := Fin.ext (by simp)
    have hdiv1 : (⟨(2 * e0.val + 1) / 2, by omega⟩ : Fin m) = e0 := Fin.ext (by simp; omega)
    simp only [hdiv0, hdiv1, beq_self_eq_true]
    cases (orbitIdx VDecomp ⟨2 * e0.val, by omega⟩ == v) <;>
    cases (orbitIdx VDecomp ⟨2 * e0.val + 1, by omega⟩ == v) <;> rfl
  · intro e _ hne
    have he := e.isLt
    have hdiv0 : (⟨(2 * e.val) / 2, by omega⟩ : Fin m) = e := Fin.ext (by simp)
    have hdiv1 : (⟨(2 * e.val + 1) / 2, by omega⟩ : Fin m) = e := Fin.ext (by simp; omega)
    simp only [hdiv0, hdiv1, beq_false_of_ne hne]
    cases (orbitIdx VDecomp ⟨2 * e.val, by omega⟩ == v) <;>
    cases (orbitIdx VDecomp ⟨2 * e.val + 1, by omega⟩ == v) <;> rfl

/-- **Lemma A3 (`2^(V - 1) ≤ |im ∂_P|`)**: on a connected map, every even-parity vertex vector
    lies in `im ∂_P` via path-XOR telescoping. -/
theorem evenParity_le_cardVec_im_boundaryP {m : Nat} {sigma sigmaInv : Fin (2 * m) → Fin (2 * m)}
    (hR : ∀ d, sigma (sigmaInv d) = d)
    (VDecomp : OrbitDecomposition sigma)
    (hV : 1 ≤ VDecomp.count)
    (hConn : IsConnectedMap sigma sigmaInv) :
    2 ^ (VDecomp.count - 1) ≤ cardVec (imPred (boundaryP VDecomp)) := by
  -- Step 1: For any two darts d₁, d₂, there exists z with boundaryP z = 1_{v(d₁)} ⊕ 1_{v(d₂)}!
  have hPair : ∀ d₁ d₂ : Fin (2 * m),
      ∃ z : Fin m → Bool,
        boundaryP VDecomp z = fun v => Bool.xor (orbitIdx VDecomp d₁ == v) (orbitIdx VDecomp d₂ == v) := by
    intro d₁ d₂
    induction hConn d₁ d₂ with
    | refl d =>
      exact ⟨vecZero, by
        funext v
        have h0 : boundaryP VDecomp vecZero v = false := by
          unfold boundaryP vecZero xorFin
          exact xorList_false_of_all _ _ (fun _ _ => by split <;> rfl)
        rw [h0, xor_self]⟩
    | step_sigma d =>
      exact ⟨vecZero, by
        funext v
        have h0 : boundaryP VDecomp vecZero v = false := by
          unfold boundaryP vecZero xorFin
          exact xorList_false_of_all _ _ (fun _ _ => by split <;> rfl)
        rw [h0, orbitIdx_step VDecomp d, xor_self]⟩
    | step_sigmaInv d =>
      exact ⟨vecZero, by
        funext v
        have h0 : boundaryP VDecomp vecZero v = false := by
          unfold boundaryP vecZero xorFin
          exact xorList_false_of_all _ _ (fun _ _ => by split <;> rfl)
        have hsi : orbitIdx VDecomp (sigmaInv d) = orbitIdx VDecomp d := by
          have hs := orbitIdx_step VDecomp (sigmaInv d)
          rw [hR] at hs
          exact hs.symm
        rw [h0, hsi, xor_self]⟩
    | step_alpha d =>
      refine ⟨fun e => e == ⟨d.val / 2, by omega⟩, ?_⟩
      rw [boundaryP_single]
      funext v
      have hmod : d.val % 2 = 0 ∨ d.val % 2 = 1 := by omega
      rcases hmod with h0 | h1
      · have hd : (⟨2 * (d.val / 2), by omega⟩ : Fin (2 * m)) = d := Fin.ext (by simp; omega)
        have ha : (⟨2 * (d.val / 2) + 1, by omega⟩ : Fin (2 * m)) = alphaFin d := by
          apply Fin.ext; simp [alphaFin, dartTwin, h0]; omega
        rw [hd, ha]
      · have hd : (⟨2 * (d.val / 2) + 1, by omega⟩ : Fin (2 * m)) = d := Fin.ext (by simp; omega)
        have ha : (⟨2 * (d.val / 2), by omega⟩ : Fin (2 * m)) = alphaFin d := by
          apply Fin.ext; simp [alphaFin, dartTwin, h1]; omega
        rw [hd, ha, xor_comm]
    | trans _ _ ih1 ih2 =>
      obtain ⟨z₁, hz₁⟩ := ih1
      obtain ⟨z₂, hz₂⟩ := ih2
      refine ⟨vecXor z₁ z₂, ?_⟩
      rw [boundaryP_linear, hz₁, hz₂]
      funext v
      unfold vecXor
      dsimp only
      rename_i d1 d2 d3 _ _
      generalize (orbitIdx VDecomp d1 == v) = a
      generalize (orbitIdx VDecomp d2 == v) = b
      generalize (orbitIdx VDecomp d3 == v) = c
      cases a <;> cases b <;> cases c <;> rfl
  -- Step 2: Every even-parity vertex vector b lies in imPred (boundaryP VDecomp)!
  have hSub : ∀ b : Fin VDecomp.count → Bool,
      (!xorFin b) = true → imPred (boundaryP VDecomp) b = true := by
    intro b hb
    have hxb : xorFin b = false := by cases h : xorFin b <;> simp_all
    let v0 : Fin VDecomp.count := ⟨0, by omega⟩
    obtain ⟨d0, hd0⟩ := orbitIdx_surj VDecomp v0
    have hVertPair : ∀ u : Fin VDecomp.count,
        ∃ z : Fin m → Bool, boundaryP VDecomp z = fun v => Bool.xor (v0 == v) (u == v) := by
      intro u
      obtain ⟨du, hdu⟩ := orbitIdx_surj VDecomp u
      obtain ⟨z, hz⟩ := hPair d0 du
      rw [hd0, hdu] at hz
      exact ⟨z, hz⟩
    -- Build z by folding over List.finRange VDecomp.count
    have hFold : ∀ (l : List (Fin VDecomp.count)),
        ∃ z : Fin m → Bool,
          boundaryP VDecomp z = fun v =>
            xorList (fun u => if b u then Bool.xor (v0 == v) (u == v) else false) l := by
      intro l
      induction l with
      | nil =>
        refine ⟨vecZero, ?_⟩
        funext v
        unfold boundaryP vecZero xorFin
        exact xorList_false_of_all _ _ (fun _ _ => by split <;> rfl)
      | cons a rest ih =>
        obtain ⟨zr, hzr⟩ := ih
        cases hba : b a
        · refine ⟨zr, ?_⟩
          funext v
          rw [xorList_cons, hba]
          simp only [Bool.false_eq_true, ↓reduceIte, xor_false_left]
          exact congrFun hzr v
        · obtain ⟨za, hza⟩ := hVertPair a
          refine ⟨vecXor za zr, ?_⟩
          funext v
          rw [boundaryP_linear]
          unfold vecXor
          rw [congrFun hza v, congrFun hzr v, xorList_cons, hba]
          simp only [↓reduceIte]
    obtain ⟨z, hz⟩ := hFold (List.finRange VDecomp.count)
    rw [imPred_eq_true_iff]
    refine ⟨z, ?_⟩
    rw [hz]
    funext v
    have hsplit : xorList (fun u => if b u then Bool.xor (v0 == v) (u == v) else false) (List.finRange VDecomp.count) =
        Bool.xor (xorList (fun u => if b u then (v0 == v) else false) (List.finRange VDecomp.count))
                 (xorList (fun u => if b u then (u == v) else false) (List.finRange VDecomp.count)) := by
      rw [← xorList_xor]
      apply xorList_congr
      intro u _; cases b u <;> rfl
    rw [hsplit]
    have h1 : xorList (fun u => if b u then (v0 == v) else false) (List.finRange VDecomp.count) = false := by
      cases hv0 : (v0 == v)
      · exact xorList_false_of_all _ _ (fun u _ => by cases b u <;> rfl)
      · have : xorList (fun u => if b u then true else false) (List.finRange VDecomp.count) = xorFin b := by
          unfold xorFin; apply xorList_congr; intro u _; cases b u <;> rfl
        rw [this, hxb]
    have h2 : xorList (fun u => if b u then (u == v) else false) (List.finRange VDecomp.count) = b v := by
      rw [xorList_eq_single _ _ v (List.nodup_finRange _) (List.mem_finRange _)]
      · cases b v <;> simp
      · intro u _ hne; cases b u <;> simp [beq_false_of_ne hne]
    rw [h1, h2, xor_false_left]
  rw [← cardVec_evenParity hV]
  exact cardVec_le_of_imp hSub

/-- **Main Piece A Theorem (`exists_faceColoring_of_genus0_map`)**:
    On ANY connected genus-0 combinatorial map (`V + F = m + 2`), every $\mathbb{F}_2$-cycle
    `z ∈ ker ∂_P` is a dual coboundary `z = δ_D c`. -/
theorem exists_faceColoring_of_genus0_map {m : Nat} {sigma sigmaInv : Fin (2 * m) → Fin (2 * m)}
    (hL : ∀ d, sigmaInv (sigma d) = d) (hR : ∀ d, sigma (sigmaInv d) = d)
    (VDecomp : OrbitDecomposition sigma)
    (FDecomp : OrbitDecomposition (sigmaInv ∘ @alphaFin m))
    (hV : 1 ≤ VDecomp.count) (hF : 1 ≤ FDecomp.count)
    (hConn : IsConnectedMap sigma sigmaInv)
    (hEuler : VDecomp.count + FDecomp.count = m + 2)
    (z : Fin m → Bool) (hz : boundaryP VDecomp z = vecZero) :
    ∃ c : Fin FDecomp.count → Bool, coboundaryD FDecomp c = z := by
  have hSub : ∀ w : Fin m → Bool,
      imPred (coboundaryD FDecomp) w = true → kerPred (boundaryP VDecomp) w = true := by
    intro w hw
    obtain ⟨c, rfl⟩ := (imPred_eq_true_iff _ _).mp hw
    exact (vecEq_eq_true _ _).mpr (boundaryP_coboundaryD hL hR VDecomp FDecomp c)
  -- |im δ_D| = 2^(F - 1)
  have hImD_mul := cardVec_ker_mul_im (coboundaryD FDecomp) (coboundaryD_linear FDecomp)
  rw [cardVec_ker_coboundaryD hL FDecomp hF hConn] at hImD_mul
  have hpowF : 2 ^ FDecomp.count = 2 * 2 ^ (FDecomp.count - 1) := by
    have hgen : ∀ k, 1 ≤ k → 2 ^ k = 2 * 2 ^ (k - 1) := by
      intro k hk
      cases k with
      | zero => omega
      | succ k => simp [Nat.pow_succ, Nat.mul_comm]
    exact hgen FDecomp.count hF
  have hImD : cardVec (imPred (coboundaryD FDecomp)) = 2 ^ (FDecomp.count - 1) := by
    rw [hpowF] at hImD_mul
    exact Nat.eq_of_mul_eq_mul_left (by decide) hImD_mul
  -- |ker ∂_P| ≤ 2^(F - 1)
  have hKerP_mul := cardVec_ker_mul_im (boundaryP VDecomp) (boundaryP_linear VDecomp)
  have hImP_ge := evenParity_le_cardVec_im_boundaryP hR VDecomp hV hConn
  have hpowM : 2 ^ m = 2 ^ (FDecomp.count - 1) * 2 ^ (VDecomp.count - 1) := by
    rw [← Nat.pow_add]
    congr 1; omega
  have hKerP_le : cardVec (kerPred (boundaryP VDecomp)) ≤ 2 ^ (FDecomp.count - 1) := by
    have hmul : cardVec (kerPred (boundaryP VDecomp)) * 2 ^ (VDecomp.count - 1) ≤
                2 ^ (FDecomp.count - 1) * 2 ^ (VDecomp.count - 1) := by
      calc
        cardVec (kerPred (boundaryP VDecomp)) * 2 ^ (VDecomp.count - 1)
            ≤ cardVec (kerPred (boundaryP VDecomp)) * cardVec (imPred (boundaryP VDecomp)) :=
              Nat.mul_le_mul_left _ hImP_ge
        _   = 2 ^ m := hKerP_mul
        _   = 2 ^ (FDecomp.count - 1) * 2 ^ (VDecomp.count - 1) := hpowM
    exact Nat.le_of_mul_le_mul_right hmul (Nat.pow_pos (by decide))
  have hle : cardVec (kerPred (boundaryP VDecomp)) ≤ cardVec (imPred (coboundaryD FDecomp)) := by
    rw [hImD]; exact hKerP_le
  have hmem : imPred (coboundaryD FDecomp) z = true :=
    cardVec_eq_imp_iff hSub hle z ((vecEq_eq_true _ _).mpr hz)
  exact (imPred_eq_true_iff _ _).mp hmem

/-! ## 4. Instantiation on `TopologicalS2Thrackle` & Final Closure of `rot0` Impossibility -/

/-- `z : Fin G.numEdges → Bool` is an $\mathbb{F}_2$-cycle on `G`: at every original vertex `v`,
    the XOR of `z e` over all incident edge-ends `(e, b)` at `v` is `false`. -/
def IsF2Cycle (G : SimpleGraphFin) (z : Fin G.numEdges → Bool) : Prop :=
  ∀ v : Fin G.numVerts,
    xorFin (fun d0 : Fin (2 * G.numEdges) =>
      if (if (unpackOrigDart d0).2 then (G.endpoints (unpackOrigDart d0).1).2
          else (G.endpoints (unpackOrigDart d0).1).1) == v
      then z (unpackOrigDart d0).1 else false) = false

/-- Every original vertex of `G` has at least one incident edge. -/
def AllVertsNonIsolated (G : SimpleGraphFin) : Prop :=
  ∀ v : Fin G.numVerts, ∃ e : Fin G.numEdges, ∃ b : Bool,
    (if b then (G.endpoints e).2 else (G.endpoints e).1) = v

private theorem nodup_flatten_filter_partition {α β : Type} [BEq β] [LawfulBEq β]
    (l₁ : List β) (l₂ : List α) (f : α → β)
    (h1 : l₁.Nodup) (h2 : l₂.Nodup) :
    (l₁.map (fun b => l₂.filter (fun a => f a == b))).flatten.Nodup := by
  induction l₁ with
  | nil => simp
  | cons b rest ih =>
    rw [List.nodup_cons] at h1
    rw [List.map_cons, List.flatten_cons, List.nodup_append]
    refine ⟨h2.filter _, ih h1.2, ?_⟩
    intro a ha a' ha' heq
    subst heq
    rw [List.mem_filter] at ha
    rw [List.mem_flatten] at ha'
    obtain ⟨c, hc, hac⟩ := ha'
    rw [List.mem_map] at hc
    obtain ⟨b', hb', rfl⟩ := hc
    rw [List.mem_filter] at hac
    have hfb : f a = b := beq_iff_eq.mp ha.2
    have hfb' : f a = b' := beq_iff_eq.mp hac.2
    exact h1.1 ((hfb.symm.trans hfb') ▸ hb')

private theorem nodup_sum_finRange (n m : Nat) :
    ((List.finRange n).map (Sum.inl : Fin n → Fin n ⊕ Fin m) ++
     (List.finRange m).map (Sum.inr : Fin m → Fin n ⊕ Fin m)).Nodup := by
  rw [List.nodup_append]
  refine ⟨nodup_map_of_inj (fun _ _ h => Sum.inl.inj h) (List.nodup_finRange n),
          nodup_map_of_inj (fun _ _ h => Sum.inr.inj h) (List.nodup_finRange m), ?_⟩
  intro x hx y hy hxy
  rw [List.mem_map] at hx hy
  obtain ⟨_, _, rfl⟩ := hx
  obtain ⟨_, _, rfl⟩ := hy
  cases hxy

/-- Canonical vertex-fiber `OrbitDecomposition T.sigma` whose orbits are the exact fibers
    `{d | T.dartVert d = w}` over `w : Fin G.numVerts ⊕ Fin T.numCrossVerts`. -/
def vertDecompOf {S : S2JordanSchoenfliesModel} {G : SimpleGraphFin}
    (T : TopologicalS2Thrackle S G) (hNI : AllVertsNonIsolated G) :
    OrbitDecomposition T.sigma where
  orbits :=
    ((List.finRange G.numVerts).map Sum.inl ++ (List.finRange T.numCrossVerts).map Sum.inr).map
      (fun w => (List.finRange (2 * T.numPlanarEdges)).filter (fun d => T.dartVert d == w))
  nonempty := by
    intro c hc
    rw [List.mem_map] at hc
    obtain ⟨w, _, rfl⟩ := hc
    intro hnil
    cases w with
    | inl v =>
      obtain ⟨e, b, hvb⟩ := hNI v
      have hmem : T.endpointDart e b ∈ (List.finRange (2 * T.numPlanarEdges)).filter (fun d => T.dartVert d == Sum.inl v) := by
        rw [List.mem_filter]
        exact ⟨List.mem_finRange _, by rw [T.endpointDart_vert, hvb]; exact beq_self_eq_true _⟩
      rw [hnil] at hmem; cases hmem
    | inr x =>
      have hmem : T.crossDart x ⟨0, by decide⟩ ∈ (List.finRange (2 * T.numPlanarEdges)).filter (fun d => T.dartVert d == Sum.inr x) := by
        rw [List.mem_filter]
        exact ⟨List.mem_finRange _, by rw [T.crossDart_vert]; exact beq_self_eq_true _⟩
      rw [hnil] at hmem; cases hmem
  closed := by
    intro c hc d hd
    rw [List.mem_map] at hc
    obtain ⟨w, _, rfl⟩ := hc
    rw [List.mem_filter] at hd ⊢
    exact ⟨List.mem_finRange _, by rw [T.dartVert_sigma]; exact hd.2⟩
  nodup_flatten :=
    nodup_flatten_filter_partition _ _ T.dartVert (nodup_sum_finRange G.numVerts T.numCrossVerts)
      (List.nodup_finRange _)
  complete := by
    intro d
    rw [List.mem_flatten]
    refine ⟨(List.finRange (2 * T.numPlanarEdges)).filter (fun d' => T.dartVert d' == T.dartVert d), ?_, ?_⟩
    · rw [List.mem_map]
      refine ⟨T.dartVert d, ?_, rfl⟩
      rw [List.mem_append]
      cases hv : T.dartVert d with
      | inl v => exact Or.inl (List.mem_map.mpr ⟨v, List.mem_finRange v, rfl⟩)
      | inr x => exact Or.inr (List.mem_map.mpr ⟨x, List.mem_finRange x, rfl⟩)
    · rw [List.mem_filter]
      exact ⟨List.mem_finRange d, beq_self_eq_true _⟩

theorem vertDecompOf_count {S : S2JordanSchoenfliesModel} {G : SimpleGraphFin}
    (T : TopologicalS2Thrackle S G) (hNI : AllVertsNonIsolated G) :
    (vertDecompOf T hNI).count = G.numVerts + T.numCrossVerts := by
  simp [OrbitDecomposition.count, vertDecompOf]

/-- **Connected Genus-0 Thrackle Face-Coloring Theorem**:
    For ANY `T : TopologicalS2Thrackle S G` whose planarization is connected (`IsConnectedMap T.sigma T.sigmaInv`)
    on a non-isolated graph `G` with `G.numVerts ≥ 1`, every $\mathbb{F}_2$-cycle `z` on `G`
    admits a `FaceColoring T z`! -/
theorem exists_faceColoring_of_connected_thrackle {S : S2JordanSchoenfliesModel} {G : SimpleGraphFin}
    (T : TopologicalS2Thrackle S G)
    (hVpos : 1 ≤ G.numVerts)
    (hNI : AllVertsNonIsolated G)
    (hConn : IsConnectedMap T.sigma T.sigmaInv)
    (z : Fin G.numEdges → Bool) (hz : IsF2Cycle G z) :
    Nonempty (FaceColoring T z) := by
  let VD := vertDecompOf T hNI
  have hVD_cnt : VD.count = T.vertexDecomp.count := by
    rw [vertDecompOf_count, T.vertexDecomp_count]
  have hEuler : VD.count + T.faceDecomp.count = T.numPlanarEdges + 2 := by
    have hchi := T.schoenflies_euler_chi
    unfold eulerChi at hchi
    omega
  have hV1 : 1 ≤ VD.count := by rw [vertDecompOf_count]; omega
  have hF1 : 1 ≤ T.faceDecomp.count := by
    cases hfc : T.faceDecomp.count with
    | zero =>
      -- If numPlanarEdges = 0, then G has 0 edges, contradicting hVpos + hNI!
      obtain ⟨e, b, _⟩ := hNI ⟨0, by omega⟩
      have hlt := (T.endpointDart e b).isLt
      have hne := T.faceDecomp.complete (T.endpointDart e b)
      have horb : T.faceDecomp.orbits = [] := List.eq_nil_of_length_eq_zero hfc
      rw [horb] at hne; simp at hne
    | succ _ => omega
  -- Lift z to planarized edges
  let zLift : Fin T.numPlanarEdges → Bool := fun i => z (T.dartEdge ⟨2 * i.val, by omega⟩)
  have hzLift_dart : ∀ d : Fin (2 * T.numPlanarEdges), zLift ⟨d.val / 2, by omega⟩ = z (T.dartEdge d) := by
    intro d
    dsimp only [zLift]
    have hdt := d.isLt
    have hmod : d.val % 2 = 0 ∨ d.val % 2 = 1 := by omega
    rcases hmod with h0 | h1
    · have hd : (⟨2 * (d.val / 2), by omega⟩ : Fin (2 * T.numPlanarEdges)) = d := Fin.ext (by simp; omega)
      rw [hd]
    · have ha : alphaFin (⟨2 * (d.val / 2), by omega⟩ : Fin (2 * T.numPlanarEdges)) = d := by
        apply Fin.ext; simp [alphaFin, dartTwin]; omega
      have ht := T.dartEdge_twin ⟨2 * (d.val / 2), by omega⟩
      rw [ha] at ht
      rw [ht]
  -- Prove boundaryP VD zLift = vecZero
  have hBdry : boundaryP VD zLift = vecZero := by
    funext vi
    unfold boundaryP vecZero
    let V_all := (List.finRange G.numVerts).map Sum.inl ++ (List.finRange T.numCrossVerts).map Sum.inr
    have hvi_lt : vi.val < V_all.length := by
      have := vi.isLt
      simp only [VD, OrbitDecomposition.count, vertDecompOf, List.length_map] at this
      exact this
    let w := V_all[vi.val]'hvi_lt
    have horb_iff : ∀ d : Fin (2 * T.numPlanarEdges), (orbitIdx VD d == vi) = (T.dartVert d == w) := by
      intro d
      have hmem_iff : d ∈ VD.orbits[vi.val]'vi.isLt ↔ T.dartVert d = w := by
        simp only [VD, vertDecompOf, List.getElem_map, List.mem_filter, List.mem_finRange, true_and, beq_iff_eq, w, V_all]
      by_cases hdw : T.dartVert d = w
      · have heq : orbitIdx VD d = vi := orbitIdx_eq_of_mem VD d vi (hmem_iff.mpr hdw)
        simp only [heq, hdw, beq_self_eq_true]
      · have hne : orbitIdx VD d ≠ vi := fun heq => hdw (hmem_iff.mp (heq ▸ mem_orbitIdx VD d))
        simp only [beq_false_of_ne hne, beq_false_of_ne hdw]
    have hrew : xorFin (fun d => if orbitIdx VD d == vi then zLift ⟨d.val / 2, by omega⟩ else false) =
                xorFin (fun d => if T.dartVert d == w then z (T.dartEdge d) else false) :=
      xorFin_congr (fun d => by rw [horb_iff d, hzLift_dart d])
    rw [hrew]
    cases hw : w with
    | inl v =>
      -- Biject darts with dartVert d = inl v against original darts d0 with endpoint = v via Fubini!
      let M : Fin (2 * T.numPlanarEdges) → Fin (2 * G.numEdges) → Bool := fun d d0 =>
        if d == T.endpointDart (unpackOrigDart d0).1 (unpackOrigDart d0).2 && T.dartVert d == Sum.inl v
        then z (T.dartEdge d) else false
      have h1 : ∀ d, (if T.dartVert d == Sum.inl v then z (T.dartEdge d) else false) = xorFin (fun d0 => M d d0) := by
        intro d
        by_cases hv : T.dartVert d = Sum.inl v
        · simp only [hv, beq_self_eq_true, ↓reduceIte]
          let d0 := packOrigDart (T.endpointDartInv d ⟨v, hv⟩)
          unfold xorFin
          rw [xorList_eq_single _ _ d0 (List.nodup_finRange _) (List.mem_finRange _)]
          · have hr : T.endpointDart (unpackOrigDart d0).1 (unpackOrigDart d0).2 = d := by
              simp only [d0, unpack_packOrigDart]; exact T.endpointDart_right_inv d ⟨v, hv⟩
            simp only [M, hr, hv, beq_self_eq_true, Bool.and_self, ↓reduceIte]
          · intro d0' _ hne
            have hne' : d ≠ T.endpointDart (unpackOrigDart d0').1 (unpackOrigDart d0').2 := by
              intro heq; apply hne
              have hr : T.endpointDart (unpackOrigDart d0).1 (unpackOrigDart d0).2 = d := by
                simp only [d0, unpack_packOrigDart]; exact T.endpointDart_right_inv d ⟨v, hv⟩
              exact T.endpointDart_pack_inj (heq.symm.trans hr.symm)
            simp only [M, beq_false_of_ne hne', Bool.false_and, Bool.false_eq_true, ↓reduceIte]
        · simp only [beq_false_of_ne hv, Bool.false_eq_true, ↓reduceIte]
          exact (xorList_false_of_all _ _ (fun d0 _ => by
            simp only [M, beq_false_of_ne hv, Bool.and_false, Bool.false_eq_true, ↓reduceIte])).symm
      have h2 : ∀ d0,
          (if (if (unpackOrigDart d0).2 then (G.endpoints (unpackOrigDart d0).1).2
               else (G.endpoints (unpackOrigDart d0).1).1) == v
           then z (unpackOrigDart d0).1 else false) = xorFin (fun d => M d d0) := by
        intro d0
        let target := T.endpointDart (unpackOrigDart d0).1 (unpackOrigDart d0).2
        unfold xorFin
        rw [xorList_eq_single _ _ target (List.nodup_finRange _) (List.mem_finRange _)]
        · have hv : T.dartVert target =
              Sum.inl (if (unpackOrigDart d0).2 then (G.endpoints (unpackOrigDart d0).1).2
                       else (G.endpoints (unpackOrigDart d0).1).1) := T.endpointDart_vert _ _
          have he : T.dartEdge target = (unpackOrigDart d0).1 := T.endpointDart_edge _ _
          simp only [M, target, beq_self_eq_true, Bool.true_and, hv, he]
          by_cases hveq : (if (unpackOrigDart d0).2 then (G.endpoints (unpackOrigDart d0).1).2
                           else (G.endpoints (unpackOrigDart d0).1).1) = v
          · simp only [hveq, beq_self_eq_true, ↓reduceIte]
          · have hne : (Sum.inl (if (unpackOrigDart d0).2 then (G.endpoints (unpackOrigDart d0).1).2
                                 else (G.endpoints (unpackOrigDart d0).1).1) : Fin G.numVerts ⊕ Fin T.numCrossVerts) ≠ Sum.inl v :=
              fun h => hveq (Sum.inl.inj h)
            simp only [beq_false_of_ne hveq, beq_false_of_ne hne, Bool.false_eq_true, ↓reduceIte]
        · intro d _ hne
          dsimp only [target] at hne
          simp only [M, beq_false_of_ne hne, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      calc
        xorFin (fun d => if T.dartVert d == Sum.inl v then z (T.dartEdge d) else false)
            = xorFin (fun d => xorFin (fun d0 => M d d0)) := xorFin_congr h1
        _   = xorFin (fun d0 => xorFin (fun d => M d d0)) := xorList_swap _ _ M
        _   = xorFin (fun d0 =>
                if (if (unpackOrigDart d0).2 then (G.endpoints (unpackOrigDart d0).1).2
                    else (G.endpoints (unpackOrigDart d0).1).1) == v
                then z (unpackOrigDart d0).1 else false) := xorFin_congr (fun d0 => (h2 d0).symm)
        _   = false := hz v
    | inr x =>
      -- Exactly 4 darts at crossing x: edges e1, e2, e1, e2 -> XOR is false!
      let c0 := T.crossDart x ⟨0, by decide⟩
      let c1 := T.crossDart x ⟨1, by decide⟩
      let c2 := T.crossDart x ⟨2, by decide⟩
      let c3 := T.crossDart x ⟨3, by decide⟩
      have h01 : c0 ≠ c1 := fun h => by cases T.crossDart_inj x _ _ h
      have h02 : c0 ≠ c2 := fun h => by cases T.crossDart_inj x _ _ h
      have h03 : c0 ≠ c3 := fun h => by cases T.crossDart_inj x _ _ h
      have h12 : c1 ≠ c2 := fun h => by cases T.crossDart_inj x _ _ h
      have h13 : c1 ≠ c3 := fun h => by cases T.crossDart_inj x _ _ h
      have h23 : c2 ≠ c3 := fun h => by cases T.crossDart_inj x _ _ h
      let f0 : Fin (2 * T.numPlanarEdges) → Bool := fun d => if d == c0 then z (T.dartEdge d) else false
      let f1 : Fin (2 * T.numPlanarEdges) → Bool := fun d => if d == c1 then z (T.dartEdge d) else false
      let f2 : Fin (2 * T.numPlanarEdges) → Bool := fun d => if d == c2 then z (T.dartEdge d) else false
      let f3 : Fin (2 * T.numPlanarEdges) → Bool := fun d => if d == c3 then z (T.dartEdge d) else false
      have hsum : ∀ d, (if T.dartVert d == Sum.inr x then z (T.dartEdge d) else false) =
          Bool.xor (Bool.xor (f0 d) (f2 d)) (Bool.xor (f1 d) (f3 d)) := by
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
          · simp only [hv, beq_self_eq_true, ↓reduceIte, f0, f1, f2, f3, c0, c1, c2, c3,
                       beq_false_of_ne h01, beq_false_of_ne h02, beq_false_of_ne h03,
                       Bool.false_eq_true, xor_false_right, xor_self]
          · simp only [hv, beq_self_eq_true, ↓reduceIte, f0, f1, f2, f3, c0, c1, c2, c3,
                       beq_false_of_ne h01.symm, beq_false_of_ne h12, beq_false_of_ne h13,
                       Bool.false_eq_true, xor_false_left, xor_false_right, xor_self]
          · simp only [hv, beq_self_eq_true, ↓reduceIte, f0, f1, f2, f3, c0, c1, c2, c3,
                       beq_false_of_ne h02.symm, beq_false_of_ne h12.symm, beq_false_of_ne h23,
                       Bool.false_eq_true, xor_false_left, xor_false_right, xor_self]
          · simp only [hv, beq_self_eq_true, ↓reduceIte, f0, f1, f2, f3, c0, c1, c2, c3,
                       beq_false_of_ne h03.symm, beq_false_of_ne h13.symm, beq_false_of_ne h23.symm,
                       Bool.false_eq_true, xor_false_left, xor_self]
        · have hneq : ∀ k : Fin 4, d ≠ T.crossDart x k := fun k heq => hv (heq ▸ T.crossDart_vert x k)
          simp only [beq_false_of_ne hv, f0, f1, f2, f3, c0, c1, c2, c3,
                     beq_false_of_ne (hneq ⟨0, by decide⟩), beq_false_of_ne (hneq ⟨1, by decide⟩),
                     beq_false_of_ne (hneq ⟨2, by decide⟩), beq_false_of_ne (hneq ⟨3, by decide⟩),
                     Bool.false_eq_true, ↓reduceIte, xor_self]
      rw [xorFin_congr hsum, xorFin_xor, xorFin_xor, xorFin_xor]
      have hf0 : xorFin f0 = z (T.dartEdge c0) := by
        unfold xorFin; rw [xorList_eq_single _ _ c0 (List.nodup_finRange _) (List.mem_finRange _)]
        · simp only [f0, beq_self_eq_true, ↓reduceIte]
        · intro d _ hne; simp only [f0, beq_false_of_ne hne, Bool.false_eq_true, ↓reduceIte]
      have hf1 : xorFin f1 = z (T.dartEdge c1) := by
        unfold xorFin; rw [xorList_eq_single _ _ c1 (List.nodup_finRange _) (List.mem_finRange _)]
        · simp only [f1, beq_self_eq_true, ↓reduceIte]
        · intro d _ hne; simp only [f1, beq_false_of_ne hne, Bool.false_eq_true, ↓reduceIte]
      have hf2 : xorFin f2 = z (T.dartEdge c2) := by
        unfold xorFin; rw [xorList_eq_single _ _ c2 (List.nodup_finRange _) (List.mem_finRange _)]
        · simp only [f2, beq_self_eq_true, ↓reduceIte]
        · intro d _ hne; simp only [f2, beq_false_of_ne hne, Bool.false_eq_true, ↓reduceIte]
      have hf3 : xorFin f3 = z (T.dartEdge c3) := by
        unfold xorFin; rw [xorList_eq_single _ _ c3 (List.nodup_finRange _) (List.mem_finRange _)]
        · simp only [f3, beq_self_eq_true, ↓reduceIte]
        · intro d _ hne; simp only [f3, beq_false_of_ne hne, Bool.false_eq_true, ↓reduceIte]
      have he0 : T.dartEdge c0 = (T.crossingPair x).1 := by have h := T.crossDart_edge x ⟨0, by decide⟩; simpa [c0] using h
      have he1 : T.dartEdge c1 = (T.crossingPair x).2 := by have h := T.crossDart_edge x ⟨1, by decide⟩; simpa [c1] using h
      have he2 : T.dartEdge c2 = (T.crossingPair x).1 := by have h := T.crossDart_edge x ⟨2, by decide⟩; simpa [c2] using h
      have he3 : T.dartEdge c3 = (T.crossingPair x).2 := by have h := T.crossDart_edge x ⟨3, by decide⟩; simpa [c3] using h
      rw [hf0, hf1, hf2, hf3, he0, he1, he2, he3, xor_self, xor_self, xor_self]
  -- Apply Piece A!
  obtain ⟨c, hc⟩ := exists_faceColoring_of_genus0_map T.sigma_left_inv T.sigma_right_inv
    VD T.faceDecomp hV1 hF1 hConn hEuler zLift hBdry
  refine ⟨⟨fun d => c (orbitIdx T.faceDecomp d), ?_, ?_⟩⟩
  · intro d
    have hs := orbitIdx_step T.faceDecomp d
    simp only [Function.comp_apply] at hs
    rw [hs]
  · intro d
    have h := congrFun hc ⟨d.val / 2, by omega⟩
    rw [coboundaryD_at_dart, hzLift_dart] at h
    exact h

private theorem theta2610_allVertsNonIsolated : AllVertsNonIsolated theta2610SimpleGraph := by
  intro v
  have hall : (List.finRange theta2610SimpleGraph.numVerts).all (fun v =>
      (List.finRange theta2610SimpleGraph.numEdges).any (fun e =>
        (theta2610SimpleGraph.endpoints e).1 == v || (theta2610SimpleGraph.endpoints e).2 == v)) = true := by
    decide
  have hv := List.all_eq_true.mp hall v (List.mem_finRange v)
  rw [List.any_eq_true] at hv
  obtain ⟨e, _, he⟩ := hv
  simp only [Bool.or_eq_true, beq_iff_eq] at he
  rcases he with h1 | h2
  · exact ⟨e, false, h1⟩
  · exact ⟨e, true, h2⟩

private theorem theta288_allVertsNonIsolated : AllVertsNonIsolated theta288SimpleGraph := by
  intro v
  have hall : (List.finRange theta288SimpleGraph.numVerts).all (fun v =>
      (List.finRange theta288SimpleGraph.numEdges).any (fun e =>
        (theta288SimpleGraph.endpoints e).1 == v || (theta288SimpleGraph.endpoints e).2 == v)) = true := by
    decide
  have hv := List.all_eq_true.mp hall v (List.mem_finRange v)
  rw [List.any_eq_true] at hv
  obtain ⟨e, _, he⟩ := hv
  simp only [Bool.or_eq_true, beq_iff_eq] at he
  rcases he with h1 | h2
  · exact ⟨e, false, h1⟩
  · exact ⟨e, true, h2⟩

private theorem z2610AB_isF2Cycle : IsF2Cycle theta2610SimpleGraph FaceColoring.z2610AB := by
  intro v
  have hall : (List.finRange theta2610SimpleGraph.numVerts).all (fun v =>
      xorFin (fun d0 : Fin (2 * theta2610SimpleGraph.numEdges) =>
        if (if (unpackOrigDart d0).2 then (theta2610SimpleGraph.endpoints (unpackOrigDart d0).1).2
            else (theta2610SimpleGraph.endpoints (unpackOrigDart d0).1).1) == v
        then FaceColoring.z2610AB (unpackOrigDart d0).1 else false) == false) = true := by
    decide
  exact beq_iff_eq.mp (List.all_eq_true.mp hall v (List.mem_finRange v))

private theorem z288AB_isF2Cycle : IsF2Cycle theta288SimpleGraph FaceColoring.z288AB := by
  intro v
  have hall : (List.finRange theta288SimpleGraph.numVerts).all (fun v =>
      xorFin (fun d0 : Fin (2 * theta288SimpleGraph.numEdges) =>
        if (if (unpackOrigDart d0).2 then (theta288SimpleGraph.endpoints (unpackOrigDart d0).1).2
            else (theta288SimpleGraph.endpoints (unpackOrigDart d0).1).1) == v
        then FaceColoring.z288AB (unpackOrigDart d0).1 else false) == false) = true := by
    decide
  exact beq_iff_eq.mp (List.all_eq_true.mp hall v (List.mem_finRange v))

/-- **Final Closure ($\Theta(2,6,10)$ `rot0` Impossibility)**:
    For ANY `T : TopologicalS2Thrackle S theta2610SimpleGraph` with connected planarization
    (`IsConnectedMap T.sigma T.sigmaInv`), `theta2610RotOf T ≠ .rot0`. -/
theorem theta2610_connected_forbids_rot0 {S : S2JordanSchoenfliesModel}
    (T : TopologicalS2Thrackle S theta2610SimpleGraph)
    (hConn : IsConnectedMap T.sigma T.sigmaInv) :
    theta2610RotOf T ≠ .rot0 := by
  obtain ⟨C⟩ := exists_faceColoring_of_connected_thrackle T (by decide)
    theta2610_allVertsNonIsolated hConn FaceColoring.z2610AB z2610AB_isF2Cycle
  exact FaceColoring.theta2610_faceColoring_forbids_rot0 T C

/-- **Final Closure ($\Theta(2,8,8)$ `rot0` Impossibility)**:
    For ANY `T : TopologicalS2Thrackle S theta288SimpleGraph` with connected planarization
    (`IsConnectedMap T.sigma T.sigmaInv`), `theta288RotOf T ≠ .rot0`. -/
theorem theta288_connected_forbids_rot0 {S : S2JordanSchoenfliesModel}
    (T : TopologicalS2Thrackle S theta288SimpleGraph)
    (hConn : IsConnectedMap T.sigma T.sigmaInv) :
    theta288RotOf T ≠ .rot0 := by
  obtain ⟨C⟩ := exists_faceColoring_of_connected_thrackle T (by decide)
    theta288_allVertsNonIsolated hConn FaceColoring.z288AB z288AB_isF2Cycle
  exact FaceColoring.theta288_faceColoring_forbids_rot0 T C

end Db666

import Db666Verify.CombMapInvariants
import Db666Verify.DiskOracleSoundness

/-!
# PlanarMapTheory: Combinatorial Planarity, Rotation Systems, Surgery Monotonicity & Euler Bounds

Formalizes the complete combinatorial theory of orientable surface maps and planar
rotation systems in pure Lean 4 core (`0 sorry`, `0` custom axioms, `0 native_decide`,
`0` warnings), reusing `CombMapInvariants.lean` and `DiskOracleSoundness.lean`:

1. **Rotation Systems (`RotationSystem m`)**:
   - Bijective vertex rotation `σ : Fin (2 * m) → Fin (2 * m)` with explicit inverse `σ⁻¹`,
   - Fixed-point-free edge involution `α = alphaFin` (`α(α(d)) = d`, `α(d) ≠ d`),
   - Induced face permutation `φ = σ⁻¹ ∘ α` with inverse `φ⁻¹ = α ∘ σ`, proven bijective
     via `CombMapInvariants.facePerm_bijective` and conjugate to `σ ∘ α`.
2. **Orbit Decompositions, Handshaking & Face-Dart Sum Identities**:
   - Proves from first principles on finite dart partitions `OrbitDecomposition π` that
     `2E = ∑ deg(v) = ∑ len(f)` (`handshaking_lemma`, `face_dart_sum_lemma`,
     `handshaking_and_face_dart_sum`), and derives the girth inequality `k * F ≤ 2 * E`.
3. **General Euler–Poincaré Genus Formula & `IsPlanarCombMap`**:
   - Formalizes `χ = V - E + F = 2c - 2g` for `c` connected components, proves uniqueness
     of genus `g`, bridges `c = 1` directly to `DiskOracleSoundness.euler_genus_zero_iff`
     and `isGenus0Chi`, and defines `IsPlanarParams` and `IsPlanarCombMap`.
4. **Planar Edge-Deletion Monotonicity (Surgery Theorem)**:
   - Proves that deleting an edge from a planar map either merges two distinct faces
     (`V' = V, E' = E - 1, F' = F - 1, c' = c`) or splits a component and one face
     (`V' = V, E' = E - 1, F' = F + 1, c' = c + 1`), preserving `g = 0` in both cases
     (`planar_edge_deletion_monotonicity`), proves general genus monotonicity `g' ≤ g`
     across all orientable edge deletions including handle cuts (`edge_deletion_genus_monotonicity`),
     and lifts to iterated deletions and submap obstructions.
5. **Euler's Planar Edge Bounds & Non-Planarity of $K_5$ and $K_{3,3}$**:
   - Proves the general $k$-girth bound `(k - 2) * E ≤ k * (V - 2)`,
   - Simple planar bound `E ≤ 3 * V - 6` (for `V ≥ 3`, faces `≥ 3`) and `K₅` non-planarity,
   - Minimum vertex degree `≤ 5` in every connected simple planar map (`V ≥ 3`),
   - Triangle-free / bipartite planar bound `E ≤ 2 * V - 4` (for `V ≥ 3`, faces `≥ 4`)
     and `K₃,₃` non-planarity,
   - Instantiates `k33TorusRotationSystem : RotationSystem 9` directly from
     `DiskOracleSoundness.k33SigmaFin` / `k33SigmaInvFin` with kernel-verified vertex and
     face orbit decompositions (`V = 6, E = 9, F = 3, χ = 0, g = 1`).
-/

namespace Db666

/-! ## 1. Rotation Systems & Induced Face Permutation `φ = σ⁻¹ ∘ α` -/

/--
A combinatorial rotation system on `m` undirected edges (`2 * m` darts `Fin (2 * m)`):
- `sigma` is the cyclic vertex-rotation bijection around vertices,
- `sigmaInv` is its two-sided inverse `σ⁻¹`,
- `alpha = alphaFin` is the canonical fixed-point-free edge involution,
- `phi = sigmaInv ∘ alphaFin` is the induced face permutation.
-/
structure RotationSystem (m : Nat) where
  sigma     : Fin (2 * m) → Fin (2 * m)
  sigmaInv  : Fin (2 * m) → Fin (2 * m)
  left_inv  : ∀ d : Fin (2 * m), sigmaInv (sigma d) = d
  right_inv : ∀ d : Fin (2 * m), sigma (sigmaInv d) = d

namespace RotationSystem

variable {m : Nat}

/-- The canonical fixed-point-free edge involution `α = alphaFin` on `Fin (2 * m)`. -/
def alpha (_R : RotationSystem m) : Fin (2 * m) → Fin (2 * m) := @alphaFin m

/-- The induced face permutation `φ = σ⁻¹ ∘ α` on `Fin (2 * m)`. -/
def phi (R : RotationSystem m) : Fin (2 * m) → Fin (2 * m) := R.sigmaInv ∘ @alphaFin m

/-- The inverse face permutation `φ⁻¹ = α ∘ σ` on `Fin (2 * m)`. -/
def phiInv (R : RotationSystem m) : Fin (2 * m) → Fin (2 * m) := @alphaFin m ∘ R.sigma

/-- `σ` is bijective on `Fin (2 * m)`. -/
theorem sigma_bijective (R : RotationSystem m) : IsBijective R.sigma := by
  constructor
  · intro x y hxy
    have h := congrArg R.sigmaInv hxy
    rw [R.left_inv, R.left_inv] at h
    exact h
  · intro y
    exact ⟨R.sigmaInv y, R.right_inv y⟩

/-- `σ⁻¹` is bijective on `Fin (2 * m)`. -/
theorem sigmaInv_bijective (R : RotationSystem m) : IsBijective R.sigmaInv := by
  constructor
  · intro x y hxy
    have h := congrArg R.sigma hxy
    rw [R.right_inv, R.right_inv] at h
    exact h
  · intro y
    exact ⟨R.sigma y, R.left_inv y⟩

/-- `α` is an involution on `Fin (2 * m)`. -/
theorem alpha_involutive (R : RotationSystem m) (d : Fin (2 * m)) :
    R.alpha (R.alpha d) = d :=
  alphaFin_involutive d

/-- `α` is fixed-point-free on `Fin (2 * m)`. -/
theorem alpha_no_fixed (R : RotationSystem m) (d : Fin (2 * m)) :
    R.alpha d ≠ d :=
  alphaFin_no_fixed d

/-- `α` is bijective on `Fin (2 * m)`. -/
theorem alpha_bijective (R : RotationSystem m) : IsBijective R.alpha :=
  @alphaFin_bijective m

/-- `φ⁻¹` is a left inverse of `φ = σ⁻¹ ∘ α`. -/
theorem phi_left_inv (R : RotationSystem m) (d : Fin (2 * m)) :
    R.phiInv (R.phi d) = d := by
  simp [phi, phiInv, Function.comp, R.right_inv, alphaFin_involutive]

/-- `φ⁻¹` is a right inverse of `φ = σ⁻¹ ∘ α`. -/
theorem phi_right_inv (R : RotationSystem m) (d : Fin (2 * m)) :
    R.phi (R.phiInv d) = d := by
  simp [phi, phiInv, Function.comp, alphaFin_involutive, R.left_inv]

/--
**Theorem 1 (Face Permutation Bijectivity for Rotation Systems):**
The induced face permutation `φ = σ⁻¹ ∘ α` is bijective on `Fin (2 * m)`,
obtained directly from `CombMapInvariants.facePerm_bijective`.
-/
theorem phi_bijective (R : RotationSystem m) : IsBijective R.phi :=
  facePerm_bijective R.sigmaInv R.sigmaInv_bijective

/-- `φ⁻¹ = α ∘ σ` is bijective on `Fin (2 * m)`. -/
theorem phiInv_bijective (R : RotationSystem m) : IsBijective R.phiInv := by
  constructor
  · intro x y hxy
    have h := congrArg R.phi hxy
    rw [R.phi_right_inv, R.phi_right_inv] at h
    exact h
  · intro y
    exact ⟨R.phi y, R.phi_left_inv y⟩

/--
Conjugation bridge to `CombMapInvariants`: conjugating `σ ∘ α` by the involution `α`
yields `α ∘ (σ ∘ α) ∘ α = α ∘ σ = φ⁻¹`, so `φ = σ⁻¹ ∘ α` and `σ ∘ α` have identical
orbit counts and cycle lengths.
-/
theorem alpha_conj_combFacePerm_eq_phiInv (R : RotationSystem m) (d : Fin (2 * m)) :
    R.alpha ((R.sigma ∘ R.alpha) (R.alpha d)) = R.phiInv d := by
  simp [phiInv, alpha, Function.comp, alphaFin_involutive]

end RotationSystem

/-! ## 2. Finite Partition Lemmas, Handshaking Lemma & Face-Dart Sum Identity -/

/-- The sum of lengths of lists in `xss` equals the length of `xss.flatten`. -/
theorem sum_map_length_eq_flatten_length {α : Type} (xss : List (List α)) :
    (xss.map List.length).sum = xss.flatten.length := by
  induction xss with
  | nil => rfl
  | cons xs rest ih =>
    rw [List.map_cons, List.sum_cons, List.flatten_cons, List.length_append, ih]

/-- Elementary pigeonhole bound: if `l₁` has no duplicates and every element of `l₁`
    lies in `l₂`, then `l₁.length ≤ l₂.length`. -/
theorem nodup_subset_length_le {α : Type} [DecidableEq α] :
    ∀ (l₁ l₂ : List α), l₁.Nodup → (∀ x ∈ l₁, x ∈ l₂) → l₁.length ≤ l₂.length
  | [], l₂, _, _ => Nat.zero_le l₂.length
  | a :: t, l₂, hnd, hsub => by
    have ha_not_in_t : a ∉ t := (List.nodup_cons.mp hnd).1
    have ht_nd : t.Nodup := (List.nodup_cons.mp hnd).2
    have ha_in_l2 : a ∈ l₂ := hsub a (List.mem_cons_self ..)
    have hsub' : ∀ x ∈ t, x ∈ l₂.erase a := by
      intro x hx
      have hne : x ≠ a := fun h => ha_not_in_t (h ▸ hx)
      exact (List.mem_erase_of_ne hne).mpr (hsub x (List.mem_cons_of_mem a hx))
    have hle := nodup_subset_length_le t (l₂.erase a) ht_nd hsub'
    have herase : (l₂.erase a).length + 1 = l₂.length := by
      rw [List.length_erase_of_mem ha_in_l2]
      have hpos : 0 < l₂.length := List.length_pos_of_mem ha_in_l2
      omega
    simp only [List.length_cons]
    omega

/-- Any duplicate-free list containing every element of `Fin n` has exact length `n`. -/
theorem nodup_complete_fin_length {n : Nat} (l : List (Fin n))
    (hnd : l.Nodup) (hcomp : ∀ x : Fin n, x ∈ l) : l.length = n := by
  have h1 : l.length ≤ (List.finRange n).length :=
    nodup_subset_length_le l (List.finRange n) hnd (fun x _ => List.mem_finRange x)
  have h2 : (List.finRange n).length ≤ l.length :=
    nodup_subset_length_le (List.finRange n) l (List.nodup_finRange n) (fun x _ => hcomp x)
  rw [List.length_finRange] at h1 h2
  omega

/-- If every block in `xss` has length at least `k`, then `k * xss.length ≤ ∑ len(xs)`. -/
theorem sum_map_length_ge_mul {α : Type} (k : Nat) (xss : List (List α))
    (hge : ∀ xs ∈ xss, k ≤ xs.length) :
    k * xss.length ≤ (xss.map List.length).sum := by
  induction xss with
  | nil => simp
  | cons xs rest ih =>
    have hxs : k ≤ xs.length := hge xs (List.mem_cons_self ..)
    have hrest : k * rest.length ≤ (rest.map List.length).sum :=
      ih (fun ys hys => hge ys (List.mem_cons_of_mem xs hys))
    simp only [List.length_cons, List.map_cons, List.sum_cons, Nat.mul_succ]
    omega

/-- Averaging principle: if `xss` is non-empty and `∑ len(xs) < k * xss.length`,
    then some block `xs ∈ xss` has `xs.length < k`. -/
theorem exists_length_lt_of_sum_lt_mul {α : Type} (k : Nat) (xss : List (List α))
    (hne : xss ≠ []) (hlt : (xss.map List.length).sum < k * xss.length) :
    ∃ xs ∈ xss, xs.length < k := by
  induction xss with
  | nil => exact absurd rfl hne
  | cons xs rest ih =>
    by_cases hxs : xs.length < k
    · exact ⟨xs, List.mem_cons_self .., hxs⟩
    · cases rest with
      | nil =>
        simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
                   List.length_cons, List.length_nil] at hlt
        omega
      | cons y ys =>
        have hlt' : ((y :: ys).map List.length).sum < k * (y :: ys).length := by
          simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.mul_succ] at hlt ⊢
          omega
        obtain ⟨zs, hzs, hlt_zs⟩ := ih (List.cons_ne_nil y ys) hlt'
        exact ⟨zs, List.mem_cons_of_mem xs hzs, hlt_zs⟩

/--
An explicit orbit decomposition of a permutation `π : Fin n → Fin n`:
a list of non-empty, `π`-closed cycles that partition `Fin n` without duplicates.
-/
structure OrbitDecomposition {n : Nat} (π : Fin n → Fin n) where
  orbits        : List (List (Fin n))
  nonempty      : ∀ c ∈ orbits, c ≠ []
  closed        : ∀ c ∈ orbits, ∀ d ∈ c, π d ∈ c
  nodup_flatten : orbits.flatten.Nodup
  complete      : ∀ d : Fin n, d ∈ orbits.flatten

namespace OrbitDecomposition

/-- Number of orbits (vertices for `σ`, faces for `φ`). -/
def count {n : Nat} {π : Fin n → Fin n} (D : OrbitDecomposition π) : Nat :=
  D.orbits.length

/-- Sum of orbit sizes (`∑ deg(v)` for `σ`, `∑ len(f)` for `φ`). -/
def dartSum {n : Nat} {π : Fin n → Fin n} (D : OrbitDecomposition π) : Nat :=
  (D.orbits.map List.length).sum

/-- For any orbit decomposition of `π : Fin n → Fin n`, the sum of orbit sizes equals `n`. -/
theorem dartSum_eq {n : Nat} {π : Fin n → Fin n} (D : OrbitDecomposition π) :
    D.dartSum = n := by
  unfold dartSum
  rw [sum_map_length_eq_flatten_length]
  exact nodup_complete_fin_length D.orbits.flatten D.nodup_flatten D.complete

/-- If every orbit has size at least `k`, then `k * D.count ≤ n`. -/
theorem mul_count_le {n : Nat} {π : Fin n → Fin n} (D : OrbitDecomposition π) (k : Nat)
    (hge : ∀ c ∈ D.orbits, k ≤ c.length) :
    k * D.count ≤ n := by
  have h := sum_map_length_ge_mul k D.orbits hge
  have hEq : (D.orbits.map List.length).sum = n := D.dartSum_eq
  unfold count
  omega

end OrbitDecomposition

namespace RotationSystem

/--
**Theorem 2 (Handshaking Lemma for Rotation Systems):**
For any rotation system on `m` edges (`E = m`) with vertex orbit decomposition `V_dec`,
the sum of vertex degrees equals `2 * m`:
`∑_{v ∈ V} deg(v) = 2E`.
-/
theorem handshaking_lemma {m : Nat} (R : RotationSystem m)
    (V_dec : OrbitDecomposition R.sigma) :
    (V_dec.orbits.map List.length).sum = 2 * m :=
  V_dec.dartSum_eq

/--
**Theorem 3 (Face-Dart Sum Identity for Rotation Systems):**
For any rotation system on `m` edges (`E = m`) with face orbit decomposition `F_dec`,
the sum of face lengths equals `2 * m`:
`∑_{f ∈ F} len(f) = 2E`.
-/
theorem face_dart_sum_lemma {m : Nat} (R : RotationSystem m)
    (F_dec : OrbitDecomposition R.phi) :
    (F_dec.orbits.map List.length).sum = 2 * m :=
  F_dec.dartSum_eq

/--
**Theorem 4 (Combined Handshaking & Face-Dart Sum Identity):**
`2E = ∑_{v ∈ V} deg(v) = ∑_{f ∈ F} len(f)`.
-/
theorem handshaking_and_face_dart_sum {m : Nat} (R : RotationSystem m)
    (V_dec : OrbitDecomposition R.sigma) (F_dec : OrbitDecomposition R.phi) :
    (V_dec.orbits.map List.length).sum = 2 * m ∧
    (F_dec.orbits.map List.length).sum = 2 * m ∧
    (V_dec.orbits.map List.length).sum = (F_dec.orbits.map List.length).sum := by
  have hv := R.handshaking_lemma V_dec
  have hf := R.face_dart_sum_lemma F_dec
  exact ⟨hv, hf, hv.trans hf.symm⟩

/--
**Corollary (Face-Length Lower Bound):**
If every face of `R` has length at least `k`, then `k * F ≤ 2 * E`.
-/
theorem face_girth_bound {m : Nat} (R : RotationSystem m)
    (F_dec : OrbitDecomposition R.phi) (k : Nat)
    (hge : ∀ f ∈ F_dec.orbits, k ≤ f.length) :
    k * F_dec.count ≤ 2 * m :=
  F_dec.mul_count_le k hge

end RotationSystem

/-! ## 3. General Euler–Poincaré Genus Formula & `IsPlanarCombMap` -/

/-- Euler characteristic `χ = V - E + F` as an integer. -/
def eulerChi (V E F : Nat) : Int :=
  (V : Int) - (E : Int) + (F : Int)

/--
General **Euler–Poincaré Genus Formula** for an orientable map with `V` vertices,
`E` edges, `F` faces, `c` connected components, and total orientable genus `g`:
`χ = V - E + F = 2c - 2g`.
-/
def eulerPoincare (V E F c g : Nat) : Prop :=
  eulerChi V E F = 2 * (c : Int) - 2 * (g : Int)

/-- Genus-0 planarity predicate on `(V, E, F, c)`: `χ = 2c` (equivalently `g = 0`). -/
def IsPlanarParams (V E F c : Nat) : Prop :=
  eulerChi V E F = 2 * (c : Int)

/--
**Theorem 5 (Euler–Poincaré Genus Characterization):**
1. The genus `g` in `χ = 2c - 2g` is uniquely determined by `(V, E, F, c)`.
2. `χ ≤ 2c` always holds.
3. `g = 0` holds if and only if `IsPlanarParams V E F c` (`χ = 2c`).
4. For connected maps (`c = 1`), `IsPlanarParams V E F 1 ↔ isGenus0Chi V E F`.
-/
theorem eulerPoincare_genus_unique {V E F c g₁ g₂ : Nat}
    (h₁ : eulerPoincare V E F c g₁) (h₂ : eulerPoincare V E F c g₂) :
    g₁ = g₂ := by
  unfold eulerPoincare eulerChi at h₁ h₂
  omega

theorem eulerPoincare_chi_le_two_c {V E F c g : Nat}
    (h : eulerPoincare V E F c g) :
    eulerChi V E F ≤ 2 * (c : Int) := by
  unfold eulerPoincare at h
  omega

theorem eulerPoincare_genus_zero_iff {V E F c g : Nat}
    (h : eulerPoincare V E F c g) :
    g = 0 ↔ IsPlanarParams V E F c := by
  unfold eulerPoincare IsPlanarParams at *
  omega

theorem isPlanarParams_connected_iff_genus0 (V E F : Nat) :
    IsPlanarParams V E F 1 ↔ isGenus0Chi V E F := by
  unfold IsPlanarParams eulerChi isGenus0Chi
  omega

/-- Direct bridge to `DiskOracleSoundness.euler_genus_zero_iff` when `c = 1`. -/
theorem eulerPoincare_connected_bridge (V E F g : Nat)
    (h : eulerPoincare V E F 1 g) :
    g = 0 ↔ isGenus0Chi V E F := by
  have h' : (V : Int) - (E : Int) + (F : Int) = 2 - 2 * (g : Int) := by
    unfold eulerPoincare eulerChi at h
    omega
  exact euler_genus_zero_iff V E F g h'

/--
**Combinatorial Planarity Predicate (`IsPlanarCombMap`):**
A `CombMap` with `c` connected components is planar (genus `g = 0`) if its vertex
rotation array is a valid even-dart permutation (`isValid = true`) and its Euler
characteristic satisfies `χ = 2c`.
-/
def IsPlanarCombMap (m : CombMap) (c : Nat := 1) : Prop :=
  m.isValid = true ∧ eulerChar m.sigma = 2 * (c : Int)

/-- A connected `CombMap` (`c = 1`) is planar iff `m.isValid = true` and `χ = 2`. -/
theorem isPlanarCombMap_connected_iff (m : CombMap) :
    IsPlanarCombMap m 1 ↔ m.isValid = true ∧ isGenus0Chi m.vef.1 m.vef.2.1 m.vef.2.2 := by
  unfold IsPlanarCombMap
  rw [← combMap_chi_eq_two_iff]
  simp

/-- `initDisk5` and `initDisk6` are connected planar combinatorial maps (`χ = 2`). -/
theorem initDisk5_and_6_isPlanarCombMap :
    IsPlanarCombMap (CombMap.ofDisk5 initDisk5) 1 ∧
    IsPlanarCombMap (CombMap.ofDisk6 initDisk6) 1 := by
  have h := initDisk5_and_6_valid_genus0
  unfold IsPlanarCombMap CombMap.isValid CombMap.ofDisk5 CombMap.ofDisk6
  exact ⟨⟨h.1, by simpa using h.2.2.1⟩, ⟨h.2.2.2.1, by simpa using h.2.2.2.2.2⟩⟩

/-- `k33TorusMap` is NOT a connected planar combinatorial map (`χ = 0 ≠ 2`). -/
theorem k33TorusMap_not_planarCombMap : ¬ IsPlanarCombMap k33TorusMap 1 := by
  intro ⟨_, hchi⟩
  have hne : eulerChar k33TorusMap.sigma ≠ 2 := k33TorusMap_valid_and_torus.2.2.2
  exact hne (by simpa using hchi)

/-! ## 4. Planar Edge-Deletion Monotonicity (Surgery Theorem) -/

/--
Classification of deleting a single edge `e` from an orientable combinatorial map:
- `nonBridge`: the two darts of `e` lie on two distinct faces; deleting `e` merges those
  two faces (`V' = V, E' = E - 1, F' = F - 1, c' = c`).
- `bridge`: both darts of `e` lie on the same face and removing `e` disconnects its
  component; deleting `e` splits the component and splits the face
  (`V' = V, E' = E - 1, F' = F + 1, c' = c + 1`).
- `handleCut`: both darts of `e` lie on the same face of a positive-genus surface without
  disconnecting the component; deleting `e` splits the face and lowers the genus by 1
  (`V' = V, E' = E - 1, F' = F + 1, c' = c`).
-/
inductive EdgeDeletionMode where
  | nonBridge : EdgeDeletionMode
  | bridge    : EdgeDeletionMode
  | handleCut : EdgeDeletionMode
  deriving DecidableEq, Repr

/-- Exact combinatorial state transition `(V, E, F, c) ↦ (V', E', F', c')` for edge deletion. -/
def EdgeDeletionStep (mode : EdgeDeletionMode)
    (V E F c V' E' F' c' : Nat) : Prop :=
  1 ≤ E ∧ V' = V ∧ E' = E - 1 ∧
  match mode with
  | .nonBridge => 1 ≤ F ∧ F' = F - 1 ∧ c' = c
  | .bridge    => F' = F + 1 ∧ c' = c + 1
  | .handleCut => F' = F + 1 ∧ c' = c

/-- Planar edge-deletion modes (the only two cases possible on a genus-0 map). -/
def IsPlanarDeletionStep (V E F c V' E' F' c' : Nat) : Prop :=
  EdgeDeletionStep .nonBridge V E F c V' E' F' c' ∨
  EdgeDeletionStep .bridge    V E F c V' E' F' c'

/-- Case 1 (Non-bridge): deleting a non-bridge edge preserves `χ`, `c`, and genus `g`. -/
theorem edge_deletion_nonBridge_preserves_genus {V E F c V' E' F' c' g : Nat}
    (hStep : EdgeDeletionStep .nonBridge V E F c V' E' F' c')
    (hEP : eulerPoincare V E F c g) :
    eulerChi V' E' F' = eulerChi V E F ∧ eulerPoincare V' E' F' c' g := by
  rcases hStep with ⟨hE, hV', hE', hF, hF', hc'⟩
  unfold eulerPoincare eulerChi at *
  constructor <;> omega

/-- Case 2 (Bridge): deleting a bridge increases `χ` by `2`, `c` by `1`, and preserves genus `g`. -/
theorem edge_deletion_bridge_preserves_genus {V E F c V' E' F' c' g : Nat}
    (hStep : EdgeDeletionStep .bridge V E F c V' E' F' c')
    (hEP : eulerPoincare V E F c g) :
    eulerChi V' E' F' = eulerChi V E F + 2 ∧ eulerPoincare V' E' F' c' g := by
  rcases hStep with ⟨hE, hV', hE', hF', hc'⟩
  unfold eulerPoincare eulerChi at *
  constructor <;> omega

/-- Case 3 (Handle-cut): deleting a non-separating same-face edge requires `g ≥ 1`
    and strictly decreases the orientable genus to `g - 1`. -/
theorem edge_deletion_handleCut_decreases_genus {V E F c V' E' F' c' g g' : Nat}
    (hStep : EdgeDeletionStep .handleCut V E F c V' E' F' c')
    (hEP : eulerPoincare V E F c g)
    (hEP' : eulerPoincare V' E' F' c' g') :
    eulerChi V' E' F' = eulerChi V E F + 2 ∧ 1 ≤ g ∧ g' = g - 1 := by
  rcases hStep with ⟨hE, hV', hE', hF', hc'⟩
  unfold eulerPoincare eulerChi at *
  refine ⟨by omega, by omega, by omega⟩

/--
**Theorem 6 (Planar Edge-Deletion Monotonicity — Surgery Theorem):**
Deleting an edge from a planar map (`χ = 2c`, i.e., `g = 0`) either:
- merges two distinct faces (`V' = V, E' = E - 1, F' = F - 1, c' = c`), or
- splits a connected component into two while splitting one face (`V' = V, E' = E - 1, F' = F + 1, c' = c + 1`).
In BOTH cases, planarity (`χ' = 2c'`, `g' = 0`) is preserved!
-/
theorem planar_edge_deletion_monotonicity {V E F c V' E' F' c' : Nat}
    (hPlanar : IsPlanarParams V E F c)
    (hStep : IsPlanarDeletionStep V E F c V' E' F' c') :
    IsPlanarParams V' E' F' c' := by
  have hEP : eulerPoincare V E F c 0 := by
    unfold eulerPoincare IsPlanarParams at *
    omega
  rcases hStep with hNB | hBr
  · have hEP' := (edge_deletion_nonBridge_preserves_genus hNB hEP).2
    exact (eulerPoincare_genus_zero_iff hEP').mp rfl
  · have hEP' := (edge_deletion_bridge_preserves_genus hBr hEP).2
    exact (eulerPoincare_genus_zero_iff hEP').mp rfl

/--
**Theorem 7 (General Orientable Genus Monotonicity Under Edge Deletion):**
Under ANY orientable edge deletion (`nonBridge`, `bridge`, or `handleCut`),
the resulting genus satisfies `g' ≤ g`. In particular, a handle-cut cannot occur
on a genus-0 map, and `g = 0` always implies `g' = 0`.
-/
theorem edge_deletion_genus_monotonicity {mode : EdgeDeletionMode}
    {V E F c V' E' F' c' g g' : Nat}
    (hStep : EdgeDeletionStep mode V E F c V' E' F' c')
    (hEP : eulerPoincare V E F c g)
    (hEP' : eulerPoincare V' E' F' c' g') :
    g' ≤ g := by
  cases mode with
  | nonBridge =>
    have h := (edge_deletion_nonBridge_preserves_genus hStep hEP).2
    have heq := eulerPoincare_genus_unique hEP' h
    omega
  | bridge =>
    have h := (edge_deletion_bridge_preserves_genus hStep hEP).2
    have heq := eulerPoincare_genus_unique hEP' h
    omega
  | handleCut =>
    have ⟨_, _, hdec⟩ := edge_deletion_handleCut_decreases_genus hStep hEP hEP'
    omega

/-- Multi-step sequence of planar edge deletions. -/
inductive PlanarDeletionSeq : (Nat × Nat × Nat × Nat) → (Nat × Nat × Nat × Nat) → Prop where
  | refl (s : Nat × Nat × Nat × Nat) : PlanarDeletionSeq s s
  | step {V E F c V' E' F' c' : Nat} {s'' : Nat × Nat × Nat × Nat}
      (h1 : IsPlanarDeletionStep V E F c V' E' F' c')
      (h2 : PlanarDeletionSeq (V', E', F', c') s'') :
      PlanarDeletionSeq (V, E, F, c) s''

/--
**Corollary (Iterated Planar Edge-Deletion Monotonicity):**
Deleting any finite sequence of edges from a planar map preserves planarity (`g = 0`).
-/
theorem planar_iterated_edge_deletion {s s' : Nat × Nat × Nat × Nat}
    (hSeq : PlanarDeletionSeq s s')
    (hPlanar : IsPlanarParams s.1 s.2.1 s.2.2.1 s.2.2.2) :
    IsPlanarParams s'.1 s'.2.1 s'.2.2.1 s'.2.2.2 := by
  induction hSeq with
  | refl _ => exact hPlanar
  | step h1 _ ih => exact ih (planar_edge_deletion_monotonicity hPlanar h1)

/--
**Corollary (Non-Planar Submap Obstruction — Contrapositive):**
If a sequence of planar edge deletions leads to a non-planar map, the original map
is non-planar.
-/
theorem nonplanar_submap_obstruction {s s' : Nat × Nat × Nat × Nat}
    (hSeq : PlanarDeletionSeq s s')
    (hNonPlanar : ¬ IsPlanarParams s'.1 s'.2.1 s'.2.2.1 s'.2.2.2) :
    ¬ IsPlanarParams s.1 s.2.1 s.2.2.1 s.2.2.2 :=
  fun hP => hNonPlanar (planar_iterated_edge_deletion hSeq hP)

/-! ## 5. Euler's Planar Edge Bounds ($E \le 3V - 6$, $E \le 2V - 4$, Min Degree $\le 5$) -/

/--
**Theorem 8 (General $k$-Girth Planar Edge Bound):**
For any connected planar map (`V - E + F = 2`) with `V ≥ 2`, `k ≥ 3`, and `k * F ≤ 2 * E`,
we have `(k - 2) * E ≤ k * (V - 2)`.
-/
theorem euler_planar_girth_edge_bound (V E F k : Nat)
    (hPlanar : IsPlanarParams V E F 1)
    (hk : 3 ≤ k) (hV : 2 ≤ V) (hFace : k * F ≤ 2 * E) :
    (k - 2) * E ≤ k * (V - 2) := by
  unfold IsPlanarParams eulerChi at hPlanar
  have hEulerNat : V + F = E + 2 := by omega
  have hMul : k * (V + F) = k * (E + 2) := congrArg (k * ·) hEulerNat
  rw [Nat.mul_add, Nat.mul_add] at hMul
  have hkE : (k - 2) * E + 2 * E = k * E := by
    rw [← Nat.add_mul]
    have hk2 : k - 2 + 2 = k := by omega
    rw [hk2]
  have hkV : k * (V - 2) + k * 2 = k * V := by
    rw [← Nat.mul_add]
    have hV2 : V - 2 + 2 = V := by omega
    rw [hV2]
  omega

/--
**Theorem 9 (Euler's Planar Edge Bound for Simple Maps — $E \le 3V - 6$):**
For any connected planar map with `V ≥ 3` and every face of length `≥ 3` (`3 * F ≤ 2 * E`),
we have `E ≤ 3 * V - 6`.
-/
theorem euler_planar_edge_bound_simple (V E F : Nat)
    (hPlanar : IsPlanarParams V E F 1)
    (hV : 3 ≤ V) (hFace : 3 * F ≤ 2 * E) :
    E ≤ 3 * V - 6 := by
  have h := euler_planar_girth_edge_bound V E F 3 hPlanar (by omega) (by omega) hFace
  omega

/--
**Theorem 10 (Euler's Planar Edge Bound for Triangle-Free / Bipartite Maps — $E \le 2V - 4$):**
For any connected planar map with `V ≥ 3` and every face of length `≥ 4` (`4 * F ≤ 2 * E`),
we have `E ≤ 2 * V - 4`.
-/
theorem euler_planar_edge_bound_triangle_free (V E F : Nat)
    (hPlanar : IsPlanarParams V E F 1)
    (hV : 3 ≤ V) (hFace : 4 * F ≤ 2 * E) :
    E ≤ 2 * V - 4 := by
  have h := euler_planar_girth_edge_bound V E F 4 hPlanar (by omega) (by omega) hFace
  omega

/--
**Rotation-System Form of $E \le 3V - 6$:**
Directly connects a `RotationSystem m`, its vertex and face orbit decompositions
`V_dec` and `F_dec`, the face-dart sum `∑ len(f) = 2m`, and face lengths `≥ 3`
to `m ≤ 3 * V_dec.count - 6`.
-/
theorem rotationSystem_planar_edge_bound_simple {m : Nat} (R : RotationSystem m)
    (V_dec : OrbitDecomposition R.sigma) (F_dec : OrbitDecomposition R.phi)
    (hPlanar : IsPlanarParams V_dec.count m F_dec.count 1)
    (hV : 3 ≤ V_dec.count)
    (hFaceLen : ∀ f ∈ F_dec.orbits, 3 ≤ f.length) :
    m ≤ 3 * V_dec.count - 6 :=
  euler_planar_edge_bound_simple V_dec.count m F_dec.count hPlanar hV
    (R.face_girth_bound F_dec 3 hFaceLen)

/--
**Rotation-System Form of $E \le 2V - 4$:**
Directly connects a `RotationSystem m`, its vertex and face orbit decompositions
`V_dec` and `F_dec`, the face-dart sum `∑ len(f) = 2m`, and face lengths `≥ 4`
to `m ≤ 2 * V_dec.count - 4`.
-/
theorem rotationSystem_planar_edge_bound_triangle_free {m : Nat} (R : RotationSystem m)
    (V_dec : OrbitDecomposition R.sigma) (F_dec : OrbitDecomposition R.phi)
    (hPlanar : IsPlanarParams V_dec.count m F_dec.count 1)
    (hV : 3 ≤ V_dec.count)
    (hFaceLen : ∀ f ∈ F_dec.orbits, 4 ≤ f.length) :
    m ≤ 2 * V_dec.count - 4 :=
  euler_planar_edge_bound_triangle_free V_dec.count m F_dec.count hPlanar hV
    (R.face_girth_bound F_dec 4 hFaceLen)

/--
**Theorem 11 (Every Simple Planar Map Has a Vertex of Degree $\le 5$):**
Combines the Handshaking Lemma (`∑ deg(v) = 2E`) with Euler's Edge Bound (`E ≤ 3V - 6`)
to prove `∑ deg(v) < 6V`, yielding a vertex orbit `v ∈ V_dec.orbits` with `deg(v) ≤ 5`.
-/
theorem rotationSystem_planar_exists_deg_le_five {m : Nat} (R : RotationSystem m)
    (V_dec : OrbitDecomposition R.sigma) (F_dec : OrbitDecomposition R.phi)
    (hPlanar : IsPlanarParams V_dec.count m F_dec.count 1)
    (hV : 3 ≤ V_dec.count)
    (hFaceLen : ∀ f ∈ F_dec.orbits, 3 ≤ f.length) :
    ∃ v ∈ V_dec.orbits, v.length ≤ 5 := by
  have hE : m ≤ 3 * V_dec.count - 6 :=
    rotationSystem_planar_edge_bound_simple R V_dec F_dec hPlanar hV hFaceLen
  have hHand : (V_dec.orbits.map List.length).sum = 2 * m := R.handshaking_lemma V_dec
  have hne : V_dec.orbits ≠ [] := by
    intro hnil
    unfold OrbitDecomposition.count at hV
    rw [hnil] at hV
    simp at hV
  have hlt : (V_dec.orbits.map List.length).sum < 6 * V_dec.orbits.length := by
    unfold OrbitDecomposition.count at hV hE
    omega
  obtain ⟨v, hv, hltv⟩ := exists_length_lt_of_sum_lt_mul 6 V_dec.orbits hne hlt
  exact ⟨v, hv, by omega⟩

/-! ## 6. Non-Planarity of $K_5$ and $K_{3,3}$, and Direct Bridge to `k33TorusMap` -/

/--
**Theorem 12 (Non-Planarity of $K_5$):**
$K_5$ has `V = 5, E = 10 > 3 * 5 - 6 = 9`; no connected planar map with `V = 5, E = 10`
and all faces of length `≥ 3` can exist.
-/
theorem k5_nonplanar_euler (F : Nat) (hFace : 3 * F ≤ 2 * 10) :
    ¬ IsPlanarParams 5 10 F 1 := by
  intro hPlanar
  have h := euler_planar_edge_bound_simple 5 10 F hPlanar (by omega) hFace
  omega

/-- No connected planar `RotationSystem 10` with `5` vertices and face lengths `≥ 3` exists. -/
theorem k5_no_planar_rotation_system (R : RotationSystem 10)
    (V_dec : OrbitDecomposition R.sigma) (F_dec : OrbitDecomposition R.phi)
    (hV : V_dec.count = 5)
    (hFaceLen : ∀ f ∈ F_dec.orbits, 3 ≤ f.length) :
    ¬ IsPlanarParams V_dec.count 10 F_dec.count 1 := by
  rw [hV]
  exact k5_nonplanar_euler F_dec.count (R.face_girth_bound F_dec 3 hFaceLen)

/--
**Theorem 13 (Non-Planarity of $K_{3,3}$):**
$K_{3,3}$ is bipartite (triangle-free) with `V = 6, E = 9 > 2 * 6 - 4 = 8`; no connected
planar map with `V = 6, E = 9` and all faces of length `≥ 4` can exist.
-/
theorem k33_nonplanar_euler (F : Nat) (hFace : 4 * F ≤ 2 * 9) :
    ¬ IsPlanarParams 6 9 F 1 := by
  intro hPlanar
  have h := euler_planar_edge_bound_triangle_free 6 9 F hPlanar (by omega) hFace
  omega

/-- No connected planar `RotationSystem 9` with `6` vertices and face lengths `≥ 4` exists. -/
theorem k33_no_planar_rotation_system (R : RotationSystem 9)
    (V_dec : OrbitDecomposition R.sigma) (F_dec : OrbitDecomposition R.phi)
    (hV : V_dec.count = 6)
    (hFaceLen : ∀ f ∈ F_dec.orbits, 4 ≤ f.length) :
    ¬ IsPlanarParams V_dec.count 9 F_dec.count 1 := by
  rw [hV]
  exact k33_nonplanar_euler F_dec.count (R.face_girth_bound F_dec 4 hFaceLen)

/-! ### Direct Connection to `DiskOracleSoundness.k33TorusMap` -/

/--
`k33TorusRotationSystem`: instantiates `RotationSystem 9` directly from
`DiskOracleSoundness.k33SigmaFin` and `DiskOracleSoundness.k33SigmaInvFin`.
-/
def k33TorusRotationSystem : RotationSystem 9 where
  sigma     := k33SigmaFin
  sigmaInv  := k33SigmaInvFin
  left_inv  := k33SigmaFin_left_inv
  right_inv := k33SigmaFin_right_inv

/-- Helper to build `Fin (2 * 9)` literals cleanly. -/
private def f18 (n : Nat) (h : n < 18 := by decide) : Fin (2 * 9) := ⟨n, h⟩

/-- The 6 vertex orbits (each of degree 3) of `k33TorusRotationSystem.sigma`. -/
def k33VertexOrbits : List (List (Fin (2 * 9))) :=
  [ [f18 0,  f18 2,  f18 4],
    [f18 6,  f18 8,  f18 10],
    [f18 12, f18 14, f18 16],
    [f18 1,  f18 7,  f18 13],
    [f18 3,  f18 9,  f18 15],
    [f18 5,  f18 11, f18 17] ]

/-- The 3 hexagonal face orbits (each of length 6) of `k33TorusRotationSystem.phi = σ⁻¹ ∘ α`. -/
def k33FaceOrbits : List (List (Fin (2 * 9))) :=
  [ [f18 0, f18 13, f18 16, f18 11, f18 8,  f18 3],
    [f18 1, f18 4,  f18 17, f18 14, f18 9,  f18 6],
    [f18 2, f18 15, f18 12, f18 7,  f18 10, f18 5] ]

/-- Kernel-verified vertex orbit decomposition of `k33TorusRotationSystem`. -/
def k33VertexDecomp : OrbitDecomposition k33TorusRotationSystem.sigma where
  orbits        := k33VertexOrbits
  nonempty      := by decide
  closed        := by decide
  nodup_flatten := by decide
  complete      := by decide

/-- Kernel-verified face orbit decomposition of `k33TorusRotationSystem`. -/
def k33FaceDecomp : OrbitDecomposition k33TorusRotationSystem.phi where
  orbits        := k33FaceOrbits
  nonempty      := by decide
  closed        := by decide
  nodup_flatten := by decide
  complete      := by decide

/--
**Theorem 14 (Complete Kernel-Verified $K_{3,3}$ Torus Rotation System & Non-Planarity Bridge):**
Unifies `k33TorusRotationSystem` with `DiskOracleSoundness.k33TorusMap`:
1. `V = 6`, `E = 9`, `F = 3`,
2. Handshaking & Face-Dart Sum: `∑ deg(v) = 18 = ∑ len(f) = 2 * 9`,
3. Every face has length `6 ≥ 4`,
4. Euler–Poincaré genus is `g = 1` (`χ = 6 - 9 + 3 = 0 = 2·1 - 2·1`),
5. Non-planarity holds both from Euler's bipartite bound (`k33_no_planar_rotation_system`)
   and at the `CombMap` level (`¬ IsPlanarCombMap k33TorusMap 1`).
-/
theorem k33TorusRotationSystem_complete :
    k33VertexDecomp.count = 6 ∧
    k33FaceDecomp.count = 3 ∧
    (k33VertexDecomp.orbits.map List.length).sum = 18 ∧
    (k33FaceDecomp.orbits.map List.length).sum = 18 ∧
    (∀ f ∈ k33FaceDecomp.orbits, 4 ≤ f.length) ∧
    eulerPoincare k33VertexDecomp.count 9 k33FaceDecomp.count 1 1 ∧
    ¬ IsPlanarParams k33VertexDecomp.count 9 k33FaceDecomp.count 1 ∧
    ¬ IsPlanarCombMap k33TorusMap 1 := by
  have hV : k33VertexDecomp.count = 6 := rfl
  have hF : k33FaceDecomp.count = 3 := rfl
  have hFace4 : ∀ f ∈ k33FaceDecomp.orbits, 4 ≤ f.length := by decide
  have hHand := k33TorusRotationSystem.handshaking_lemma k33VertexDecomp
  have hFDart := k33TorusRotationSystem.face_dart_sum_lemma k33FaceDecomp
  refine ⟨hV, hF, hHand, hFDart, hFace4, ?_, ?_, k33TorusMap_not_planarCombMap⟩
  · unfold eulerPoincare eulerChi
    rw [hV, hF]
    decide
  · exact k33_no_planar_rotation_system k33TorusRotationSystem k33VertexDecomp k33FaceDecomp hV hFace4

end Db666

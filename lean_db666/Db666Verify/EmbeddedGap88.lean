/-
Db666Verify/EmbeddedGap88.lean

Machine-checked proof of `hGap88` (no two octagon-facing sides on a long face `d ≥ 12`
at distance `1` or `2` across an octagon run-end) directly from real edge–endpoint–face
incidences in a finite cellular embedding plus Filković's `(H16)` sparsity property.

Key features:
1. Genuine finite graph (`edgeU`, `edgeV`, `hNoLoop`), duplicate-free `Subgraph` with
   inductive `Reachable` / `Connected`, and graph-theoretic `(H16)`:
   every connected subgraph on `≤ 16` vertices satisfies `|E| ≤ |V|`
   (equivalently, no connected subgraph on `≤ 16` vertices has `≥ 2` cycles).
2. Real edge–endpoint–face incidences (`sideEdge`, `hSideEndpoints`, `hSideOnOpp`,
   `hEdgeTwoSided`) on `EmbeddedCellularCore extends CellularCore`.
3. NO simplicity assumption on the long face `fi` (`d ≥ 12`). Only octagons (`length = 8`)
   are assumed to have simple boundary cycles.
4. Explicit machine-checked proof of all three geometric cases after an octagon run-end
   (`oppLenAt fi i = 8` with `H = oppAt fi i ≠ oppAt fi (i + 1)`):
   - Case 1 (`k = 1`, distinct octagon `H' ≠ H` at `i + 1`): shared corner vertex
     `vertAt fi (i + 1)` gives connected `H ∪ H'` with `|V| ≤ 15` and `|E| ≥ |V| + 1`
     (handling arbitrary overlap via the Cycle Proper-Subgraph Lemma).
   - Case 2 (`k = 2`, distinct octagon `H' ≠ H` at `i + 2`): either `H` and `H'` share a
     vertex (reducing to the overlapping-octagons contradiction on `≤ 15` vertices), or
     they are vertex-disjoint and joined by the bridge edge `e_{i+1}`, giving connected
     `H ∪ H' ∪ {e_{i+1}}` with `|V| = 16` and `|E| = 17`.
   - Case 3 (`k = 2`, same octagon `H' = H` returning at `i + 2`): `e_{i+1}` has both
     endpoints in `V(H)` and `e_{i+1} ∉ E(H)` by two-sidedness (`fi ≠ H` and
     `oppAt fi (i + 1) ≠ H`), giving connected `H ∪ {e_{i+1}}` with `|V| = 8` and `|E| = 9`.
5. Exact target signature matching `ThrackleCellularCore.hGap88`, plus a constructive
   non-vacuity witness (`C_12` embedded on `S^2`).

Pure Lean 4 Core (`v4.36.0`), zero Mathlib, zero `sorry`, zero `native_decide`,
zero custom axioms.
-/

import Db666Verify.ThrackleCoreFactor5

namespace Db666

/-! ### Part 1: Finite List / Counting Helpers (Pure Lean 4) -/

private theorem nodup_map_of_inj {α β : Type} {f : α → β} {l : List α}
    (hInj : ∀ a ∈ l, ∀ b ∈ l, f a = f b → a = b)
    (hNd : l.Nodup) : (l.map f).Nodup := by
  induction l with
  | nil => simp
  | cons x rest ih =>
    rw [List.nodup_cons] at hNd
    simp only [List.map_cons, List.nodup_cons]
    refine ⟨?_, ih (fun a ha b hb => hInj a (List.mem_cons_of_mem x ha) b (List.mem_cons_of_mem x hb)) hNd.2⟩
    intro hMem
    rw [List.mem_map] at hMem
    rcases hMem with ⟨y, hy, hyEq⟩
    have hxy : y = x := hInj y (List.mem_cons_of_mem x hy) x (List.mem_cons_self ..) hyEq
    subst hxy
    exact hNd.1 hy

private theorem nodup_append {α : Type} {l1 l2 : List α}
    (h1 : l1.Nodup) (h2 : l2.Nodup) (hDisj : ∀ x ∈ l1, x ∉ l2) :
    (l1 ++ l2).Nodup := by
  induction l1 with
  | nil => simpa using h2
  | cons x rest ih =>
    rw [List.nodup_cons] at h1
    simp only [List.cons_append, List.nodup_cons]
    refine ⟨?_, ih h1.2 (fun y hy => hDisj y (List.mem_cons_of_mem x hy))⟩
    intro hMem
    rw [List.mem_append] at hMem
    rcases hMem with hx | hx
    · exact h1.1 hx
    · exact hDisj x (List.mem_cons_self ..) hx

private theorem nodup_filter {α : Type} (p : α → Bool) {l : List α} (h : l.Nodup) :
    (l.filter p).Nodup := by
  induction l with
  | nil => simp
  | cons x rest ih =>
    rw [List.nodup_cons] at h
    cases hpx : p x
    · simp only [List.filter, hpx]
      exact ih h.2
    · simp only [List.filter, hpx, List.nodup_cons]
      refine ⟨?_, ih h.2⟩
      intro hMem
      rw [List.mem_filter] at hMem
      exact h.1 hMem.1

private theorem length_filter_add_not {α : Type} (p : α → Bool) (l : List α) :
    (l.filter p).length + (l.filter (fun x => !p x)).length = l.length := by
  induction l with
  | nil => simp
  | cons x rest ih =>
    cases hpx : p x <;> simp [List.filter, hpx] <;> omega

private theorem length_le_of_nodup_subset {α : Type} [DecidableEq α]
    {l1 l2 : List α} (hNd : l1.Nodup) (hSub : ∀ x ∈ l1, x ∈ l2) :
    l1.length ≤ l2.length := by
  induction l1 generalizing l2 with
  | nil => simp
  | cons x rest ih =>
    rw [List.nodup_cons] at hNd
    have hx : x ∈ l2 := hSub x (List.mem_cons_self ..)
    let l2' := l2.erase x
    have hSub' : ∀ y ∈ rest, y ∈ l2' := by
      intro y hy
      have hy2 : y ∈ l2 := hSub y (List.mem_cons_of_mem x hy)
      have hne : y ≠ x := fun h => hNd.1 (h ▸ hy)
      exact (List.mem_erase_of_ne hne).2 hy2
    have hIH := ih hNd.2 hSub'
    have hEraseLen : l2'.length = l2.length - 1 := List.length_erase_of_mem hx
    have hPos : l2.length ≥ 1 := by
      cases l2 with
      | nil => cases hx
      | cons _ _ => simp
    simp only [List.length_cons]
    omega

private theorem filter_length_eq_of_nodup_symm {α : Type} [DecidableEq α]
    {l1 l2 : List α} (h1 : l1.Nodup) (h2 : l2.Nodup) :
    (l1.filter (fun x => decide (x ∈ l2))).length =
    (l2.filter (fun x => decide (x ∈ l1))).length := by
  have hLe1 : (l1.filter (fun x => decide (x ∈ l2))).length ≤
              (l2.filter (fun x => decide (x ∈ l1))).length := by
    apply length_le_of_nodup_subset (nodup_filter _ h1)
    intro x hx
    rw [List.mem_filter, decide_eq_true_eq] at hx ⊢
    exact ⟨hx.2, hx.1⟩
  have hLe2 : (l2.filter (fun x => decide (x ∈ l1))).length ≤
              (l1.filter (fun x => decide (x ∈ l2))).length := by
    apply length_le_of_nodup_subset (nodup_filter _ h2)
    intro x hx
    rw [List.mem_filter, decide_eq_true_eq] at hx ⊢
    exact ⟨hx.2, hx.1⟩
  omega

private theorem countRange_zero (P : Nat → Bool) : countRange 0 P = 0 := rfl

private theorem countRange_succ (n : Nat) (P : Nat → Bool) :
    countRange (n + 1) P = countRange n P + if P n = true then 1 else 0 := rfl

private theorem countRange_eq_zero_of_false (n : Nat) (P : Nat → Bool)
    (h : ∀ j < n, P j = false) :
    countRange n P = 0 := by
  induction n with
  | zero => rfl
  | succ k ih =>
    rw [countRange_succ, h k (Nat.lt_succ_self k)]
    simp only [Bool.false_eq_true, ite_false, Nat.add_zero]
    exact ih (fun j hj => h j (Nat.lt_succ_of_lt hj))

private theorem countRange_ge_one_of_exists (n : Nat) (P : Nat → Bool)
    (h : ∃ j < n, P j = true) :
    countRange n P ≥ 1 := by
  induction n with
  | zero =>
    rcases h with ⟨j, hj, _⟩
    omega
  | succ k ih =>
    rcases h with ⟨j, hj, hPj⟩
    rw [countRange_succ]
    by_cases hjk : j = k
    · subst hjk
      rw [hPj]
      simp only [ite_true]
      omega
    · have hLt : j < k := by omega
      have hIH := ih ⟨j, hLt, hPj⟩
      omega

/-- **Core Path-Forest Counting Lemma** (pure `Nat` induction):
    Along a path of `n + 1` vertices (`0, ..., n`) and `n` edges (`0, ..., n - 1`),
    if every active edge `j` has both endpoints `j` and `j + 1` active, and at least one
    vertex is active, then `(# active edges) + 1 ≤ (# active vertices)`. -/
private theorem path_edges_lt_verts (n : Nat) (P Q : Nat → Bool)
    (hInc : ∀ j < n, Q j = true → P j = true ∧ P (j + 1) = true)
    (hNonEmpty : ∃ j ≤ n, P j = true) :
    countRange n Q + 1 ≤ countRange (n + 1) P := by
  induction n with
  | zero =>
    rcases hNonEmpty with ⟨j, hj, hPj⟩
    have hj0 : j = 0 := by omega
    subst hj0
    rw [countRange_zero, countRange_succ, countRange_zero, hPj]
    simp only [ite_true]
    omega
  | succ k ih =>
    have hIncPrev : ∀ j < k, Q j = true → P j = true ∧ P (j + 1) = true :=
      fun j hj => hInc j (Nat.lt_succ_of_lt hj)
    cases hPk1 : P (k + 1)
    · -- `P (k + 1) = false`: then `Q k = false` and witness must lie in `0..k`
      have hQkF : Q k = false := by
        cases hQk : Q k
        · rfl
        · have h := (hInc k (Nat.lt_succ_self k) hQk).2
          rw [hPk1] at h
          cases h
      have hNEPrev : ∃ j ≤ k, P j = true := by
        rcases hNonEmpty with ⟨j, hj, hPj⟩
        by_cases hEq : j = k + 1
        · subst hEq; rw [hPk1] at hPj; cases hPj
        · exact ⟨j, by omega, hPj⟩
      have hIH := ih hIncPrev hNEPrev
      have hQstep : countRange (k + 1) Q = countRange k Q := by
        rw [countRange_succ, hQkF]; simp
      have hPstep : countRange (k + 1 + 1) P = countRange (k + 1) P := by
        rw [countRange_succ, hPk1]; simp
      omega
    · -- `P (k + 1) = true`: either some `j ≤ k` has `P j = true`, or all `P 0..k` are false
      by_cases hPrev : ∃ j ≤ k, P j = true
      · have hIH := ih hIncPrev hPrev
        have hQstep : countRange (k + 1) Q ≤ countRange k Q + 1 := by
          rw [countRange_succ]
          cases Q k <;> simp
        have hPstep : countRange (k + 1 + 1) P = countRange (k + 1) P + 1 := by
          rw [countRange_succ, hPk1]; simp
        omega
      · have hAllQFalse : ∀ j < k + 1, Q j = false := by
          intro j hj
          cases hQj : Q j
          · rfl
          · exfalso
            have hPj := (hInc j hj hQj).1
            exact hPrev ⟨j, by omega, hPj⟩
        have hQ0 : countRange (k + 1) Q = 0 := countRange_eq_zero_of_false (k + 1) Q hAllQFalse
        have hP1 : countRange (k + 1 + 1) P ≥ 1 :=
          countRange_ge_one_of_exists (k + 1 + 1) P ⟨k + 1, by omega, hPk1⟩
        omega

private theorem range_eq_map_val_finRange (d : Nat) :
    List.range d = (List.finRange d).map Fin.val := by
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp

private theorem countRange_eq_filter_finRange_length (d : Nat) (P : Nat → Bool) :
    countRange d P = ((List.finRange d).filter (fun k => P k.val)).length := by
  have h1 : ∀ (n : Nat) (P : Nat → Bool),
      countRange n P = ((List.range n).filter P).length := by
    intro n P
    induction n with
    | zero => simp [countRange_zero]
    | succ k ih =>
      rw [countRange_succ, List.range_succ, List.filter_append, List.length_append, ih]
      cases hPk : P k <;> simp [List.filter, hPk]
  rw [h1 d P, range_eq_map_val_finRange d, List.filter_map, List.length_map]
  rfl

private theorem mod_add_cancel_left (d x a b : Nat) (hd : d ≥ 1) (ha : a < d) (hb : b < d)
    (hMod : (x + a) % d = (x + b) % d) : a = b := by
  have h1 : (x % d + a) % d = (x % d + b) % d := by
    rw [Nat.add_mod x a, Nat.add_mod x b] at hMod
    rw [Nat.add_mod (x % d) a, Nat.add_mod (x % d) b, Nat.mod_mod]
    exact hMod
  have hx : x % d < d := Nat.mod_lt x (by omega)
  have hWrap : ∀ y, d ≤ y → y < 2 * d → y % d = y - d := by
    intro y hGe hLt
    calc
      y % d = ((y - d) + d) % d := by congr 1; omega
      _ = (y - d) % d := Nat.add_mod_right _ _
      _ = y - d := Nat.mod_eq_of_lt (by omega)
  by_cases hxa : x % d + a < d <;> by_cases hxb : x % d + b < d
  · rw [Nat.mod_eq_of_lt hxa, Nat.mod_eq_of_lt hxb] at h1; omega
  · rw [Nat.mod_eq_of_lt hxa, hWrap (x % d + b) (by omega) (by omega)] at h1; omega
  · rw [hWrap (x % d + a) (by omega) (by omega), Nat.mod_eq_of_lt hxb] at h1; omega
  · rw [hWrap (x % d + a) (by omega) (by omega), hWrap (x % d + b) (by omega) (by omega)] at h1; omega

/-! ### Part 2: Finite Graphs, Subgraphs, Reachability, and Connectivity -/

/-- A subgraph of the finite graph `(Fin numVerts, Fin numEdges)` with edge endpoints
    `edgeU, edgeV`, represented by duplicate-free vertex and edge lists closed under endpoints. -/
structure Subgraph (numVerts numEdges : Nat)
    (edgeU edgeV : Fin numEdges → Fin numVerts) where
  verts : List (Fin numVerts)
  edges : List (Fin numEdges)
  hVertsNodup : verts.Nodup
  hEdgesNodup : edges.Nodup
  hEndpoints : ∀ e ∈ edges, edgeU e ∈ verts ∧ edgeV e ∈ verts

namespace Subgraph

/-- Reachability by undirected walks using edges in `S.edges`. -/
inductive Reachable {n m : Nat} {u v : Fin m → Fin n}
    (S : Subgraph n m u v) : Fin n → Fin n → Prop where
  | refl (x : Fin n) : Reachable S x x
  | step_uv {e : Fin m} {x y z : Fin n}
      (he : e ∈ S.edges) (hu : u e = x) (hv : v e = y)
      (hrest : Reachable S y z) : Reachable S x z
  | step_vu {e : Fin m} {x y z : Fin n}
      (he : e ∈ S.edges) (hv : v e = x) (hu : u e = y)
      (hrest : Reachable S y z) : Reachable S x z

theorem Reachable.trans {n m : Nat} {u v : Fin m → Fin n} {S : Subgraph n m u v}
    {x y z : Fin n} (hxy : S.Reachable x y) (hyz : S.Reachable y z) :
    S.Reachable x z := by
  induction hxy with
  | refl _ => exact hyz
  | step_uv he hu hv _ ih => exact Reachable.step_uv he hu hv (ih hyz)
  | step_vu he hv hu _ ih => exact Reachable.step_vu he hv hu (ih hyz)

theorem Reachable.symm {n m : Nat} {u v : Fin m → Fin n} {S : Subgraph n m u v}
    {x y : Fin n} (hxy : S.Reachable x y) : S.Reachable y x := by
  induction hxy with
  | refl x => exact Reachable.refl x
  | step_uv he hu hv _ ih =>
    exact ih.trans (Reachable.step_vu he hv hu (Reachable.refl _))
  | step_vu he hv hu _ ih =>
    exact ih.trans (Reachable.step_uv he hu hv (Reachable.refl _))

theorem Reachable.mono {n m : Nat} {u v : Fin m → Fin n} {S1 S2 : Subgraph n m u v}
    (hSub : ∀ e ∈ S1.edges, e ∈ S2.edges) {x y : Fin n}
    (h : S1.Reachable x y) : S2.Reachable x y := by
  induction h with
  | refl x => exact Reachable.refl x
  | step_uv he hu hv _ ih => exact Reachable.step_uv (hSub _ he) hu hv ih
  | step_vu he hv hu _ ih => exact Reachable.step_vu (hSub _ he) hv hu ih

theorem Reachable.of_edge {n m : Nat} {u v : Fin m → Fin n} {S : Subgraph n m u v}
    {e : Fin m} {x y : Fin n}
    (he : e ∈ S.edges)
    (hEnd : (u e = x ∧ v e = y) ∨ (u e = y ∧ v e = x)) :
    S.Reachable x y := by
  rcases hEnd with ⟨hu, hv⟩ | ⟨hu, hv⟩
  · exact Reachable.step_uv he hu hv (Reachable.refl y)
  · exact Reachable.step_vu he hv hu (Reachable.refl y)

/-- A subgraph is connected if every pair of its vertices is connected by a walk in `S`. -/
def Connected {n m : Nat} {u v : Fin m → Fin n} (S : Subgraph n m u v) : Prop :=
  ∀ x ∈ S.verts, ∀ y ∈ S.verts, S.Reachable x y

/-- Union of two subgraphs (deduplicated via `filter`). -/
def union {n m : Nat} {u v : Fin m → Fin n}
    (S1 S2 : Subgraph n m u v) : Subgraph n m u v where
  verts := S1.verts ++ S2.verts.filter (fun x => !decide (x ∈ S1.verts))
  edges := S1.edges ++ S2.edges.filter (fun e => !decide (e ∈ S1.edges))
  hVertsNodup := by
    apply nodup_append S1.hVertsNodup (nodup_filter _ S2.hVertsNodup)
    intro x hx hMem
    rw [List.mem_filter] at hMem
    simp [hx] at hMem
  hEdgesNodup := by
    apply nodup_append S1.hEdgesNodup (nodup_filter _ S2.hEdgesNodup)
    intro e he hMem
    rw [List.mem_filter] at hMem
    simp [he] at hMem
  hEndpoints := by
    intro e he
    rw [List.mem_append] at he
    rcases he with he1 | he2
    · have h := S1.hEndpoints e he1
      exact ⟨List.mem_append_left _ h.1, List.mem_append_left _ h.2⟩
    · rw [List.mem_filter] at he2
      have h := S2.hEndpoints e he2.1
      constructor
      · by_cases hu : u e ∈ S1.verts
        · exact List.mem_append_left _ hu
        · apply List.mem_append_right
          rw [List.mem_filter]
          exact ⟨h.1, by simp [hu]⟩
      · by_cases hv : v e ∈ S1.verts
        · exact List.mem_append_left _ hv
        · apply List.mem_append_right
          rw [List.mem_filter]
          exact ⟨h.2, by simp [hv]⟩

theorem union_connected_of_shared_vertex {n m : Nat} {u v : Fin m → Fin n}
    (S1 S2 : Subgraph n m u v)
    (hC1 : S1.Connected) (hC2 : S2.Connected)
    (w : Fin n) (hw1 : w ∈ S1.verts) (hw2 : w ∈ S2.verts) :
    (S1.union S2).Connected := by
  have hSub1 : ∀ e ∈ S1.edges, e ∈ (S1.union S2).edges :=
    fun e he => List.mem_append_left _ he
  have hSub2 : ∀ e ∈ S2.edges, e ∈ (S1.union S2).edges := by
    intro e he
    by_cases h1 : e ∈ S1.edges
    · exact List.mem_append_left _ h1
    · apply List.mem_append_right
      rw [List.mem_filter]
      exact ⟨he, by simp [h1]⟩
  have hToW : ∀ x ∈ (S1.union S2).verts, (S1.union S2).Reachable x w := by
    intro x hx
    change x ∈ S1.verts ++ S2.verts.filter (fun z => !decide (z ∈ S1.verts)) at hx
    rw [List.mem_append] at hx
    rcases hx with hx1 | hx2
    · exact (hC1 x hx1 w hw1).mono hSub1
    · rw [List.mem_filter] at hx2
      exact (hC2 x hx2.1 w hw2).mono hSub2
  intro x hx y hy
  exact (hToW x hx).trans (hToW y hy).symm

/-- Adding a single new edge `e` whose endpoints already lie in `S.verts`. -/
def addEdge {n m : Nat} {u v : Fin m → Fin n}
    (S : Subgraph n m u v) (e : Fin m)
    (hNotMem : e ∉ S.edges)
    (hu : u e ∈ S.verts) (hv : v e ∈ S.verts) : Subgraph n m u v where
  verts := S.verts
  edges := e :: S.edges
  hVertsNodup := S.hVertsNodup
  hEdgesNodup := List.nodup_cons.2 ⟨hNotMem, S.hEdgesNodup⟩
  hEndpoints := by
    intro e' he'
    rw [List.mem_cons] at he'
    rcases he' with rfl | hOld
    · exact ⟨hu, hv⟩
    · exact S.hEndpoints e' hOld

theorem addEdge_connected {n m : Nat} {u v : Fin m → Fin n}
    (S : Subgraph n m u v) (e : Fin m)
    (hNotMem : e ∉ S.edges) (hu : u e ∈ S.verts) (hv : v e ∈ S.verts)
    (hConn : S.Connected) :
    (S.addEdge e hNotMem hu hv).Connected := by
  intro x hx y hy
  exact (hConn x hx y hy).mono (fun _ he' => List.mem_cons_of_mem e he')

theorem union_addEdge_connected_of_bridge {n m : Nat} {u v : Fin m → Fin n}
    (S1 S2 : Subgraph n m u v)
    (hC1 : S1.Connected) (hC2 : S2.Connected)
    (e : Fin m) (hNotMem : e ∉ (S1.union S2).edges)
    (hu : u e ∈ (S1.union S2).verts) (hv : v e ∈ (S1.union S2).verts)
    (a b : Fin n) (ha : a ∈ S1.verts) (hb : b ∈ S2.verts)
    (hBridge : (u e = a ∧ v e = b) ∨ (u e = b ∧ v e = a)) :
    ((S1.union S2).addEdge e hNotMem hu hv).Connected := by
  let S := (S1.union S2).addEdge e hNotMem hu hv
  have hSub1 : ∀ e' ∈ S1.edges, e' ∈ S.edges :=
    fun e' he' => List.mem_cons_of_mem e (List.mem_append_left _ he')
  have hSub2 : ∀ e' ∈ S2.edges, e' ∈ S.edges := by
    intro e' he'
    apply List.mem_cons_of_mem e
    by_cases h1 : e' ∈ S1.edges
    · exact List.mem_append_left _ h1
    · apply List.mem_append_right
      rw [List.mem_filter]
      exact ⟨he', by simp [h1]⟩
  have hAB : S.Reachable a b :=
    Reachable.of_edge (List.mem_cons_self ..) hBridge
  have hToA : ∀ x ∈ S.verts, S.Reachable x a := by
    intro x hx
    change x ∈ S1.verts ++ S2.verts.filter (fun z => !decide (z ∈ S1.verts)) at hx
    rw [List.mem_append] at hx
    rcases hx with hx1 | hx2
    · exact (hC1 x hx1 a ha).mono hSub1
    · rw [List.mem_filter] at hx2
      exact ((hC2 x hx2.1 b hb).mono hSub2).trans hAB.symm
  intro x hx y hy
  exact (hToA x hx).trans (hToA y hy).symm

end Subgraph

/-! ### Part 3: General Cycle Proper-Subgraph Lemma (Used for Both Octagons and `C_12`) -/

/-- For any simple `d`-cycle (`d ≥ 1`) with injective vertices `w : Fin d → Fin n` and
    injective edges `f : Fin d → Fin m` where `f j` joins `w j` and `w ((j + 1) % d)`:
    if `A ⊆ V(C)` is non-empty, `B ⊆ E(C)` is closed under endpoints in `A`, and `B`
    misses at least one cycle edge `f k0`, then `B.length + 1 ≤ A.length`. -/
theorem cycle_proper_subgraph_edges_lt_verts {n m d : Nat} (hd : d ≥ 1)
    {u v : Fin m → Fin n}
    (w : Fin d → Fin n) (f : Fin d → Fin m)
    (hWInj : ∀ a b : Fin d, w a = w b → a = b)
    (_hFInj : ∀ a b : Fin d, f a = f b → a = b)
    (hCycleEnd : ∀ k : Fin d,
      let kNext : Fin d := ⟨(k.val + 1) % d, Nat.mod_lt _ (by omega)⟩
      (u (f k) = w k ∧ v (f k) = w kNext) ∨ (u (f k) = w kNext ∧ v (f k) = w k))
    (A : List (Fin n)) (B : List (Fin m))
    (_hANd : A.Nodup) (hBNd : B.Nodup)
    (hBSub : ∀ e ∈ B, ∃ k : Fin d, e = f k)
    (hBEnd : ∀ e ∈ B, u e ∈ A ∧ v e ∈ A)
    (k0 : Fin d) (hMiss : f k0 ∉ B)
    (hANonEmpty : ∃ k : Fin d, w k ∈ A) :
    B.length + 1 ≤ A.length := by
  -- Rotate the cycle so that the missing edge `f k0` sits at index `d - 1`.
  let rot (j : Nat) : Fin d := ⟨(k0.val + 1 + j) % d, Nat.mod_lt _ (by omega)⟩
  let P (j : Nat) : Bool := decide (w (rot j) ∈ A)
  let Q (j : Nat) : Bool := decide (f (rot j) ∈ B)
  have hRotNext : ∀ j < d - 1,
      ((rot j).val + 1) % d = (rot (j + 1)).val := by
    intro j _
    simp only [rot]
    have h1 : ((k0.val + 1 + j) % d + 1) % d = (k0.val + 1 + j + 1) % d := by
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    rw [h1]
    have h2 : k0.val + 1 + j + 1 = k0.val + 1 + (j + 1) := by omega
    rw [h2]
  have hRotLast : rot (d - 1) = k0 := by
    apply Fin.ext
    simp only [rot]
    have h1 : k0.val + 1 + (d - 1) = k0.val + d := by omega
    rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt k0.isLt]
  have hRotInj : ∀ a b : Fin d, rot a.val = rot b.val → a = b := by
    intro a b hEq
    have hVal : (k0.val + 1 + a.val) % d = (k0.val + 1 + b.val) % d :=
      congrArg Fin.val hEq
    exact Fin.ext (mod_add_cancel_left d (k0.val + 1) a.val b.val hd a.isLt b.isLt hVal)
  have hRotSurj : ∀ k : Fin d, ∃ j : Fin d, rot j.val = k := by
    intro k
    let jVal := (k.val + d - (k0.val + 1) % d) % d
    refine ⟨⟨jVal, Nat.mod_lt _ (by omega)⟩, ?_⟩
    apply Fin.ext
    simp only [rot, jVal]
    have hModK0 : (k0.val + 1) % d < d := Nat.mod_lt _ (by omega)
    have h1 : (k0.val + 1 + (k.val + d - (k0.val + 1) % d) % d) % d =
              ((k0.val + 1) % d + (k.val + d - (k0.val + 1) % d)) % d := by
      calc
        (k0.val + 1 + (k.val + d - (k0.val + 1) % d) % d) % d
            = ((k0.val + 1) % d + (k.val + d - (k0.val + 1) % d) % d % d) % d := Nat.add_mod _ _ _
        _ = ((k0.val + 1) % d + (k.val + d - (k0.val + 1) % d) % d) % d := by rw [Nat.mod_mod]
        _ = ((k0.val + 1) % d % d + (k.val + d - (k0.val + 1) % d) % d) % d := by rw [Nat.mod_mod]
        _ = ((k0.val + 1) % d + (k.val + d - (k0.val + 1) % d)) % d := (Nat.add_mod _ _ _).symm
    rw [h1]
    have h2 : (k0.val + 1) % d + (k.val + d - (k0.val + 1) % d) = k.val + d := by omega
    rw [h2, Nat.add_mod_right, Nat.mod_eq_of_lt k.isLt]
  -- Check path hypotheses for `n = d - 1`
  have hInc : ∀ j < d - 1, Q j = true → P j = true ∧ P (j + 1) = true := by
    intro j hj hQj
    simp only [Q, decide_eq_true_eq] at hQj
    have hEnd := hBEnd (f (rot j)) hQj
    have hCyc := hCycleEnd (rot j)
    have hNextEq : (⟨((rot j).val + 1) % d, Nat.mod_lt _ (by omega)⟩ : Fin d) = rot (j + 1) :=
      Fin.ext (hRotNext j hj)
    rw [hNextEq] at hCyc
    simp only [P, decide_eq_true_eq]
    rcases hCyc with ⟨hu, hv⟩ | ⟨hu, hv⟩
    · exact ⟨hu ▸ hEnd.1, hv ▸ hEnd.2⟩
    · exact ⟨hv ▸ hEnd.2, hu ▸ hEnd.1⟩
  have hNE : ∃ j ≤ d - 1, P j = true := by
    rcases hANonEmpty with ⟨k, hk⟩
    rcases hRotSurj k with ⟨j, hj⟩
    refine ⟨j.val, by omega, ?_⟩
    simp only [P, decide_eq_true_eq, hj]
    exact hk
  have hPath := path_edges_lt_verts (d - 1) P Q hInc hNE
  have hD1 : d - 1 + 1 = d := by omega
  rw [hD1] at hPath
  -- Relate `B.length ≤ countRange (d - 1) Q`
  have hBLe : B.length ≤ countRange (d - 1) Q := by
    have hQlast : Q (d - 1) = false := by
      simp only [Q, hRotLast, decide_eq_false_iff_not]
      exact hMiss
    have hCountEq : countRange d Q = countRange (d - 1) Q := by
      have : countRange (d - 1 + 1) Q = countRange (d - 1) Q := by
        rw [countRange_succ, hQlast]; simp
      rwa [hD1] at this
    rw [← hCountEq, countRange_eq_filter_finRange_length]
    let L := ((List.finRange d).filter (fun j => Q j.val)).map (fun j => f (rot j.val))
    have hLenL : L.length = ((List.finRange d).filter (fun j => Q j.val)).length :=
      List.length_map _
    rw [← hLenL]
    apply length_le_of_nodup_subset hBNd
    intro e he
    rcases hBSub e he with ⟨k, rfl⟩
    rcases hRotSurj k with ⟨j, hj⟩
    rw [List.mem_map]
    refine ⟨j, ?_, by rw [hj]⟩
    rw [List.mem_filter]
    refine ⟨List.mem_finRange j, ?_⟩
    simp only [Q, decide_eq_true_eq, hj]
    exact he
  -- Relate `countRange d P ≤ A.length`
  have hPLe : countRange d P ≤ A.length := by
    rw [countRange_eq_filter_finRange_length]
    let L := ((List.finRange d).filter (fun j => P j.val)).map (fun j => w (rot j.val))
    have hLenL : L.length = ((List.finRange d).filter (fun j => P j.val)).length :=
      List.length_map _
    rw [← hLenL]
    apply length_le_of_nodup_subset
    · apply nodup_map_of_inj
      · intro a _ b _ hEq
        exact hRotInj a b (hWInj _ _ hEq)
      · exact nodup_filter _ (List.nodup_finRange d)
    · intro x hx
      rw [List.mem_map] at hx
      rcases hx with ⟨j, hj, rfl⟩
      rw [List.mem_filter] at hj
      simp only [P, decide_eq_true_eq] at hj
      exact hj.2
  omega

/-- Corollary: for any simple `d`-cycle (`d ≥ 1`) that equals the entire graph
    (`numVerts = d`, `numEdges = d`), EVERY subgraph satisfies `|E| ≤ |V|`. -/
theorem cycle_full_graph_edges_le_verts {d : Nat} (hd : d ≥ 1)
    {u v : Fin d → Fin d}
    (w : Fin d → Fin d) (f : Fin d → Fin d)
    (hWInj : ∀ a b : Fin d, w a = w b → a = b)
    (hFInj : ∀ a b : Fin d, f a = f b → a = b)
    (hFSurj : ∀ e : Fin d, ∃ k : Fin d, e = f k)
    (hCycleEnd : ∀ k : Fin d,
      let kNext : Fin d := ⟨(k.val + 1) % d, Nat.mod_lt _ (by omega)⟩
      (u (f k) = w k ∧ v (f k) = w kNext) ∨ (u (f k) = w kNext ∧ v (f k) = w k))
    (S : Subgraph d d u v) :
    S.edges.length ≤ S.verts.length := by
  by_cases hAll : ∀ k : Fin d, f k ∈ S.edges
  · -- All `d` edges belong to `S.edges`, so all `d` vertices belong to `S.verts`
    have hVertsGe : d ≤ S.verts.length := by
      let L := (List.finRange d).map w
      have hLenL : L.length = d := by simp [L]
      have hLe : L.length ≤ S.verts.length := by
        apply length_le_of_nodup_subset
        · exact nodup_map_of_inj (fun a _ b _ h => hWInj a b h) (List.nodup_finRange d)
        · intro x hx
          rw [List.mem_map] at hx
          rcases hx with ⟨k, _, rfl⟩
          have hEnd := S.hEndpoints (f k) (hAll k)
          rcases hCycleEnd k with ⟨hu, _⟩ | ⟨_, hv⟩
          · exact hu ▸ hEnd.1
          · exact hv ▸ hEnd.2
      omega
    have hEdgesLe : S.edges.length ≤ d := by
      have hSub : ∀ e ∈ S.edges, e ∈ List.finRange d := fun e _ => List.mem_finRange e
      have h := length_le_of_nodup_subset S.hEdgesNodup hSub
      simpa using h
    omega
  · -- At least one edge `f k0` is missing from `S.edges`
    have hExMiss : ∃ k0 : Fin d, f k0 ∉ S.edges :=
      Classical.byContradiction fun hNo =>
        hAll fun k => Classical.byContradiction fun hNot => hNo ⟨k, hNot⟩
    rcases hExMiss with ⟨k0, hMiss⟩
    by_cases hVEmpty : S.verts = []
    · have hEEmpty : S.edges = [] := by
        cases hE : S.edges with
        | nil => rfl
        | cons e _ =>
          have hEnd := S.hEndpoints e (by rw [hE]; exact List.mem_cons_self ..)
          rw [hVEmpty] at hEnd
          cases hEnd.1
      simp [hVEmpty, hEEmpty]
    · -- `S.verts` is non-empty, and `w` is a bijection on `Fin d`
      have hWSurj : ∀ x : Fin d, ∃ k : Fin d, w k = x := by
        intro x
        exact Classical.byContradiction fun hNo => by
          let L := (List.finRange d).map w
          have hNotInL : x ∉ L := by
            intro hx
            rw [List.mem_map] at hx
            rcases hx with ⟨k, _, hk⟩
            exact hNo ⟨k, hk⟩
          have hNdL : L.Nodup :=
            nodup_map_of_inj (fun a _ b _ h => hWInj a b h) (List.nodup_finRange d)
          have hNdXL : (x :: L).Nodup := List.nodup_cons.2 ⟨hNotInL, hNdL⟩
          have hLe := length_le_of_nodup_subset hNdXL (fun y _ => List.mem_finRange y)
          simp [L] at hLe
          omega
      have hNE : ∃ k : Fin d, w k ∈ S.verts := by
        cases hV : S.verts with
        | nil => exact absurd hV hVEmpty
        | cons x _ =>
          rcases hWSurj x with ⟨k, hk⟩
          exact ⟨k, by rw [hk]; exact List.mem_cons_self ..⟩
      have hLt := cycle_proper_subgraph_edges_lt_verts hd w f hWInj hFInj hCycleEnd
        S.verts S.edges S.hVertsNodup S.hEdgesNodup
        (fun e _ => hFSurj e) S.hEndpoints k0 hMiss hNE
      omega

/-! ### Part 4: Embedded Cellular Core with Real Edge–Endpoint–Face Incidences + `(H16)` -/

/-- A `CellularCore` equipped with real underlying graph edges, endpoint incidences,
    two-sided face incidences, simple octagon boundaries (with NO simplicity assumption
    on long faces `d ≥ 12`), and Filković's `(H16)` subgraph sparsity property. -/
structure EmbeddedCellularCore extends CellularCore where
  /-- Endpoints of each undirected graph edge `e : Fin numEdges`. -/
  edgeU : Fin numEdges → Fin numVerts
  edgeV : Fin numEdges → Fin numVerts
  /-- No self-loops. -/
  hNoLoop : ∀ e, edgeU e ≠ edgeV e
  /-- Real underlying graph edge traversed by side `i` of face `fi`. -/
  sideEdge : (fi : Fin numFaces) → Fin (sides fi).length → Fin numEdges
  /-- Endpoint incidence: side `i` of face `fi` traverses `sideEdge fi i` between
      `vertAt fi i` and `vertAt fi (i + 1)` (in either orientation). -/
  hSideEndpoints : ∀ (fi : Fin numFaces) (i : Fin (sides fi).length),
    let e := sideEdge fi i
    let u := toCellularCore.vertAt fi i.val
    let v := toCellularCore.vertAt fi (i.val + 1)
    (edgeU e = u ∧ edgeV e = v) ∨ (edgeU e = v ∧ edgeV e = u)
  /-- Opposite-face incidence: the edge `sideEdge fi i` also lies on the boundary of
      the opposite face `oppAt fi i`. -/
  hSideOnOpp : ∀ (fi : Fin numFaces) (i : Fin (sides fi).length),
    ∃ j : Fin (sides (toCellularCore.oppAt fi i.val)).length,
      sideEdge (toCellularCore.oppAt fi i.val) j = sideEdge fi i
  /-- Two-sidedness (2-manifold incidence): an edge traversed by side `i` of face `fi`
      can appear on the boundary of a face `f` only if `f = fi` or `f = oppAt fi i`. -/
  hEdgeTwoSided : ∀ (fi : Fin numFaces) (i : Fin (sides fi).length)
      (f : Fin numFaces) (j : Fin (sides f).length),
    sideEdge f j = sideEdge fi i → f = fi ∨ f = toCellularCore.oppAt fi i.val
  /-- Simple boundary for octagons (`length = 8`): 8 distinct vertices and 8 distinct edges.
      Crucially, NO simplicity assumption is placed on long faces (`length ≥ 12`). -/
  hOctSimpleVerts : ∀ (h : Fin numFaces), (sides h).length = 8 →
    ∀ (a b : Fin (sides h).length),
      toCellularCore.vertAt h a.val = toCellularCore.vertAt h b.val → a = b
  hOctSimpleEdges : ∀ (h : Fin numFaces), (sides h).length = 8 →
    ∀ (a b : Fin (sides h).length),
      sideEdge h a = sideEdge h b → a = b
  /-- Filković's `(H16)` sparsity property: every connected subgraph on at most `16`
      vertices has at most as many edges as vertices (`|E| ≤ |V|`). -/
  hH16 : ∀ S : Subgraph numVerts numEdges edgeU edgeV,
    S.Connected → S.verts.length ≤ 16 → S.edges.length ≤ S.verts.length

namespace EmbeddedCellularCore

/-- Cyclic edge lookup on face `fi` at arbitrary index `i : Nat` (mod `(sides fi).length`). -/
def sideEdgeAt (E : EmbeddedCellularCore) (fi : Fin E.numFaces) (i : Nat) : Fin E.numEdges :=
  let d := (E.sides fi).length
  have hd : d > 0 := by have := (E.toCellularCore.hFaceEvenGe6 fi).1; omega
  E.sideEdge fi ⟨i % d, Nat.mod_lt i hd⟩

theorem sideEdgeAt_endpoints (E : EmbeddedCellularCore) (fi : Fin E.numFaces) (i : Nat) :
    let e := E.sideEdgeAt fi i
    let u := E.toCellularCore.vertAt fi i
    let v := E.toCellularCore.vertAt fi (i + 1)
    (E.edgeU e = u ∧ E.edgeV e = v) ∨ (E.edgeU e = v ∧ E.edgeV e = u) := by
  let d := (E.sides fi).length
  have hd : d > 0 := by have := (E.toCellularCore.hFaceEvenGe6 fi).1; omega
  have h := E.hSideEndpoints fi ⟨i % d, Nat.mod_lt i hd⟩
  have hU : E.toCellularCore.vertAt fi (i % d) = E.toCellularCore.vertAt fi i :=
    E.toCellularCore.vertAt_mod fi i
  have hV : E.toCellularCore.vertAt fi (i % d + 1) = E.toCellularCore.vertAt fi (i + 1) := by
    rw [← E.toCellularCore.vertAt_mod fi (i % d + 1), ← E.toCellularCore.vertAt_mod fi (i + 1)]
    congr 1
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
  simpa [sideEdgeAt, hU, hV] using h

theorem sideEdgeAt_on_opp (E : EmbeddedCellularCore) (fi : Fin E.numFaces) (i : Nat) :
    ∃ j : Fin (E.sides (E.toCellularCore.oppAt fi i)).length,
      E.sideEdge (E.toCellularCore.oppAt fi i) j = E.sideEdgeAt fi i := by
  have hd : (E.sides fi).length > 0 := by have := (E.toCellularCore.hFaceEvenGe6 fi).1; omega
  have hOpp : E.toCellularCore.oppAt fi (i % (E.sides fi).length) = E.toCellularCore.oppAt fi i :=
    E.toCellularCore.oppAt_mod fi i
  have h := E.hSideOnOpp fi ⟨i % (E.sides fi).length, Nat.mod_lt i hd⟩
  rw [hOpp] at h
  exact h

theorem sideEdgeAt_twoSided (E : EmbeddedCellularCore) (fi : Fin E.numFaces) (i : Nat)
    (f : Fin E.numFaces) (j : Fin (E.sides f).length)
    (hEq : E.sideEdge f j = E.sideEdgeAt fi i) :
    f = fi ∨ f = E.toCellularCore.oppAt fi i := by
  have hd : (E.sides fi).length > 0 := by have := (E.toCellularCore.hFaceEvenGe6 fi).1; omega
  have hOpp : E.toCellularCore.oppAt fi (i % (E.sides fi).length) = E.toCellularCore.oppAt fi i :=
    E.toCellularCore.oppAt_mod fi i
  have h := E.hEdgeTwoSided fi ⟨i % (E.sides fi).length, Nat.mod_lt i hd⟩ f j hEq
  rw [hOpp] at h
  exact h

/-! ### Part 5: Octagon Boundary Subgraphs -/

/-- Vertex list of an octagon face `h` (`8` distinct vertices). -/
def octVerts (E : EmbeddedCellularCore) (h : Fin E.numFaces) (_hh : (E.sides h).length = 8) :
    List (Fin E.numVerts) :=
  (List.finRange 8).map (fun k => E.toCellularCore.vertAt h k.val)

/-- Edge list of an octagon face `h` (`8` distinct edges). -/
def octEdges (E : EmbeddedCellularCore) (h : Fin E.numFaces) (hh : (E.sides h).length = 8) :
    List (Fin E.numEdges) :=
  (List.finRange 8).map (fun k => E.sideEdge h ⟨k.val, by omega⟩)

/-- The simple 8-cycle subgraph formed by the boundary of an octagon face `h`. -/
def octSubgraph (E : EmbeddedCellularCore) (h : Fin E.numFaces) (hh : (E.sides h).length = 8) :
    Subgraph E.numVerts E.numEdges E.edgeU E.edgeV where
  verts := E.octVerts h hh
  edges := E.octEdges h hh
  hVertsNodup := by
    apply nodup_map_of_inj _ (List.nodup_finRange 8)
    intro a _ b _ hEq
    have hFin : (⟨a.val, by omega⟩ : Fin (E.sides h).length) = ⟨b.val, by omega⟩ :=
      E.hOctSimpleVerts h hh ⟨a.val, by omega⟩ ⟨b.val, by omega⟩ hEq
    have hVal := congrArg Fin.val hFin
    exact Fin.ext hVal
  hEdgesNodup := by
    apply nodup_map_of_inj _ (List.nodup_finRange 8)
    intro a _ b _ hEq
    have hFin : (⟨a.val, by omega⟩ : Fin (E.sides h).length) = ⟨b.val, by omega⟩ :=
      E.hOctSimpleEdges h hh ⟨a.val, by omega⟩ ⟨b.val, by omega⟩ hEq
    have hVal := congrArg Fin.val hFin
    exact Fin.ext hVal
  hEndpoints := by
    intro e he
    rw [octEdges, List.mem_map] at he
    rcases he with ⟨k, _, rfl⟩
    have hEnd := E.hSideEndpoints h ⟨k.val, by omega⟩
    have hMemK : E.toCellularCore.vertAt h k.val ∈ E.octVerts h hh := by
      rw [octVerts, List.mem_map]
      exact ⟨k, List.mem_finRange k, rfl⟩
    have hMemNext : E.toCellularCore.vertAt h (k.val + 1) ∈ E.octVerts h hh := by
      rw [← E.toCellularCore.vertAt_mod h (k.val + 1), hh]
      rw [octVerts, List.mem_map]
      exact ⟨⟨(k.val + 1) % 8, Nat.mod_lt _ (by decide)⟩, List.mem_finRange _, rfl⟩
    rcases hEnd with ⟨hu, hv⟩ | ⟨hu, hv⟩
    · exact ⟨hu ▸ hMemK, hv ▸ hMemNext⟩
    · exact ⟨hu ▸ hMemNext, hv ▸ hMemK⟩

theorem octSubgraph_verts_len (E : EmbeddedCellularCore) (h : Fin E.numFaces)
    (hh : (E.sides h).length = 8) :
    (E.octSubgraph h hh).verts.length = 8 := by
  simp [octSubgraph, octVerts]

theorem octSubgraph_edges_len (E : EmbeddedCellularCore) (h : Fin E.numFaces)
    (hh : (E.sides h).length = 8) :
    (E.octSubgraph h hh).edges.length = 8 := by
  simp [octSubgraph, octEdges]

theorem octSubgraph_connected (E : EmbeddedCellularCore) (h : Fin E.numFaces)
    (hh : (E.sides h).length = 8) :
    (E.octSubgraph h hh).Connected := by
  let S := E.octSubgraph h hh
  have hReach0 : ∀ n : Nat, n < 8 →
      S.Reachable (E.toCellularCore.vertAt h 0) (E.toCellularCore.vertAt h n) := by
    intro n
    induction n with
    | zero => intro _; exact Subgraph.Reachable.refl _
    | succ k ih =>
      intro hk
      have hPrev := ih (by omega)
      have hEdgeMem : E.sideEdge h ⟨k, by omega⟩ ∈ S.edges := by
        change E.sideEdge h ⟨k, by omega⟩ ∈ E.octEdges h hh
        rw [octEdges, List.mem_map]
        exact ⟨⟨k, by omega⟩, List.mem_finRange _, rfl⟩
      have hStep : S.Reachable (E.toCellularCore.vertAt h k) (E.toCellularCore.vertAt h (k + 1)) :=
        Subgraph.Reachable.of_edge hEdgeMem (E.hSideEndpoints h ⟨k, by omega⟩)
      exact hPrev.trans hStep
  intro x hx y hy
  change x ∈ E.octVerts h hh at hx
  change y ∈ E.octVerts h hh at hy
  rw [octVerts, List.mem_map] at hx hy
  rcases hx with ⟨kx, _, rfl⟩
  rcases hy with ⟨ky, _, rfl⟩
  exact (hReach0 kx.val kx.isLt).symm.trans (hReach0 ky.val ky.isLt)

theorem mem_octSubgraph_edges_of_sideEdge (E : EmbeddedCellularCore) (h : Fin E.numFaces)
    (hh : (E.sides h).length = 8) (j : Fin (E.sides h).length) :
    E.sideEdge h j ∈ (E.octSubgraph h hh).edges := by
  change E.sideEdge h j ∈ E.octEdges h hh
  rw [octEdges, List.mem_map]
  exact ⟨⟨j.val, by omega⟩, List.mem_finRange _, rfl⟩

/-- Any side `(fi, t)` whose opposite face is an octagon `H` puts `sideEdgeAt fi t` in `E(H)`
    and BOTH `vertAt fi t` and `vertAt fi (t + 1)` in `V(H)`. -/
theorem side_on_oct_incidences (E : EmbeddedCellularCore) (fi : Fin E.numFaces) (t : Nat)
    (hH : (E.sides (E.toCellularCore.oppAt fi t)).length = 8) :
    let H := E.toCellularCore.oppAt fi t
    E.sideEdgeAt fi t ∈ (E.octSubgraph H hH).edges ∧
    E.toCellularCore.vertAt fi t ∈ (E.octSubgraph H hH).verts ∧
    E.toCellularCore.vertAt fi (t + 1) ∈ (E.octSubgraph H hH).verts := by
  let H := E.toCellularCore.oppAt fi t
  rcases E.sideEdgeAt_on_opp fi t with ⟨j, hj⟩
  have hEdge : E.sideEdgeAt fi t ∈ (E.octSubgraph H hH).edges := by
    rw [← hj]
    exact E.mem_octSubgraph_edges_of_sideEdge H hH j
  have hEnd := (E.octSubgraph H hH).hEndpoints (E.sideEdgeAt fi t) hEdge
  have hSide := E.sideEdgeAt_endpoints fi t
  rcases hSide with ⟨hu, hv⟩ | ⟨hu, hv⟩
  · exact ⟨hEdge, hu ▸ hEnd.1, hv ▸ hEnd.2⟩
  · exact ⟨hEdge, hv ▸ hEnd.2, hu ▸ hEnd.1⟩

/-- If `e = sideEdgeAt fi t` lies on an octagon `H'`, then `H' = fi` or `H' = oppAt fi t`.
    In particular, if `(sides fi).length ≥ 12` and `H' ≠ oppAt fi t`, then `e ∉ E(H')`. -/
theorem sideEdgeAt_not_mem_other_oct (E : EmbeddedCellularCore) (fi : Fin E.numFaces)
    (hLong : (E.sides fi).length ≥ 12) (t : Nat)
    (H' : Fin E.numFaces) (hH' : (E.sides H').length = 8)
    (hNeOpp : H' ≠ E.toCellularCore.oppAt fi t) :
    E.sideEdgeAt fi t ∉ (E.octSubgraph H' hH').edges := by
  intro hMem
  change E.sideEdgeAt fi t ∈ E.octEdges H' hH' at hMem
  rw [octEdges, List.mem_map] at hMem
  rcases hMem with ⟨k, _, hk⟩
  have hTwo := E.sideEdgeAt_twoSided fi t H' ⟨k.val, by omega⟩ hk
  rcases hTwo with rfl | hEqOpp
  · omega
  · exact hNeOpp hEqOpp

/-! ### Part 6: Unified Overlapping-Octagons Contradiction & the Three Cases of `hGap88` -/

/-- **Unified Overlapping-Octagons Lemma**:
    If two octagons `H` and `H'` share at least one vertex `w`, and `H` has at least one
    edge `e0` not in `H'`, then `H ∪ H'` is a connected subgraph on `≤ 15` vertices with
    `|E| ≥ |V| + 1`, contradicting `(H16)`.
    Handles ALL overlap patterns (1 shared vertex, 1 shared edge, multiple shared paths)
    uniformly via `cycle_proper_subgraph_edges_lt_verts`. -/
theorem two_octagons_sharing_vertex_contradiction (E : EmbeddedCellularCore)
    (H H' : Fin E.numFaces) (hH : (E.sides H).length = 8) (hH' : (E.sides H').length = 8)
    (w : Fin E.numVerts)
    (hwH : w ∈ (E.octSubgraph H hH).verts) (hwH' : w ∈ (E.octSubgraph H' hH').verts)
    (e0 : Fin E.numEdges)
    (he0H : e0 ∈ (E.octSubgraph H hH).edges) (he0NotH' : e0 ∉ (E.octSubgraph H' hH').edges) :
    False := by
  let SH := E.octSubgraph H hH
  let SH' := E.octSubgraph H' hH'
  let U := SH.union SH'
  have hConn : U.Connected :=
    Subgraph.union_connected_of_shared_vertex SH SH'
      (E.octSubgraph_connected H hH) (E.octSubgraph_connected H' hH') w hwH hwH'
  let Vint := SH.verts.filter (fun x => decide (x ∈ SH'.verts))
  let Eint := SH.edges.filter (fun e => decide (e ∈ SH'.edges))
  -- Exact union cardinalities via `filter_length_eq_of_nodup_symm` and `length_filter_add_not`
  have hVLen : U.verts.length + Vint.length = 16 := by
    have hSymm : (SH'.verts.filter (fun x => decide (x ∈ SH.verts))).length = Vint.length :=
      filter_length_eq_of_nodup_symm SH'.hVertsNodup SH.hVertsNodup
    have hPart := length_filter_add_not (fun x => decide (x ∈ SH.verts)) SH'.verts
    have hU : U.verts.length = SH.verts.length +
        (SH'.verts.filter (fun x => !decide (x ∈ SH.verts))).length := List.length_append
    have h1 : SH.verts.length = 8 := E.octSubgraph_verts_len H hH
    have h2 : SH'.verts.length = 8 := E.octSubgraph_verts_len H' hH'
    omega
  have hELen : U.edges.length + Eint.length = 16 := by
    have hSymm : (SH'.edges.filter (fun e => decide (e ∈ SH.edges))).length = Eint.length :=
      filter_length_eq_of_nodup_symm SH'.hEdgesNodup SH.hEdgesNodup
    have hPart := length_filter_add_not (fun e => decide (e ∈ SH.edges)) SH'.edges
    have hU : U.edges.length = SH.edges.length +
        (SH'.edges.filter (fun e => !decide (e ∈ SH.edges))).length := List.length_append
    have h1 : SH.edges.length = 8 := E.octSubgraph_edges_len H hH
    have h2 : SH'.edges.length = 8 := E.octSubgraph_edges_len H' hH'
    omega
  -- `w ∈ Vint` implies `Vint.length ≥ 1`, so `U.verts.length ≤ 15 ≤ 16`
  have hwInt : w ∈ Vint := by
    rw [List.mem_filter, decide_eq_true_eq]
    exact ⟨hwH, hwH'⟩
  have hVintGe1 : Vint.length ≥ 1 := by
    cases hV : Vint with
    | nil => rw [hV] at hwInt; cases hwInt
    | cons _ _ => simp
  have hUVertsLe16 : U.verts.length ≤ 16 := by omega
  -- Apply `cycle_proper_subgraph_edges_lt_verts` to `H` with `A = Vint`, `B = Eint`
  let wMap : Fin 8 → Fin E.numVerts := fun k => E.toCellularCore.vertAt H k.val
  let fMap : Fin 8 → Fin E.numEdges := fun k => E.sideEdge H ⟨k.val, by omega⟩
  have hWInj : ∀ a b : Fin 8, wMap a = wMap b → a = b := by
    intro a b hEq
    have hFin := E.hOctSimpleVerts H hH ⟨a.val, by omega⟩ ⟨b.val, by omega⟩ hEq
    have hVal := congrArg Fin.val hFin
    exact Fin.ext hVal
  have hFInj : ∀ a b : Fin 8, fMap a = fMap b → a = b := by
    intro a b hEq
    have hFin := E.hOctSimpleEdges H hH ⟨a.val, by omega⟩ ⟨b.val, by omega⟩ hEq
    have hVal := congrArg Fin.val hFin
    exact Fin.ext hVal
  have hCycleEnd : ∀ k : Fin 8,
      let kNext : Fin 8 := ⟨(k.val + 1) % 8, Nat.mod_lt _ (by decide)⟩
      (E.edgeU (fMap k) = wMap k ∧ E.edgeV (fMap k) = wMap kNext) ∨
      (E.edgeU (fMap k) = wMap kNext ∧ E.edgeV (fMap k) = wMap k) := by
    intro k
    have h := E.hSideEndpoints H ⟨k.val, by omega⟩
    have hMod : E.toCellularCore.vertAt H (k.val + 1) =
        E.toCellularCore.vertAt H ((k.val + 1) % 8) := by
      rw [← E.toCellularCore.vertAt_mod H (k.val + 1), hH]
    simpa [wMap, fMap, hMod] using h
  -- Extract `k0 : Fin 8` with `fMap k0 = e0` (so `fMap k0 ∉ Eint`)
  have he0Map : ∃ k0 : Fin 8, fMap k0 = e0 := by
    change e0 ∈ E.octEdges H hH at he0H
    rw [octEdges, List.mem_map] at he0H
    rcases he0H with ⟨k0, _, hk0⟩
    exact ⟨k0, hk0⟩
  rcases he0Map with ⟨k0, hk0⟩
  have hMiss : fMap k0 ∉ Eint := by
    intro hMem
    rw [List.mem_filter, decide_eq_true_eq, hk0] at hMem
    exact he0NotH' hMem.2
  have hNE : ∃ k : Fin 8, wMap k ∈ Vint := by
    change w ∈ E.octVerts H hH at hwH
    rw [octVerts, List.mem_map] at hwH
    rcases hwH with ⟨k, _, hk⟩
    refine ⟨k, ?_⟩
    have hEq : wMap k = w := hk
    rw [hEq]
    exact hwInt
  have hBSub : ∀ e ∈ Eint, ∃ k : Fin 8, e = fMap k := by
    intro e he
    rw [List.mem_filter] at he
    have heH : e ∈ E.octEdges H hH := he.1
    rw [octEdges, List.mem_map] at heH
    rcases heH with ⟨k, _, hk⟩
    exact ⟨k, hk.symm⟩
  have hBEnd : ∀ e ∈ Eint, E.edgeU e ∈ Vint ∧ E.edgeV e ∈ Vint := by
    intro e he
    rw [List.mem_filter, decide_eq_true_eq] at he
    have h1 := SH.hEndpoints e he.1
    have h2 := SH'.hEndpoints e he.2
    constructor
    · rw [List.mem_filter, decide_eq_true_eq]; exact ⟨h1.1, h2.1⟩
    · rw [List.mem_filter, decide_eq_true_eq]; exact ⟨h1.2, h2.2⟩
  have hForest := cycle_proper_subgraph_edges_lt_verts (by decide : 8 ≥ 1)
    wMap fMap hWInj hFInj hCycleEnd Vint Eint
    (nodup_filter _ SH.hVertsNodup) (nodup_filter _ SH.hEdgesNodup)
    hBSub hBEnd k0 hMiss hNE
  have hH16 := E.hH16 U hConn hUVertsLe16
  omega

/-- **Case 1 of `hGap88` (`k = 1`, distinct octagon `H' ≠ H` at `i + 1`)**:
    `H = oppAt fi i` and `H' = oppAt fi (i + 1)` share the corner vertex `vertAt fi (i + 1)`
    and `e_i ∈ E(H) \ E(H')`, contradicting `(H16)` on `H ∪ H'` (`|V| ≤ 15`). -/
theorem case1_distinct_adj_octagons (E : EmbeddedCellularCore)
    (fi : Fin E.numFaces) (hLong : (E.sides fi).length ≥ 12) (i : Nat)
    (hOpp8 : E.toCellularCore.oppLenAt fi i = 8)
    (hTrans : E.toCellularCore.oppAt fi i ≠ E.toCellularCore.oppAt fi (i + 1))
    (hNext8 : E.toCellularCore.oppLenAt fi (i + 1) = 8) :
    False := by
  let H := E.toCellularCore.oppAt fi i
  let H' := E.toCellularCore.oppAt fi (i + 1)
  have hIncH := E.side_on_oct_incidences fi i hOpp8
  have hIncH' := E.side_on_oct_incidences fi (i + 1) hNext8
  have hNotMem : E.sideEdgeAt fi i ∉ (E.octSubgraph H' hNext8).edges :=
    E.sideEdgeAt_not_mem_other_oct fi hLong i H' hNext8 hTrans.symm
  exact E.two_octagons_sharing_vertex_contradiction H H' hOpp8 hNext8
    (E.toCellularCore.vertAt fi (i + 1)) hIncH.2.2 hIncH'.2.1
    (E.sideEdgeAt fi i) hIncH.1 hNotMem

/-- **Case 2 of `hGap88` (`k = 2`, distinct octagon `H' ≠ H` at `i + 2`)**:
    Either `H` and `H'` share a vertex (contradicting `(H16)` on `≤ 15` vertices), or they are
    vertex-disjoint and joined by the bridge edge `e_{i+1}` (contradicting `(H16)` on `H ∪ H' ∪ {e_{i+1}}`
    with `|V| = 16`, `|E| = 17`). -/
theorem case2_distinct_gap1_octagons (E : EmbeddedCellularCore)
    (fi : Fin E.numFaces) (hLong : (E.sides fi).length ≥ 12) (i : Nat)
    (hOpp8 : E.toCellularCore.oppLenAt fi i = 8)
    (hOpp2_8 : E.toCellularCore.oppLenAt fi (i + 2) = 8)
    (hNe : E.toCellularCore.oppAt fi i ≠ E.toCellularCore.oppAt fi (i + 2)) :
    False := by
  let H := E.toCellularCore.oppAt fi i
  let H' := E.toCellularCore.oppAt fi (i + 2)
  let SH := E.octSubgraph H hOpp8
  let SH' := E.octSubgraph H' hOpp2_8
  have hIncH := E.side_on_oct_incidences fi i hOpp8
  have hIncH' := E.side_on_oct_incidences fi (i + 2) hOpp2_8
  by_cases hShare : ∃ w, w ∈ SH.verts ∧ w ∈ SH'.verts
  · -- Subcase 2a: `H` and `H'` share a vertex -> overlapping-octagons contradiction (`|V| ≤ 15`)
    rcases hShare with ⟨w, hwH, hwH'⟩
    have hNotMem : E.sideEdgeAt fi i ∉ SH'.edges :=
      E.sideEdgeAt_not_mem_other_oct fi hLong i H' hOpp2_8 hNe.symm
    exact E.two_octagons_sharing_vertex_contradiction H H' hOpp8 hOpp2_8 w hwH hwH'
      (E.sideEdgeAt fi i) hIncH.1 hNotMem
  · -- Subcase 2b: `H` and `H'` are vertex-disjoint -> bridge `e_{i+1}` gives `|V| = 16, |E| = 17`
    have hDisjV : ∀ w ∈ SH.verts, w ∉ SH'.verts := fun w hw1 hw2 => hShare ⟨w, hw1, hw2⟩
    have hDisjE : ∀ e ∈ SH.edges, e ∉ SH'.edges := by
      intro e he1 he2
      exact hDisjV (E.edgeU e) (SH.hEndpoints e he1).1 (SH'.hEndpoints e he2).1
    let eMid := E.sideEdgeAt fi (i + 1)
    let a := E.toCellularCore.vertAt fi (i + 1)
    let b := E.toCellularCore.vertAt fi (i + 2)
    have ha : a ∈ SH.verts := hIncH.2.2
    have hb : b ∈ SH'.verts := hIncH'.2.1
    have hBridge : (E.edgeU eMid = a ∧ E.edgeV eMid = b) ∨ (E.edgeU eMid = b ∧ E.edgeV eMid = a) :=
      E.sideEdgeAt_endpoints fi (i + 1)
    let U := SH.union SH'
    have hNotInSH : eMid ∉ SH.edges := by
      intro hMem
      have hEnd := SH.hEndpoints eMid hMem
      rcases hBridge with ⟨_, hv⟩ | ⟨hu, _⟩
      · exact hDisjV b (hv ▸ hEnd.2) hb
      · exact hDisjV b (hu ▸ hEnd.1) hb
    have hNotInSH' : eMid ∉ SH'.edges := by
      intro hMem
      have hEnd := SH'.hEndpoints eMid hMem
      rcases hBridge with ⟨hu, _⟩ | ⟨_, hv⟩
      · exact hDisjV a ha (hu ▸ hEnd.1)
      · exact hDisjV a ha (hv ▸ hEnd.2)
    have hNotInU : eMid ∉ U.edges := by
      intro hMem
      change eMid ∈ SH.edges ++ SH'.edges.filter (fun e => !decide (e ∈ SH.edges)) at hMem
      rw [List.mem_append] at hMem
      rcases hMem with h1 | h2
      · exact hNotInSH h1
      · rw [List.mem_filter] at h2
        exact hNotInSH' h2.1
    have haU : a ∈ U.verts := List.mem_append_left _ ha
    have hbU : b ∈ U.verts := by
      apply List.mem_append_right
      rw [List.mem_filter]
      have hbNotSH : b ∉ SH.verts := fun h => hDisjV b h hb
      exact ⟨hb, by simp [hbNotSH]⟩
    have huU : E.edgeU eMid ∈ U.verts := by
      rcases hBridge with ⟨hu, _⟩ | ⟨hu, _⟩
      · exact hu ▸ haU
      · exact hu ▸ hbU
    have hvU : E.edgeV eMid ∈ U.verts := by
      rcases hBridge with ⟨_, hv⟩ | ⟨_, hv⟩
      · exact hv ▸ hbU
      · exact hv ▸ haU
    let S := U.addEdge eMid hNotInU huU hvU
    have hConn : S.Connected :=
      Subgraph.union_addEdge_connected_of_bridge SH SH'
        (E.octSubgraph_connected H hOpp8) (E.octSubgraph_connected H' hOpp2_8)
        eMid hNotInU huU hvU a b ha hb hBridge
    -- `V(S) = V(H) ⊔ V(H')` has size `16`; `E(S) = {eMid} ⊔ E(H) ⊔ E(H')` has size `17`
    have hFilterV : SH'.verts.filter (fun x => !decide (x ∈ SH.verts)) = SH'.verts := by
      apply List.filter_eq_self.2
      intro x hx
      have hNot : x ∉ SH.verts := fun h => hDisjV x h hx
      simp [hNot]
    have hFilterE : SH'.edges.filter (fun e => !decide (e ∈ SH.edges)) = SH'.edges := by
      apply List.filter_eq_self.2
      intro e he
      have hNot : e ∉ SH.edges := fun h => hDisjE e h he
      simp [hNot]
    have hVLen : S.verts.length = 16 := by
      change (SH.verts ++ SH'.verts.filter (fun x => !decide (x ∈ SH.verts))).length = 16
      rw [hFilterV, List.length_append, E.octSubgraph_verts_len H hOpp8, E.octSubgraph_verts_len H' hOpp2_8]
    have hELen : S.edges.length = 17 := by
      change (eMid :: (SH.edges ++ SH'.edges.filter (fun e => !decide (e ∈ SH.edges)))).length = 17
      rw [List.length_cons, hFilterE, List.length_append,
        E.octSubgraph_edges_len H hOpp8, E.octSubgraph_edges_len H' hOpp2_8]
    have hH16 := E.hH16 S hConn (by omega)
    omega

/-- **Case 3 of `hGap88` (`k = 2`, same octagon `H' = H` returning at `i + 2`)**:
    `e_{i+1}` has both endpoints `vertAt fi (i + 1)` and `vertAt fi (i + 2)` in `V(H)`, and
    `e_{i+1} ∉ E(H)` by two-sidedness (`fi ≠ H` since `d ≥ 12 ≠ 8`, and `oppAt fi (i + 1) ≠ H`
    by run-end). Thus `H ∪ {e_{i+1}}` is connected with `|V| = 8` and `|E| = 9`,
    contradicting `(H16)`. -/
theorem case3_same_octagon_chord (E : EmbeddedCellularCore)
    (fi : Fin E.numFaces) (hLong : (E.sides fi).length ≥ 12) (i : Nat)
    (hOpp8 : E.toCellularCore.oppLenAt fi i = 8)
    (hTrans : E.toCellularCore.oppAt fi i ≠ E.toCellularCore.oppAt fi (i + 1))
    (hSame : E.toCellularCore.oppAt fi (i + 2) = E.toCellularCore.oppAt fi i) :
    False := by
  let H := E.toCellularCore.oppAt fi i
  let SH := E.octSubgraph H hOpp8
  have hIncH := E.side_on_oct_incidences fi i hOpp8
  have hOpp2_8 : E.toCellularCore.oppLenAt fi (i + 2) = 8 := by
    unfold CellularCore.oppLenAt
    rw [hSame]
    exact hOpp8
  have hIncH2 := E.side_on_oct_incidences fi (i + 2) hOpp2_8
  have ha : E.toCellularCore.vertAt fi (i + 1) ∈ SH.verts := hIncH.2.2
  have hb : E.toCellularCore.vertAt fi (i + 2) ∈ SH.verts := by
    have h := hIncH2.2.1
    simpa [SH, H, hSame] using h
  let eMid := E.sideEdgeAt fi (i + 1)
  have hNotMem : eMid ∉ SH.edges :=
    E.sideEdgeAt_not_mem_other_oct fi hLong (i + 1) H hOpp8 hTrans
  have hMidEnd := E.sideEdgeAt_endpoints fi (i + 1)
  have hu : E.edgeU eMid ∈ SH.verts := by
    rcases hMidEnd with ⟨hu, _⟩ | ⟨hu, _⟩
    · exact hu ▸ ha
    · exact hu ▸ hb
  have hv : E.edgeV eMid ∈ SH.verts := by
    rcases hMidEnd with ⟨_, hv⟩ | ⟨_, hv⟩
    · exact hv ▸ hb
    · exact hv ▸ ha
  let S := SH.addEdge eMid hNotMem hu hv
  have hConn : S.Connected :=
    Subgraph.addEdge_connected SH eMid hNotMem hu hv (E.octSubgraph_connected H hOpp8)
  have hVLen : S.verts.length = 8 := E.octSubgraph_verts_len H hOpp8
  have hELen : S.edges.length = 9 := by
    change (eMid :: SH.edges).length = 9
    rw [List.length_cons, E.octSubgraph_edges_len H hOpp8]
  have hH16 := E.hH16 S hConn (by omega)
  omega

/-- **Main Theorem (`hGap88` from Real Incidences + `(H16)`)**:
    Matches the exact signature of `ThrackleCellularCore.hGap88` without assuming the long
    face `fi` is simple. -/
theorem embedded_hGap88 (E : EmbeddedCellularCore) :
    ∀ (fi : Fin E.numFaces), (E.sides fi).length ≥ 12 →
      ∀ i, E.toCellularCore.oppLenAt fi i = 8 →
        E.toCellularCore.oppAt fi i ≠ E.toCellularCore.oppAt fi (i + 1) →
        ∀ k, 1 ≤ k → k ≤ 2 → E.toCellularCore.oppLenAt fi (i + k) ≠ 8 := by
  intro fi hLong i hOpp8 hTrans k hk1 hk2 hOppK8
  have hkCases : k = 1 ∨ k = 2 := by omega
  rcases hkCases with rfl | rfl
  · exact E.case1_distinct_adj_octagons fi hLong i hOpp8 hTrans hOppK8
  · by_cases hSame : E.toCellularCore.oppAt fi (i + 2) = E.toCellularCore.oppAt fi i
    · exact E.case3_same_octagon_chord fi hLong i hOpp8 hTrans hSame
    · exact E.case2_distinct_gap1_octagons fi hLong i hOpp8 hOppK8 (Ne.symm hSame)

end EmbeddedCellularCore

/-! ### Part 7: Constructive Non-Vacuity Witness (`C_12` Embedded on $S^2$) -/

private def cycle12EdgeU (e : Fin 12) : Fin 12 := e
private def cycle12EdgeV (e : Fin 12) : Fin 12 := ⟨(e.val + 1) % 12, Nat.mod_lt _ (by decide)⟩

private theorem cycle12_sides_len (fi : Fin cycle12CellularCore.numFaces) :
    (cycle12CellularCore.sides fi).length = 12 := by
  revert fi; decide

private def cycle12SideEdge (fi : Fin cycle12CellularCore.numFaces)
    (i : Fin (cycle12CellularCore.sides fi).length) : Fin cycle12CellularCore.numEdges :=
  ⟨i.val, by
    have h1 := cycle12_sides_len fi
    have h2 := i.isLt
    have h3 : cycle12CellularCore.numEdges = 12 := rfl
    omega⟩

private theorem cycle12_hNoLoop : ∀ e : Fin 12, cycle12EdgeU e ≠ cycle12EdgeV e := by
  decide

private theorem cycle12_hSideEndpoints :
    ∀ (fi : Fin cycle12CellularCore.numFaces) (i : Fin (cycle12CellularCore.sides fi).length),
      let e := cycle12SideEdge fi i
      let u := cycle12CellularCore.vertAt fi i.val
      let v := cycle12CellularCore.vertAt fi (i.val + 1)
      (cycle12EdgeU e = u ∧ cycle12EdgeV e = v) ∨ (cycle12EdgeU e = v ∧ cycle12EdgeV e = u) := by
  intro fi i
  left
  have hAll : ∀ (f : Fin cycle12CellularCore.numFaces) (k : Fin 12),
      (cycle12EdgeU k).val = (cycle12CellularCore.vertAt f k.val).val ∧
      (cycle12EdgeV k).val = (cycle12CellularCore.vertAt f (k.val + 1)).val := by decide
  have h := hAll fi (cycle12SideEdge fi i)
  exact ⟨Fin.ext h.1, Fin.ext h.2⟩

private theorem cycle12_hSideOnOpp :
    ∀ (fi : Fin cycle12CellularCore.numFaces) (i : Fin (cycle12CellularCore.sides fi).length),
      ∃ j : Fin (cycle12CellularCore.sides (cycle12CellularCore.oppAt fi i.val)).length,
        cycle12SideEdge (cycle12CellularCore.oppAt fi i.val) j = cycle12SideEdge fi i := by
  intro fi i
  have hLt : i.val < (cycle12CellularCore.sides (cycle12CellularCore.oppAt fi i.val)).length := by
    have h1 := cycle12_sides_len fi
    have h2 := cycle12_sides_len (cycle12CellularCore.oppAt fi i.val)
    have h3 := i.isLt
    omega
  exact ⟨⟨i.val, hLt⟩, rfl⟩

private theorem cycle12_hEdgeTwoSided :
    ∀ (fi : Fin cycle12CellularCore.numFaces) (i : Fin (cycle12CellularCore.sides fi).length)
      (f : Fin cycle12CellularCore.numFaces) (j : Fin (cycle12CellularCore.sides f).length),
      cycle12SideEdge f j = cycle12SideEdge fi i →
      f = fi ∨ f = cycle12CellularCore.oppAt fi i.val := by
  intro fi i f _ _
  have hTwo : ∀ (a b : Fin cycle12CellularCore.numFaces) (k : Fin 12),
      b = a ∨ b = cycle12CellularCore.oppAt a k.val := by decide
  exact hTwo fi f (cycle12SideEdge fi i)

private theorem cycle12_hH16 :
    ∀ S : Subgraph 12 12 cycle12EdgeU cycle12EdgeV,
      S.Connected → S.verts.length ≤ 16 → S.edges.length ≤ S.verts.length := by
  intro S _ _
  exact cycle_full_graph_edges_le_verts (by decide : 12 ≥ 1)
    (fun k => k) (fun k => k)
    (fun _ _ h => h) (fun _ _ h => h) (fun e => ⟨e, rfl⟩)
    (fun k => Or.inl ⟨rfl, rfl⟩) S

/-- Concrete constructive witness showing `EmbeddedCellularCore` is non-vacuous:
    the 12-cycle `C_12` embedded on `S^2` with genuine edge–endpoint–face incidences
    and machine-checked `(H16)`. -/
def cycle12EmbeddedCore : EmbeddedCellularCore where
  toCellularCore := cycle12CellularCore
  edgeU := cycle12EdgeU
  edgeV := cycle12EdgeV
  hNoLoop := cycle12_hNoLoop
  sideEdge := cycle12SideEdge
  hSideEndpoints := cycle12_hSideEndpoints
  hSideOnOpp := cycle12_hSideOnOpp
  hEdgeTwoSided := cycle12_hEdgeTwoSided
  hOctSimpleVerts := fun h hh => by have := cycle12_sides_len h; omega
  hOctSimpleEdges := fun h hh => by have := cycle12_sides_len h; omega
  hH16 := cycle12_hH16

theorem embeddedCellularCore_nonvacuous :
    ∃ E : EmbeddedCellularCore, E.chi ≥ 2 :=
  ⟨cycle12EmbeddedCore, by decide⟩

end Db666

#print axioms Db666.cycle_proper_subgraph_edges_lt_verts
#print axioms Db666.EmbeddedCellularCore.two_octagons_sharing_vertex_contradiction
#print axioms Db666.EmbeddedCellularCore.case1_distinct_adj_octagons
#print axioms Db666.EmbeddedCellularCore.case2_distinct_gap1_octagons
#print axioms Db666.EmbeddedCellularCore.case3_same_octagon_chord
#print axioms Db666.EmbeddedCellularCore.embedded_hGap88
#print axioms Db666.cycle12EmbeddedCore
#print axioms Db666.embeddedCellularCore_nonvacuous

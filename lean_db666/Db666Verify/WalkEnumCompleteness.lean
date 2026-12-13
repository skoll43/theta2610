import Db666Verify.Orbit8Partition
import Db666Verify.ThrackleGraph

/-!
# WalkEnumCompleteness: Dual-Walk Enumeration Completeness & `ProofTree` Integration

Formally verifies the exhaustiveness and soundness of the finite dual-walk enumeration
engine used across the `DB(6,6,6)` thrackle refutation pipeline (`0 sorry`, `0` custom
axioms, `0 native_decide`, `0` warnings):

1. **Finite Walk Enumeration Completeness & Soundness (`enumWalks_complete`,
   `enumWalks_sound`, `enumWalks_iff`)**:
   Proves that the generic depth-`k` branching enumerator `enumWalks` produces the
   exact set of states reachable in `k` steps (`WalkReachable`).
2. **Thrackle Cross-Once Walk Filter Completeness (`filtered_enum_complete`,
   `thrackleStep_enum_complete`, `thrackleStep_crossed_length`, `thrackleStep_crossed_nodup`)**:
   Models the Conway thrackle cross-once filter (`ThrackleWalkState`, `thrackleStep`)
   over $C_1$ faces and proves that every locally valid realization walk survives the
   filter, appears in the enumerated list, has exact crossing count `k`, and crosses
   no $C_1$ edge twice.
3. **List-Partition & `ProofTree` Bridge (`list_cover_closed`, `ProofTree.ofListCover`,
   `ProofTree.ofWalkEnum`, `ProofTree.ofFilteredWalkEnum`)**:
   Lifts any exhaustive `enumWalks` cover directly into `ProofTree P` (via
   `ProofTree.split` over `Fin ws.length`), so closing every enumerated walk
   `p1/p2/p3/p4` closes the parent branch in Lean's kernel.
4. **DB(6,6,6) Bridge/Cycle Walk Depth Bridge (`db666_c1_crossing_depths`)**:
   Connects directly to `ThrackleGraph.db666_thrackle_crossing_counts` to certify
   that $p_1$ (`e = 6`) has exact $C_1$-crossing depth `4` while every subsequent
   non-$C_1$ edge (`e ∈ 7..17`: $p_2..p_6$ and the 6 edges of $C_2$) has exact
   $C_1$-crossing depth `6`.
-/

namespace Db666

/-! ## 1. Finite Walk Enumeration Completeness & Soundness -/

/--
Generic depth-`k` dual-walk enumerator: starting from `s`, iteratively expands
`nextStates` for `k` branching steps and collects all resulting states.
-/
def enumWalks {State : Type} (nextStates : State → List State) : Nat → State → List State
  | 0, s => [s]
  | k + 1, s => (nextStates s).flatMap (enumWalks nextStates k)

/--
Inductive `k`-step reachability relation for a branching transition function `nextStates`:
- `zero`: `s` is reachable from `s` in `0` steps.
- `step`: if `s1 ∈ nextStates s0` and `s` is reachable from `s1` in `k` steps, then
  `s` is reachable from `s0` in `k + 1` steps.
-/
inductive WalkReachable {State : Type} (nextStates : State → List State) :
    Nat → State → State → Prop where
  | zero (s : State) : WalkReachable nextStates 0 s s
  | step {k : Nat} {s0 s1 s : State}
      (h_step : s1 ∈ nextStates s0)
      (h_rest : WalkReachable nextStates k s1 s) :
      WalkReachable nextStates (k + 1) s0 s

/--
**Theorem 1 (Completeness of `enumWalks`):**
Every state reachable from `s0` in `k` steps via `nextStates` appears in
`enumWalks nextStates k s0`.
-/
theorem enumWalks_complete {State : Type} (nextStates : State → List State) :
    ∀ (k : Nat) (s0 s : State),
      WalkReachable nextStates k s0 s → s ∈ enumWalks nextStates k s0 := by
  intro k s0 s hreach
  induction hreach with
  | zero s =>
    simp [enumWalks]
  | step h_step _ ih =>
    simp only [enumWalks, List.mem_flatMap]
    exact ⟨_, h_step, ih⟩

/--
**Theorem 2 (Soundness of `enumWalks`):**
Every state appearing in `enumWalks nextStates k s0` is reachable from `s0` in `k` steps.
-/
theorem enumWalks_sound {State : Type} (nextStates : State → List State) :
    ∀ (k : Nat) (s0 s : State),
      s ∈ enumWalks nextStates k s0 → WalkReachable nextStates k s0 s := by
  intro k
  induction k with
  | zero =>
    intro s0 s hmem
    simp only [enumWalks, List.mem_singleton] at hmem
    subst hmem
    exact WalkReachable.zero s
  | succ k ih =>
    intro s0 s hmem
    simp only [enumWalks, List.mem_flatMap] at hmem
    obtain ⟨s1, hs1, hrest⟩ := hmem
    exact WalkReachable.step hs1 (ih s1 s hrest)

/-- Exact characterization: membership in `enumWalks` is equivalent to `WalkReachable`. -/
theorem enumWalks_iff {State : Type} (nextStates : State → List State)
    (k : Nat) (s0 s : State) :
    s ∈ enumWalks nextStates k s0 ↔ WalkReachable nextStates k s0 s :=
  ⟨enumWalks_sound nextStates k s0 s, enumWalks_complete nextStates k s0 s⟩

/-! ## 2. Thrackle Cross-Once Walk Filter Completeness -/

/-- Filtered transition function keeping only successors satisfying `validStep s s'`. -/
def filteredStep {State : Type} (rawStep : State → List State)
    (validStep : State → State → Bool) (s : State) : List State :=
  (rawStep s).filter (validStep s)

/--
Inductive `k`-step reachability along `rawStep` where every individual transition
`(s0, s1)` satisfies the local validity predicate `validStep s0 s1 = true`.
-/
inductive ValidWalkReachable {State : Type}
    (rawStep : State → List State) (validStep : State → State → Bool) :
    Nat → State → State → Prop where
  | zero (s : State) : ValidWalkReachable rawStep validStep 0 s s
  | step {k : Nat} {s0 s1 s : State}
      (h_raw : s1 ∈ rawStep s0)
      (h_valid : validStep s0 s1 = true)
      (h_rest : ValidWalkReachable rawStep validStep k s1 s) :
      ValidWalkReachable rawStep validStep (k + 1) s0 s

/--
**Theorem 3 (Filtered Walk Enumeration Completeness):**
If a realization's walk satisfies `validStep` at every step along `rawStep`, it survives
`filteredStep` and appears in `enumWalks (filteredStep rawStep validStep) k init`.
-/
theorem filtered_enum_complete {State : Type}
    (rawStep : State → List State) (validStep : State → State → Bool) :
    ∀ (k : Nat) (init w : State),
      ValidWalkReachable rawStep validStep k init w →
      w ∈ enumWalks (filteredStep rawStep validStep) k init := by
  intro k init w hvalid
  apply enumWalks_complete
  induction hvalid with
  | zero s =>
    exact WalkReachable.zero s
  | step h_raw h_ok _ ih =>
    apply WalkReachable.step _ ih
    simp only [filteredStep, List.mem_filter]
    exact ⟨h_raw, h_ok⟩

/--
State of a dual crossing walk across the faces of $C_1$:
- `crossed`: list of $C_1$ edge IDs crossed so far.
- `curFace`: current face ID in the dual graph of $C_1$.
-/
structure ThrackleWalkState where
  crossed : List Nat
  curFace : Nat
  deriving DecidableEq, BEq, Repr

/--
Unfiltered dual step from `st` along `dualAdj st.curFace`, where each entry `(e, f')`
represents crossing edge `e` into adjacent face `f'`.
-/
def rawDualStep (dualAdj : Nat → List (Nat × Nat))
    (st : ThrackleWalkState) : List ThrackleWalkState :=
  (dualAdj st.curFace).map (fun ef => { crossed := ef.1 :: st.crossed, curFace := ef.2 })

/--
Local Conway thrackle cross-once predicate: the newly crossed head edge `e` must be a
required edge (`reqEdge e = true`) and must not already appear in `st.crossed`.
-/
def thrackleValidStep (reqEdge : Nat → Bool)
    (st st' : ThrackleWalkState) : Bool :=
  match st'.crossed with
  | e :: _ => reqEdge e && !(st.crossed.contains e)
  | [] => false

/--
Filtered thrackle dual step: crosses only required edges (`reqEdge e = true`) that
have not yet been crossed (`!st.crossed.contains e`), matching Conway's cross-once
thrackle condition on $C_1$ faces.
-/
def thrackleStep (dualAdj : Nat → List (Nat × Nat)) (reqEdge : Nat → Bool)
    (st : ThrackleWalkState) : List ThrackleWalkState :=
  filteredStep (rawDualStep dualAdj) (thrackleValidStep reqEdge) st

/--
**Theorem 4 (Thrackle Cross-Once Walk Completeness):**
Any dual walk across $C_1$ faces that crosses only required edges and crosses each
required edge at most once is guaranteed to appear in `enumWalks (thrackleStep dualAdj reqEdge) k init`.
-/
theorem thrackleStep_enum_complete (dualAdj : Nat → List (Nat × Nat)) (reqEdge : Nat → Bool) :
    ∀ (k : Nat) (init w : ThrackleWalkState),
      ValidWalkReachable (rawDualStep dualAdj) (thrackleValidStep reqEdge) k init w →
      w ∈ enumWalks (thrackleStep dualAdj reqEdge) k init :=
  filtered_enum_complete (rawDualStep dualAdj) (thrackleValidStep reqEdge)

/-- Every state produced by `k` steps of `thrackleStep` adds exactly `k` crossed edges. -/
theorem thrackleStep_crossed_length (dualAdj : Nat → List (Nat × Nat)) (reqEdge : Nat → Bool) :
    ∀ (k : Nat) (init w : ThrackleWalkState),
      w ∈ enumWalks (thrackleStep dualAdj reqEdge) k init →
      w.crossed.length = init.crossed.length + k := by
  intro k init w hmem
  have hreach := enumWalks_sound (thrackleStep dualAdj reqEdge) k init w hmem
  clear hmem
  induction hreach with
  | zero s =>
    simp
  | step h_step _ ih =>
    simp only [thrackleStep, filteredStep, rawDualStep, List.mem_filter, List.mem_map] at h_step
    obtain ⟨⟨ef, _, h_eq⟩, _⟩ := h_step
    rw [ih, ← h_eq]
    simp only [List.length_cons]
    omega

/-- Every state produced by `thrackleStep` from a duplicate-free `crossed` list stays duplicate-free. -/
theorem thrackleStep_crossed_nodup (dualAdj : Nat → List (Nat × Nat)) (reqEdge : Nat → Bool) :
    ∀ (k : Nat) (init w : ThrackleWalkState),
      init.crossed.Nodup →
      w ∈ enumWalks (thrackleStep dualAdj reqEdge) k init →
      w.crossed.Nodup := by
  intro k init w hnd hmem
  have hreach := enumWalks_sound (thrackleStep dualAdj reqEdge) k init w hmem
  clear hmem
  induction hreach with
  | zero s =>
    exact hnd
  | @step k s0 s1 s h_step _ ih =>
    apply ih
    simp only [thrackleStep, filteredStep, rawDualStep, List.mem_filter, List.mem_map] at h_step
    obtain ⟨⟨ef, _, h_eq⟩, h_ok⟩ := h_step
    rw [← h_eq] at h_ok ⊢
    simp only [thrackleValidStep, Bool.and_eq_true, Bool.not_eq_true'] at h_ok
    have hnotmem : ef.1 ∉ s0.crossed := by
      intro hm
      have hc : s0.crossed.contains ef.1 = true := List.contains_iff_mem.mpr hm
      rw [hc] at h_ok
      exact Bool.noConfusion h_ok.2
    exact List.nodup_cons.mpr ⟨hnotmem, hnd⟩

/-! ## 3. List-Partition & `ProofTree` Bridge -/

/--
**Theorem 5 (Exhaustive List-Partition Refutation):**
If every candidate `s` satisfying `P` maps to a walk `walkOf s ∈ ws`, and every
walk `w ∈ ws` is refutable (`P s ∧ walkOf s = w → False`), then no `s` satisfies `P`.
-/
theorem list_cover_closed {S W : Type}
    (P : S → Prop) (walkOf : S → W) (ws : List W)
    (h_cover : ∀ s : S, P s → walkOf s ∈ ws)
    (h_closed : ∀ w ∈ ws, ∀ s : S, P s ∧ walkOf s = w → False) :
    ∀ s : S, ¬ P s := by
  intro s hs
  exact h_closed (walkOf s) (h_cover s hs) s ⟨hs, rfl⟩

/--
Lift any exhaustive `List W` cover into a `ProofTree P` using `ProofTree.split`
indexed over `Fin ws.length`.
-/
theorem ProofTree.ofListCover {S W : Type}
    (P : S → Prop) (walkOf : S → W) (ws : List W)
    (h_cover : ∀ s : S, P s → walkOf s ∈ ws)
    (h_children : ∀ w ∈ ws, ProofTree (fun s : S => P s ∧ walkOf s = w)) :
    ProofTree P := by
  refine ProofTree.split (n := ws.length) (fun i s => P s ∧ walkOf s = ws[i]) ?_ ?_
  · intro s hs
    obtain ⟨i, hi, heq⟩ := List.mem_iff_getElem.mp (h_cover s hs)
    exact ⟨⟨i, hi⟩, hs, heq.symm⟩
  · intro i
    exact h_children ws[i] (List.getElem_mem i.isLt)

/--
**Theorem 6 (`ProofTree` Lift for Exhaustive `enumWalks` Covers):**
If every candidate drawing `s` in branch `P` realizes a `k`-step reachable walk
`walkOf s`, and every enumerated walk `w ∈ enumWalks nextStates k init` admits a
`ProofTree` refutation, then the parent branch `P` admits a `ProofTree` refutation.
-/
theorem ProofTree.ofWalkEnum {S State : Type}
    (P : S → Prop)
    (nextStates : State → List State) (k : Nat) (init : State)
    (walkOf : S → State)
    (h_reach : ∀ s : S, P s → WalkReachable nextStates k init (walkOf s))
    (h_children : ∀ w ∈ enumWalks nextStates k init,
      ProofTree (fun s : S => P s ∧ walkOf s = w)) :
    ProofTree P :=
  ProofTree.ofListCover P walkOf (enumWalks nextStates k init)
    (fun s hs => enumWalks_complete nextStates k init (walkOf s) (h_reach s hs))
    h_children

/--
Corollary: lifting a filtered `enumWalks` cover (for locally valid walks such as
`thrackleStep`) directly into `ProofTree P`.
-/
theorem ProofTree.ofFilteredWalkEnum {S State : Type}
    (P : S → Prop)
    (rawStep : State → List State) (validStep : State → State → Bool)
    (k : Nat) (init : State)
    (walkOf : S → State)
    (h_valid : ∀ s : S, P s → ValidWalkReachable rawStep validStep k init (walkOf s))
    (h_children : ∀ w ∈ enumWalks (filteredStep rawStep validStep) k init,
      ProofTree (fun s : S => P s ∧ walkOf s = w)) :
    ProofTree P :=
  ProofTree.ofListCover P walkOf (enumWalks (filteredStep rawStep validStep) k init)
    (fun s hs => filtered_enum_complete rawStep validStep k init (walkOf s) (h_valid s hs))
    h_children

/--
Direct closure corollary via `ProofTree.sound`: closing every enumerated
walk `w ∈ enumWalks nextStates k init` proves `∀ s, ¬ P s`.
-/
theorem walkEnum_closed {S State : Type}
    (P : S → Prop)
    (nextStates : State → List State) (k : Nat) (init : State)
    (walkOf : S → State)
    (h_reach : ∀ s : S, P s → WalkReachable nextStates k init (walkOf s))
    (h_children : ∀ w ∈ enumWalks nextStates k init,
      ProofTree (fun s : S => P s ∧ walkOf s = w)) :
    ∀ s : S, ¬ P s :=
  ProofTree.sound (ProofTree.ofWalkEnum P nextStates k init walkOf h_reach h_children)

/-! ## 4. DB(6,6,6) Bridge & Cycle $C_1$-Crossing Walk Depth Bridge -/

/-- Number of $C_1$ edges (`0..5`) that edge `e` must cross in a thrackle drawing of `DB(6,6,6)`. -/
def c1CrossingDepth (e : Nat) : Nat :=
  ((List.range 6).filter (fun e1 => db666MustCross e1 e)).length

/--
**Theorem 7 (DB(6,6,6) Exact $C_1$-Crossing Walk Depths):**
Derived directly from `ThrackleGraph.db666_thrackle_crossing_counts`:
- Bridge edge $p_1$ (`e = 6`, incident to $V_a = 0 \in C_1$) has exact $C_1$-crossing
  depth `4` (must cross the 4 non-incident edges of $C_1$).
- Every subsequent non-$C_1$ edge `e ∈ 7..17` ($p_2..p_6$ and the 6 edges of $C_2$)
  is vertex-disjoint from $C_1$ and has exact $C_1$-crossing depth `6`.
-/
theorem db666_c1_crossing_depths :
    c1CrossingDepth 6 = 4 ∧
    (∀ e : Nat, 7 ≤ e → e < 18 → c1CrossingDepth e = 6) := by
  have hcounts := db666_thrackle_crossing_counts
  refine ⟨hcounts.2.2.2.2.1, ?_⟩
  intro e hge hlt
  have hall := hcounts.2.2.2.2.2.1
  rw [List.all_eq_true] at hall
  have hmem : e - 7 ∈ List.range 11 := List.mem_range.mpr (by omega)
  have hbeq := hall (e - 7) hmem
  have hadd : e - 7 + 7 = e := by omega
  rw [hadd] at hbeq
  exact beq_iff_eq.mp hbeq

/--
Every `thrackleStep` walk enumerated at `c1CrossingDepth e` from an empty `crossed`
list crosses `4` edges of $C_1$ when `e = 6` ($p_1$) and `6` edges of $C_1$ for every
non-$C_1$ edge `e ∈ 7..17` ($p_2..p_6, e_6..e_{11}$).
-/
theorem db666_thrackle_walk_exact_length (dualAdj : Nat → List (Nat × Nat))
    (e : Nat) (initFace : Nat) (w : ThrackleWalkState)
    (h_mem : w ∈ enumWalks (thrackleStep dualAdj (fun e1 => db666MustCross e1 e))
                  (c1CrossingDepth e) { crossed := [], curFace := initFace }) :
    (e = 6 → w.crossed.length = 4) ∧
    (7 ≤ e → e < 18 → w.crossed.length = 6) := by
  have hlen := thrackleStep_crossed_length dualAdj (fun e1 => db666MustCross e1 e)
    (c1CrossingDepth e) { crossed := [], curFace := initFace } w h_mem
  simp only [List.length_nil, Nat.zero_add] at hlen
  obtain ⟨hp1, hrest⟩ := db666_c1_crossing_depths
  refine ⟨fun he => ?_, fun hge hlt => ?_⟩
  · subst he; rw [hlen, hp1]
  · rw [hlen, hrest e hge hlt]

end Db666

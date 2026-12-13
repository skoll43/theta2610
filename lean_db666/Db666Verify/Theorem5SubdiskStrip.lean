import Db666Verify.TopologicalCutLaws

/-!
# Theorem5SubdiskStrip: Formal Verification of Theorem 5a (`L_SubdiskStrip`),
  Theorem 5b (`L_OppSubdisk`), and `v5_adjacent_hub_sector_pin` (`{V4, V6, V10} ↔ V5`)

Formally verifies in pure Lean 4 core (`0 sorry`, `0` custom axioms,
`0 native_decide`, `0` warnings), reusing `DiskModel` (`JordanBarriers.lean`),
`ThreeSectorHub` (`V5SectorLaw.lean`), `blockingClause`/`cegar_oracle_cut_sound`
(`CegarCutSoundness.lean`), and `TopologicalCutLaws.lean`:

1. **Theorem 5a (`L_SubdiskStrip` — 3-Strip Parallel Barrier in a Sub-Disk `D_in(B)`)**:
   - `StripRegion`, `SubdiskStripPair`, `SubdiskStripPair.region`: Two disjoint
     chords `(w1, w2)` in `D_in(B)` (normal + normal, or normal + dip) induce
     a 3-region dual-path partition `P₃` (`L - M - R`) with empty 4th quadrant.
   - `subdisk_strip_from_L`, `subdisk_strip_from_M`, `subdisk_strip_from_R`, and
     `L_SubdiskStrip`: No simple arc `α ⊂ D_in(B)` can cross `w2` without crossing
     `w1` from `L`, nor cross both `(w1, w2)` from `M`, nor cross `w1` without
     crossing `w2` from `R`.
2. **Theorem 5b (`L_OppSubdisk` — Vertex-Chord Parity & 4-Object Separation in `D_in(B)`)**:
   - `opp_subdisk_vertex_chord_parity`: Exact Jordan parity in `D_in(B)` for
     two arms `(a1, a2)` of `V ∈ D_in(B)` against the projected chord `w̃` of
     `W ∈ D_out(B)` (`crossOdd(a1, w̃) ⊕ crossOdd(a2, w̃) = (side(p1) ≠ side(p2))`),
     forcing `c1 + c2 = 1` on opposite sides and `c1 = c2` on the same side.
   - `opp_subdisk_four_object_separation` & `L_OppSubdisk`: Separation
     `cr(a1, a2) = 0` whenever two arms start on opposite sides of `p_w` with
     `cr(·, B) = 0` and `cr(·, w) = 0`.
3. **Law `v5_adjacent_hub_sector_pin` (`{V4, V6, V10} ↔ V5`)**:
   - `v5_shared_arm_pins_sector` & `v5_adjacent_hub_sector_pin`: If a vertex
     adjacent to `V5` shares an arm with `V5` (0 crossings with all 3 arms of `V5`),
     it is uniquely pinned to sector `r_sh : Fin 3`, and the crossings of its free
     arm against the other two arms of `V5` are fixed identically by the sector
     membership XOR `xor (r_sh == k) (r_fr == k)` (`in_sec_sh ⊕ in_sec_fr`).
4. **CEGAR Soundness Bridges**:
   - `theorem5_blocking_clause_sound` (with specialized `theorem5a_strip_blocking_clause_sound`
     and `theorem5b_opp_subdisk_blocking_clause_sound`) and
     `v5_adjacent_hub_sector_pin_sound`.
-/

namespace Db666

/-! ## 1. Theorem 5a (`L_SubdiskStrip`): 3-Strip Parallel Barrier in `D_in(B)` -/

section Theorem5aSubdiskStrip

/-- The three regions of the dual path `P₃` (`L - M - R`) induced by two disjoint
    chords `(w1, w2)` in a sub-disk `D_in(B)`. -/
inductive StripRegion where
  | L : StripRegion
  | M : StripRegion
  | R : StripRegion
  deriving DecidableEq, Repr, BEq

/--
Two disjoint boundary-to-boundary chords `(w1, w2)` inside a sub-disk `D_in(B)`
(either two normal chords or a normal chord plus a dip arc entering and leaving `D_in(B)`).
Here `s1` is the side of `w1` containing `w2` (`M ∪ R`), and `s2` is the side of `w2`
containing `w1` (`L ∪ M`), so the outer pocket `L` (`sideOf w1 = !s1`) lies wholly
on side `s2` of `w2`.
-/
structure SubdiskStripPair {Point Arc : Type} (D : DiskModel Point Arc) where
  w1 : Arc
  w2 : Arc
  s1 : Bool
  s2 : Bool
  disjoint : ∀ x : Point, D.sideOf w1 x = !s1 → D.sideOf w2 x = s2

/-- Contrapositive of disjointness: every point in the outer pocket `R` (`sideOf w2 = !s2`)
    lies on the `w2`-side `s1` of `w1`. -/
theorem SubdiskStripPair.disjoint_symm {Point Arc : Type} {D : DiskModel Point Arc}
    (P : SubdiskStripPair D) (x : Point) (hx : D.sideOf P.w2 x = !P.s2) :
    D.sideOf P.w1 x = P.s1 := by
  cases h1 : D.sideOf P.w1 x with
  | false =>
    cases hs1 : P.s1 with
    | false => rfl
    | true =>
      have h2 := P.disjoint x (by rw [h1, hs1]; rfl)
      rw [h2] at hx
      cases hs2 : P.s2 <;> rw [hs2] at hx <;> exact Bool.noConfusion hx
  | true =>
    cases hs1 : P.s1 with
    | true => rfl
    | false =>
      have h2 := P.disjoint x (by rw [h1, hs1]; rfl)
      rw [h2] at hx
      cases hs2 : P.s2 <;> rw [hs2] at hx <;> exact Bool.noConfusion hx

/-- The fourth quadrant `(!s1, !s2)` is empty in `D_in(B)`. -/
theorem SubdiskStripPair.empty_fourth_quadrant {Point Arc : Type} {D : DiskModel Point Arc}
    (P : SubdiskStripPair D) (x : Point) :
    ¬ (D.sideOf P.w1 x = !P.s1 ∧ D.sideOf P.w2 x = !P.s2) :=
  D.disjoint_pockets P.w1 P.w2 P.s1 P.s2 x P.disjoint

/-- Region classification `D_in(B) \ (w1 ∪ w2) → {L, M, R}` inducing the dual path `P₃`. -/
def SubdiskStripPair.region {Point Arc : Type} {D : DiskModel Point Arc}
    (P : SubdiskStripPair D) (x : Point) : StripRegion :=
  if D.sideOf P.w1 x == !P.s1 then .L
  else if D.sideOf P.w2 x == !P.s2 then .R
  else .M

/-- Exact side characterization of region `L`. -/
theorem SubdiskStripPair.region_eq_L_iff {Point Arc : Type} {D : DiskModel Point Arc}
    (P : SubdiskStripPair D) (x : Point) :
    P.region x = .L ↔ (D.sideOf P.w1 x = !P.s1 ∧ D.sideOf P.w2 x = P.s2) := by
  unfold SubdiskStripPair.region
  constructor
  · intro h
    cases h1 : (D.sideOf P.w1 x == !P.s1)
    · rw [h1] at h
      simp only [Bool.false_eq_true, ↓reduceIte] at h
      split at h <;> cases h
    · have hw1 : D.sideOf P.w1 x = !P.s1 := eq_of_beq h1
      exact ⟨hw1, P.disjoint x hw1⟩
  · intro ⟨hw1, _⟩
    have h1 : (D.sideOf P.w1 x == !P.s1) = true := by rw [hw1]; exact beq_self_eq_true _
    simp [h1]

/-- Exact side characterization of region `M`. -/
theorem SubdiskStripPair.region_eq_M_iff {Point Arc : Type} {D : DiskModel Point Arc}
    (P : SubdiskStripPair D) (x : Point) :
    P.region x = .M ↔ (D.sideOf P.w1 x = P.s1 ∧ D.sideOf P.w2 x = P.s2) := by
  unfold SubdiskStripPair.region
  constructor
  · intro h
    cases h1 : (D.sideOf P.w1 x == !P.s1)
    · rw [h1] at h
      simp only [Bool.false_eq_true, ↓reduceIte] at h
      cases h2 : (D.sideOf P.w2 x == !P.s2)
      · have hw1 : D.sideOf P.w1 x = P.s1 := by
          cases hx1 : D.sideOf P.w1 x <;> cases hs1 : P.s1 <;> simp_all
        have hw2 : D.sideOf P.w2 x = P.s2 := by
          cases hx2 : D.sideOf P.w2 x <;> cases hs2 : P.s2 <;> simp_all
        exact ⟨hw1, hw2⟩
      · rw [h2] at h; simp at h
    · rw [h1] at h; simp at h
  · intro ⟨hw1, hw2⟩
    have h1 : (D.sideOf P.w1 x == !P.s1) = false := by
      rw [hw1]; cases P.s1 <;> rfl
    have h2 : (D.sideOf P.w2 x == !P.s2) = false := by
      rw [hw2]; cases P.s2 <;> rfl
    simp [h1, h2]

/-- Exact side characterization of region `R`. -/
theorem SubdiskStripPair.region_eq_R_iff {Point Arc : Type} {D : DiskModel Point Arc}
    (P : SubdiskStripPair D) (x : Point) :
    P.region x = .R ↔ (D.sideOf P.w1 x = P.s1 ∧ D.sideOf P.w2 x = !P.s2) := by
  unfold SubdiskStripPair.region
  constructor
  · intro h
    cases h1 : (D.sideOf P.w1 x == !P.s1)
    · rw [h1] at h
      simp only [Bool.false_eq_true, ↓reduceIte] at h
      cases h2 : (D.sideOf P.w2 x == !P.s2)
      · rw [h2] at h; simp at h
      · have hw2 : D.sideOf P.w2 x = !P.s2 := eq_of_beq h2
        exact ⟨P.disjoint_symm x hw2, hw2⟩
    · rw [h1] at h; simp at h
  · intro ⟨hw1, hw2⟩
    have h1 : (D.sideOf P.w1 x == !P.s1) = false := by
      rw [hw1]; cases P.s1 <;> rfl
    have h2 : (D.sideOf P.w2 x == !P.s2) = true := by
      rw [hw2]; exact beq_self_eq_true _
    simp [h1, h2]

/-- **Clause 1 of Theorem 5a (From `L`)**:
    No simple arc `α ⊂ D_in(B)` starting at `p ∈ L` can cross `w2` without crossing `w1`. -/
theorem subdisk_strip_from_L {Point Arc : Type} {D : DiskModel Point Arc}
    (P : SubdiskStripPair D) (p v : Point)
    (hp : P.region p = .L) :
    ¬ (D.crossOdd p v P.w1 = false ∧ D.crossOdd p v P.w2 = true) := by
  intro ⟨hc1, hc2⟩
  obtain ⟨hp1, hp2⟩ := (P.region_eq_L_iff p).mp hp
  have hv1 : D.sideOf P.w1 v = !P.s1 := (same_side_of_zero_cross D hc1).symm.trans hp1
  have hv2 : D.sideOf P.w2 v = !P.s2 := by
    have hopp := opp_side_of_odd_cross D hc2
    rw [hp2] at hopp
    exact hopp
  exact P.empty_fourth_quadrant v ⟨hv1, hv2⟩

/-- **Clause 2 of Theorem 5a (From `M`)**:
    No simple arc `α ⊂ D_in(B)` starting at `p ∈ M` can cross both `w1` and `w2`. -/
theorem subdisk_strip_from_M {Point Arc : Type} {D : DiskModel Point Arc}
    (P : SubdiskStripPair D) (p v : Point)
    (hp : P.region p = .M) :
    ¬ (D.crossOdd p v P.w1 = true ∧ D.crossOdd p v P.w2 = true) := by
  intro ⟨hc1, hc2⟩
  obtain ⟨hp1, hp2⟩ := (P.region_eq_M_iff p).mp hp
  exact barrier4_and_7_disjoint_pockets D P.w1 P.w2 p v P.s1 P.s2 P.disjoint hp1 hp2 hc1 hc2

/-- **Clause 3 of Theorem 5a (From `R`)**:
    No simple arc `α ⊂ D_in(B)` starting at `p ∈ R` can cross `w1` without crossing `w2`. -/
theorem subdisk_strip_from_R {Point Arc : Type} {D : DiskModel Point Arc}
    (P : SubdiskStripPair D) (p v : Point)
    (hp : P.region p = .R) :
    ¬ (D.crossOdd p v P.w1 = true ∧ D.crossOdd p v P.w2 = false) := by
  intro ⟨hc1, hc2⟩
  obtain ⟨hp1, hp2⟩ := (P.region_eq_R_iff p).mp hp
  have hv1 : D.sideOf P.w1 v = !P.s1 := by
    have hopp := opp_side_of_odd_cross D hc1
    rw [hp1] at hopp
    exact hopp
  have hv2 : D.sideOf P.w2 v = !P.s2 := (same_side_of_zero_cross D hc2).symm.trans hp2
  exact P.empty_fourth_quadrant v ⟨hv1, hv2⟩

/-- Pure-Bool admissibility predicate for crossing parities `(c1, c2)` across `(w1, w2)`
    from each strip region of `P₃`. -/
def stripCrossingAllowed (r : StripRegion) (c1 c2 : Bool) : Bool :=
  match r with
  | .L => !( !c1 && c2 )
  | .M => !( c1 && c2 )
  | .R => !( c1 && !c2 )

/--
**Theorem 5a (`L_SubdiskStrip` — 3-Strip Parallel Barrier in `D_in(B)`):**
Two disjoint chords `(w1, w2)` in `D_in(B)` (normal + normal or normal + dip) induce the
dual-path partition `P₃` (`L - M - R`) such that for EVERY simple arc `α` from `p` to `v`
inside `D_in(B)`:
1. From `L`: `α` cannot cross `w2` without crossing `w1` (`c2 = true → c1 = true`).
2. From `M`: `α` cannot cross both `w1` and `w2` (`¬ (c1 = true ∧ c2 = true)`).
3. From `R`: `α` cannot cross `w1` without crossing `w2` (`c1 = true → c2 = true`).
4. Uniformly, `stripCrossingAllowed (P.region p) c1 c2 = true`.
-/
theorem L_SubdiskStrip {Point Arc : Type} {D : DiskModel Point Arc}
    (P : SubdiskStripPair D) (p v : Point) :
    (P.region p = .L → ¬ (D.crossOdd p v P.w1 = false ∧ D.crossOdd p v P.w2 = true)) ∧
    (P.region p = .M → ¬ (D.crossOdd p v P.w1 = true  ∧ D.crossOdd p v P.w2 = true)) ∧
    (P.region p = .R → ¬ (D.crossOdd p v P.w1 = true  ∧ D.crossOdd p v P.w2 = false)) ∧
    stripCrossingAllowed (P.region p) (D.crossOdd p v P.w1) (D.crossOdd p v P.w2) = true := by
  refine ⟨subdisk_strip_from_L P p v, subdisk_strip_from_M P p v, subdisk_strip_from_R P p v, ?_⟩
  cases hr : P.region p with
  | L =>
    have hL := subdisk_strip_from_L P p v hr
    cases hc1 : D.crossOdd p v P.w1 <;> cases hc2 : D.crossOdd p v P.w2 <;>
      simp_all [stripCrossingAllowed]
  | M =>
    have hM := subdisk_strip_from_M P p v hr
    cases hc1 : D.crossOdd p v P.w1 <;> cases hc2 : D.crossOdd p v P.w2 <;>
      simp_all [stripCrossingAllowed]
  | R =>
    have hR := subdisk_strip_from_R P p v hr
    cases hc1 : D.crossOdd p v P.w1 <;> cases hc2 : D.crossOdd p v P.w2 <;>
      simp_all [stripCrossingAllowed]

end Theorem5aSubdiskStrip

/-! ## 2. Theorem 5b (`L_OppSubdisk`): Vertex-Chord Parity & 4-Object Separation in `D_in(B)` -/

section Theorem5bOppSubdisk

/--
**Theorem 5b-i (Vertex-Chord Jordan Parity in `D_in(B)`):**
For an interior vertex `v ∈ D_in(B)` with two arms `(a1, a2)` anchored at boundary points
`(p1, p2)` of `D_in(B)`, and the projected chord `w_tilde` of an outer vertex `W ∈ D_out(B)`:
1. The XOR of the two arm crossing parities against `w_tilde` equals the boundary
   separation bit `(D_in.sideOf w_tilde p1 != D_in.sideOf w_tilde p2)`.
2. When `p1` and `p2` lie on **opposite sides** of `w_tilde`, the arms have strictly
   opposite crossing parities (forbidding both `(0, 0)` and `(1, 1)`).
3. When `p1` and `p2` lie on the **same side** of `w_tilde`, the arms have identical
   crossing parities (forbidding both `(0, 1)` and `(1, 0)`).
-/
theorem opp_subdisk_vertex_chord_parity {Point Arc : Type} (D_in : DiskModel Point Arc)
    (w_tilde : Arc) (p1 p2 v : Point) :
    ((D_in.crossOdd p1 v w_tilde != D_in.crossOdd p2 v w_tilde) =
      (D_in.sideOf w_tilde p1 != D_in.sideOf w_tilde p2)) ∧
    (D_in.sideOf w_tilde p1 ≠ D_in.sideOf w_tilde p2 →
      ¬ (D_in.crossOdd p1 v w_tilde = false ∧ D_in.crossOdd p2 v w_tilde = false) ∧
      ¬ (D_in.crossOdd p1 v w_tilde = true  ∧ D_in.crossOdd p2 v w_tilde = true)) ∧
    (D_in.sideOf w_tilde p1 = D_in.sideOf w_tilde p2 →
      D_in.crossOdd p1 v w_tilde = D_in.crossOdd p2 v w_tilde) := by
  have hxor :
      (D_in.crossOdd p1 v w_tilde != D_in.crossOdd p2 v w_tilde) =
      (D_in.sideOf w_tilde p1 != D_in.sideOf w_tilde p2) := by
    rw [D_in.jordan_parity p1 v w_tilde, D_in.jordan_parity p2 v w_tilde]
    cases D_in.sideOf w_tilde p1 <;> cases D_in.sideOf w_tilde p2 <;>
      cases D_in.sideOf w_tilde v <;> rfl
  refine ⟨hxor, ?_, ?_⟩
  · intro hopp
    have htrue : (D_in.crossOdd p1 v w_tilde != D_in.crossOdd p2 v w_tilde) = true := by
      rw [hxor]
      cases h1 : D_in.sideOf w_tilde p1 <;> cases h2 : D_in.sideOf w_tilde p2 <;> simp_all
    constructor
    · intro ⟨hc1, hc2⟩
      rw [hc1, hc2] at htrue
      exact Bool.noConfusion htrue
    · intro ⟨hc1, hc2⟩
      rw [hc1, hc2] at htrue
      exact Bool.noConfusion htrue
  · intro hsame
    have hfalse : (D_in.crossOdd p1 v w_tilde != D_in.crossOdd p2 v w_tilde) = false := by
      rw [hxor, hsame]
      cases D_in.sideOf w_tilde p2 <;> rfl
    cases hc1 : D_in.crossOdd p1 v w_tilde <;> cases hc2 : D_in.crossOdd p2 v w_tilde <;>
      simp_all

/-- Exact counting corollary of `opp_subdisk_vertex_chord_parity`:
    under simple-drawing crossing bounds `c1 ≤ 1`, `c2 ≤ 1`, opposite-side anchors
    across `w_tilde` force `c1 + c2 = 1`, while same-side anchors force `c1 = c2`. -/
theorem opp_subdisk_vertex_chord_counts {Point Arc : Type} (D_in : DiskModel Point Arc)
    (w_tilde : Arc) (p1 p2 v : Point) (c1 c2 : Nat)
    (hc1 : c1 ≤ 1) (hc2 : c2 ≤ 1)
    (hp1 : D_in.crossOdd p1 v w_tilde = (c1 % 2 == 1))
    (hp2 : D_in.crossOdd p2 v w_tilde = (c2 % 2 == 1)) :
    (D_in.sideOf w_tilde p1 ≠ D_in.sideOf w_tilde p2 → c1 + c2 = 1) ∧
    (D_in.sideOf w_tilde p1 = D_in.sideOf w_tilde p2 → c1 = c2) := by
  have ⟨_, hopp, hsame⟩ := opp_subdisk_vertex_chord_parity D_in w_tilde p1 p2 v
  constructor
  · intro hne
    have ⟨h00, h11⟩ := hopp hne
    rw [hp1, hp2] at h00 h11
    match c1, hc1, c2, hc2 with
    | 0, _, 0, _ => exact False.elim (h00 ⟨rfl, rfl⟩)
    | 0, _, 1, _ => rfl
    | 1, _, 0, _ => rfl
    | 1, _, 1, _ => exact False.elim (h11 ⟨rfl, rfl⟩)
    | _ + 2, hc1, _, _ => omega
    | _, _, _ + 2, hc2 => omega
  · intro heq
    have hce := hsame heq
    rw [hp1, hp2] at hce
    match c1, hc1, c2, hc2 with
    | 0, _, 0, _ => rfl
    | 1, _, 1, _ => rfl
    | 0, _, 1, _ => exact Bool.noConfusion hce
    | 1, _, 0, _ => exact Bool.noConfusion hce
    | _ + 2, hc1, _, _ => omega
    | _, _, _ + 2, hc2 => omega

/--
**Theorem 5b-ii (4-Object Separation in `D_in(B)`):**
Consider the 4 objects in `D_in(B)`: boundary `B`, projected chord `p_w` of `w`, and
two arms `a1` (from `p1`) and `a2` (from `p2`). Suppose:
- `p1` and `p2` lie on opposite sides of `p_w` (`D_in.sideOf p_w p1 ≠ D_in.sideOf p_w p2`);
- `cr_a1_B = 0` and `cr_a2_B = 0` (both arms remain inside `D_in(B)`);
- `cr_a1_w = 0` and `cr_a2_w = 0` (neither arm crosses `w`, hence neither crosses `p_w`);
- any crossing `cr_a1_a2 ≥ 1` between `a1` and `a2` inside `D_in(B)` is witnessed by an
  intersection point `x ∈ D_in(B)` reachable along `a1` and `a2` with `0` crossings of `p_w`.
Then **`cr_a1_a2 = 0`** (and no intersection point `x ∈ D_in(B)` exists).
-/
theorem opp_subdisk_four_object_separation {Point Arc : Type} (D_in : DiskModel Point Arc)
    (p_w : Arc) (p1 p2 : Point)
    (cr_a1_B cr_a2_B cr_a1_w cr_a2_w cr_a1_a2 : Nat)
    (h_opp : D_in.sideOf p_w p1 ≠ D_in.sideOf p_w p2)
    (h_a1_B : cr_a1_B = 0) (h_a2_B : cr_a2_B = 0)
    (h_a1_w : cr_a1_w = 0) (h_a2_w : cr_a2_w = 0)
    (h_meet_witness :
      cr_a1_B = 0 → cr_a2_B = 0 → cr_a1_w = 0 → cr_a2_w = 0 →
      1 ≤ cr_a1_a2 →
      ∃ x : Point, D_in.crossOdd p1 x p_w = false ∧ D_in.crossOdd p2 x p_w = false) :
    cr_a1_a2 = 0 ∧
    (∀ x : Point, ¬ (D_in.crossOdd p1 x p_w = false ∧ D_in.crossOdd p2 x p_w = false)) := by
  have hno_meet : ∀ x : Point,
      ¬ (D_in.crossOdd p1 x p_w = false ∧ D_in.crossOdd p2 x p_w = false) := by
    intro x ⟨hx1, hx2⟩
    have hs1 := same_side_of_zero_cross D_in hx1
    have hs2 := same_side_of_zero_cross D_in hx2
    exact h_opp (hs1.trans hs2.symm)
  refine ⟨?_, hno_meet⟩
  cases hcr : cr_a1_a2 with
  | zero => rfl
  | succ k =>
    have ⟨x, hx⟩ := h_meet_witness h_a1_B h_a2_B h_a1_w h_a2_w (by omega)
    exact False.elim (hno_meet x hx)

/--
**Theorem 5b (`L_OppSubdisk` — Unified Vertex-Chord Parity & 4-Object Separation):**
Combines `opp_subdisk_vertex_chord_parity` (for sibling arms of `V ∈ D_in(B)` against `w_tilde`)
and `opp_subdisk_four_object_separation` (forcing `cr(a1, a2) = 0` for opposite-side arms
with `cr(·, B) = cr(·, w) = 0`).
-/
theorem L_OppSubdisk {Point Arc : Type} (D_in : DiskModel Point Arc)
    (p_w : Arc) (p1 p2 v : Point)
    (cr_a1_B cr_a2_B cr_a1_w cr_a2_w cr_a1_a2 : Nat)
    (h_opp : D_in.sideOf p_w p1 ≠ D_in.sideOf p_w p2)
    (h_a1_B : cr_a1_B = 0) (h_a2_B : cr_a2_B = 0)
    (h_a1_w : cr_a1_w = 0) (h_a2_w : cr_a2_w = 0)
    (h_meet_witness :
      cr_a1_B = 0 → cr_a2_B = 0 → cr_a1_w = 0 → cr_a2_w = 0 →
      1 ≤ cr_a1_a2 →
      ∃ x : Point, D_in.crossOdd p1 x p_w = false ∧ D_in.crossOdd p2 x p_w = false) :
    ((D_in.crossOdd p1 v p_w != D_in.crossOdd p2 v p_w) = true) ∧
    cr_a1_a2 = 0 := by
  have ⟨hxor, _, _⟩ := opp_subdisk_vertex_chord_parity D_in p_w p1 p2 v
  have hparity : (D_in.crossOdd p1 v p_w != D_in.crossOdd p2 v p_w) = true := by
    rw [hxor]
    cases h1 : D_in.sideOf p_w p1 <;> cases h2 : D_in.sideOf p_w p2 <;> simp_all
  have ⟨hcr0, _⟩ := opp_subdisk_four_object_separation D_in p_w p1 p2
    cr_a1_B cr_a2_B cr_a1_w cr_a2_w cr_a1_a2 h_opp h_a1_B h_a2_B h_a1_w h_a2_w h_meet_witness
  exact ⟨hparity, hcr0⟩

end Theorem5bOppSubdisk

/-! ## 3. Law `v5_adjacent_hub_sector_pin` (`{V4, V6, V10} ↔ V5`) -/

section V5AdjacentHubSectorPin

/--
**Sector Pinning Lemma (`v5_shared_arm_pins_sector`):**
Inside a `ThreeSectorHub D` (`V5SectorLaw.lean`), if an adjacent vertex `u` has an arm
to `p_sh` with `0` crossings against all 3 arms of `V5` (hence `crossOdd u p_sh (H.curve i) = false`
for `i = 0, 1, 2`), then `u` is uniquely pinned to the sector `r_sh := H.sector p_sh : Fin 3`.
-/
theorem v5_shared_arm_pins_sector {Point Arc : Type} (D : DiskModel Point Arc)
    (H : ThreeSectorHub D) (u p_sh : Point)
    (h0 : D.crossOdd u p_sh (H.curve 0) = false)
    (h1 : D.crossOdd u p_sh (H.curve 1) = false)
    (h2 : D.crossOdd u p_sh (H.curve 2) = false) :
    H.sector u = H.sector p_sh := by
  have ⟨p0, p1, p2⟩ := v5_single_arm_jordan_parity D H u p_sh false false false h0 h1 h2
  have eq0 : (H.sector u == 0) = (H.sector p_sh == 0) := by
    cases ha : (H.sector u == 0) <;> cases hb : (H.sector p_sh == 0) <;> simp_all
  have eq1 : (H.sector u == 1) = (H.sector p_sh == 1) := by
    cases ha : (H.sector u == 1) <;> cases hb : (H.sector p_sh == 1) <;> simp_all
  have eq2 : (H.sector u == 2) = (H.sector p_sh == 2) := by
    cases ha : (H.sector u == 2) <;> cases hb : (H.sector p_sh == 2) <;> simp_all
  rcases hu : H.sector u with ⟨uv, hult⟩
  rcases hp : H.sector p_sh with ⟨pv, hplt⟩
  rw [hu, hp] at eq0 eq1 eq2
  match uv, hult, pv, hplt with
  | 0, _, 0, _ => rfl
  | 1, _, 1, _ => rfl
  | 2, _, 2, _ => rfl
  | 0, _, 1, _ => simp at eq0
  | 0, _, 2, _ => simp at eq0
  | 1, _, 0, _ => simp at eq0
  | 1, _, 2, _ => simp at eq1
  | 2, _, 0, _ => simp at eq0
  | 2, _, 1, _ => simp at eq1
  | _ + 3, hult, _, _ => omega
  | _, _, _ + 3, hplt => omega

/--
**Law `v5_adjacent_hub_sector_pin` (`{V4, V6, V10} ↔ V5`):**
Suppose a vertex `u` adjacent to `V5` (e.g., `V4`, `V6`, or `V10`) shares arm `sh_arm : Fin 3`
with `V5`:
- its shared-side arm to `p_sh` (in sector `r_sh := H.sector p_sh`) has `0` crossings
  with all 3 arms of `V5` (`h_sh0`, `h_sh1`, `h_sh2`), and
- its free arm to `p_fr` (in sector `r_fr := H.sector p_fr`) has crossing bits
  `f : Fin 3 → Bool` against the 3 arms of `V5` obeying 3-sector Jordan parity
  (`h_fr0`, `h_fr1`, `h_fr2`), with `f sh_arm = false` (zero crossings with the shared arm).
Then:
1. `u` is uniquely **pinned** to sector `r_sh` (`H.sector u = H.sector p_sh`).
2. For BOTH remaining arms `j ≠ sh_arm` of `V5` (and the unique complementary sector `k`
   with `k ≠ sh_arm` and `k ≠ j`), the crossing bit `f j` is fixed **identically** by the
   sector-membership XOR `xor (H.sector p_sh == k) (H.sector p_fr == k)` (`in_sec_sh ⊕ in_sec_fr`).
-/
theorem v5_adjacent_hub_sector_pin {Point Arc : Type} (D : DiskModel Point Arc)
    (H : ThreeSectorHub D) (u p_sh p_fr : Point)
    (sh_arm : Fin 3) (f : Fin 3 → Bool)
    (h_sh0 : D.crossOdd u p_sh (H.curve 0) = false)
    (h_sh1 : D.crossOdd u p_sh (H.curve 1) = false)
    (h_sh2 : D.crossOdd u p_sh (H.curve 2) = false)
    (h_fr0 : D.crossOdd u p_fr (H.curve 0) = (f 1 != f 2))
    (h_fr1 : D.crossOdd u p_fr (H.curve 1) = (f 2 != f 0))
    (h_fr2 : D.crossOdd u p_fr (H.curve 2) = (f 0 != f 1))
    (h_no_sh : f sh_arm = false) :
    H.sector u = H.sector p_sh ∧
    (∀ (j k : Fin 3), j ≠ sh_arm → k ≠ sh_arm → j ≠ k →
      f j = xor (H.sector p_sh == k) (H.sector p_fr == k)) := by
  have hpin : H.sector u = H.sector p_sh :=
    v5_shared_arm_pins_sector D H u p_sh h_sh0 h_sh1 h_sh2
  have ⟨p0, p1, p2⟩ := v5_single_arm_jordan_parity D H u p_fr (f 0) (f 1) (f 2) h_fr0 h_fr1 h_fr2
  rw [hpin] at p0 p1 p2
  have h_xor_left : ∀ (a b c : Bool), (false != a) = (b != c) → a = xor b c := by decide
  have h_xor_right : ∀ (a b c : Bool), (a != false) = (b != c) → a = xor b c := by decide
  refine ⟨hpin, ?_⟩
  intro j k hj hk hjk
  rcases sh_arm with ⟨sv, hslt⟩
  rcases j with ⟨jv, hjlt⟩
  rcases k with ⟨kv, hklt⟩
  have hne1 : jv ≠ sv := fun h => hj (Fin.ext h)
  have hne2 : kv ≠ sv := fun h => hk (Fin.ext h)
  have hne3 : jv ≠ kv := fun h => hjk (Fin.ext h)
  match sv, hslt, jv, hjlt, kv, hklt with
  | 0, _, 1, _, 2, _ =>
    have h0 : f 0 = false := h_no_sh
    rw [h0] at p2
    exact h_xor_left _ _ _ p2
  | 0, _, 2, _, 1, _ =>
    have h0 : f 0 = false := h_no_sh
    rw [h0] at p1
    exact h_xor_right _ _ _ p1
  | 1, _, 0, _, 2, _ =>
    have h1f : f 1 = false := h_no_sh
    rw [h1f] at p2
    exact h_xor_right _ _ _ p2
  | 1, _, 2, _, 0, _ =>
    have h1f : f 1 = false := h_no_sh
    rw [h1f] at p0
    exact h_xor_left _ _ _ p0
  | 2, _, 0, _, 1, _ =>
    have h2f : f 2 = false := h_no_sh
    rw [h2f] at p1
    exact h_xor_left _ _ _ p1
  | 2, _, 1, _, 0, _ =>
    have h2f : f 2 = false := h_no_sh
    rw [h2f] at p0
    exact h_xor_right _ _ _ p0
  | 0, _, 0, _, _, _ => exact False.elim (hne1 rfl)
  | 1, _, 1, _, _, _ => exact False.elim (hne1 rfl)
  | 2, _, 2, _, _, _ => exact False.elim (hne1 rfl)
  | 0, _, _, _, 0, _ => exact False.elim (hne2 rfl)
  | 1, _, _, _, 1, _ => exact False.elim (hne2 rfl)
  | 2, _, _, _, 2, _ => exact False.elim (hne2 rfl)
  | 0, _, 1, _, 1, _ => exact False.elim (hne3 rfl)
  | 0, _, 2, _, 2, _ => exact False.elim (hne3 rfl)
  | 1, _, 0, _, 0, _ => exact False.elim (hne3 rfl)
  | 1, _, 2, _, 2, _ => exact False.elim (hne3 rfl)
  | 2, _, 0, _, 0, _ => exact False.elim (hne3 rfl)
  | 2, _, 1, _, 1, _ => exact False.elim (hne3 rfl)
  | _ + 3, hslt, _, _, _, _ => omega
  | _, _, _ + 3, hjlt, _, _ => omega
  | _, _, _, _, _ + 3, hklt => omega

/-- Pure finite-state verification of `v5_adjacent_hub_sector_pin` against `armParityOk`
    over all `(k, r_sh, r_fr, sh_arm, m_fr) ∈ Fin 3 × Fin 3 × Fin 3 × Fin 3 × Fin 8`. -/
theorem v5_adjacent_hub_sector_pin_finite :
    ∀ (k r_sh r_fr sh_arm : Fin 3) (m_fr : Fin 8),
      armParityOk k r_sh 0 = true →
      armParityOk k r_fr m_fr.val = true →
      ((m_fr.val &&& (1 <<< sh_arm.val)) == 0) = true →
      k = r_sh ∧
      (∀ (j opp : Fin 3), j ≠ sh_arm → opp ≠ sh_arm → j ≠ opp →
        ((m_fr.val &&& (1 <<< j.val)) != 0) = xor (r_sh == opp) (r_fr == opp)) := by
  decide

end V5AdjacentHubSectorPin

/-! ## 4. CEGAR Soundness Bridges (`theorem5_blocking_clause_sound`, `v5_adjacent_hub_sector_pin_sound`) -/

section CegarBridges

/--
**CEGAR Bridge for Theorem 5 (`theorem5_blocking_clause_sound`):**
Any partial assignment cube `cube` whose satisfaction on every planar realization `s`
triggers a Theorem 5a (`L_SubdiskStrip`) or Theorem 5b (`L_OppSubdisk`) contradiction
yields a sound CEGAR blocking clause `blockingClause cube` (via `cegar_oracle_cut_sound`).
-/
theorem theorem5_blocking_clause_sound {S : Type}
    (IsPlanar : S → Prop) (encode : S → Assign) (cube : List Lit)
    (h_forbid : ∀ s : S, IsPlanar s → evalCube (encode s) cube = true → False) :
    ∀ s : S, IsPlanar s → evalClause (encode s) (blockingClause cube) = true := by
  apply cegar_oracle_cut_sound IsPlanar encode cube
  intro s hs
  cases h : evalCube (encode s) cube with
  | false => rfl
  | true => exact False.elim (h_forbid s hs h)

/-- Specialized CEGAR bridge for Theorem 5a (`L_SubdiskStrip`): if every planar realization
    satisfying `cube` exhibits a sub-disk strip pair `(P, p, v)` violating `stripCrossingAllowed`,
    then `blockingClause cube` is sound. -/
theorem theorem5a_strip_blocking_clause_sound {S Point Arc : Type}
    (IsPlanar : S → Prop) (encode : S → Assign) (cube : List Lit)
    (D_of : S → DiskModel Point Arc)
    (P_of : ∀ s : S, SubdiskStripPair (D_of s))
    (p_of v_of : S → Point)
    (h_viol : ∀ s : S, IsPlanar s → evalCube (encode s) cube = true →
      stripCrossingAllowed ((P_of s).region (p_of s))
        ((D_of s).crossOdd (p_of s) (v_of s) (P_of s).w1)
        ((D_of s).crossOdd (p_of s) (v_of s) (P_of s).w2) = false) :
    ∀ s : S, IsPlanar s → evalClause (encode s) (blockingClause cube) = true := by
  apply theorem5_blocking_clause_sound IsPlanar encode cube
  intro s hs hcube
  have hok := (L_SubdiskStrip (P_of s) (p_of s) (v_of s)).2.2.2
  rw [h_viol s hs hcube] at hok
  exact Bool.noConfusion hok

/-- Specialized CEGAR bridge for Theorem 5b (`L_OppSubdisk`): if every planar realization
    satisfying `cube` violates either the opposite-side vertex-chord parity or the
    4-object separation `cr(a1, a2) = 0`, then `blockingClause cube` is sound. -/
theorem theorem5b_opp_subdisk_blocking_clause_sound {S Point Arc : Type}
    (IsPlanar : S → Prop) (encode : S → Assign) (cube : List Lit)
    (D_of : S → DiskModel Point Arc)
    (pw_of : S → Arc) (p1_of p2_of v_of : S → Point)
    (cr1B cr2B cr1w cr2w cr12 : S → Nat)
    (h_opp : ∀ s : S, IsPlanar s → evalCube (encode s) cube = true →
      (D_of s).sideOf (pw_of s) (p1_of s) ≠ (D_of s).sideOf (pw_of s) (p2_of s))
    (h_zero : ∀ s : S, IsPlanar s → evalCube (encode s) cube = true →
      cr1B s = 0 ∧ cr2B s = 0 ∧ cr1w s = 0 ∧ cr2w s = 0)
    (h_witness : ∀ s : S, IsPlanar s →
      cr1B s = 0 → cr2B s = 0 → cr1w s = 0 → cr2w s = 0 → 1 ≤ cr12 s →
      ∃ x : Point, (D_of s).crossOdd (p1_of s) x (pw_of s) = false ∧
                   (D_of s).crossOdd (p2_of s) x (pw_of s) = false)
    (h_viol : ∀ s : S, IsPlanar s → evalCube (encode s) cube = true →
      ((D_of s).crossOdd (p1_of s) (v_of s) (pw_of s) !=
       (D_of s).crossOdd (p2_of s) (v_of s) (pw_of s)) = false ∨
      cr12 s ≠ 0) :
    ∀ s : S, IsPlanar s → evalClause (encode s) (blockingClause cube) = true := by
  apply theorem5_blocking_clause_sound IsPlanar encode cube
  intro s hs hcube
  have ⟨hb1, hb2, hw1, hw2⟩ := h_zero s hs hcube
  have ⟨hpar, hcr0⟩ := L_OppSubdisk (D_of s) (pw_of s) (p1_of s) (p2_of s) (v_of s)
    (cr1B s) (cr2B s) (cr1w s) (cr2w s) (cr12 s)
    (h_opp s hs hcube) hb1 hb2 hw1 hw2 (h_witness s hs)
  cases h_viol s hs hcube with
  | inl hbad => rw [hbad] at hpar; exact Bool.noConfusion hpar
  | inr hne => exact hne hcr0

/--
**CEGAR Bridge for `v5_adjacent_hub_sector_pin` (`v5_adjacent_hub_sector_pin_sound`):**
If every planar realization `s` satisfying `cube` models a `V5` `ThreeSectorHub` and
an adjacent vertex `u ∈ {V4, V6, V10}` sharing arm `sh_arm` with `V5` (zero crossings
on the shared arm and `f sh_arm = false` on the free arm), yet `cube` forces a
crossing bit `f j ≠ xor (r_sh == k) (r_fr == k)` (or mis-pins `H.sector u ≠ r_sh`),
then `blockingClause cube` is sound for all planar realizations.
-/
theorem v5_adjacent_hub_sector_pin_sound {S Point Arc : Type}
    (IsPlanar : S → Prop) (encode : S → Assign) (cube : List Lit)
    (D_of : S → DiskModel Point Arc)
    (H_of : ∀ s : S, ThreeSectorHub (D_of s))
    (u_of psh_of pfr_of : S → Point)
    (sh_of j_of k_of : S → Fin 3)
    (f_of : S → Fin 3 → Bool)
    (h_shared_zero : ∀ s : S, IsPlanar s → evalCube (encode s) cube = true →
      (D_of s).crossOdd (u_of s) (psh_of s) ((H_of s).curve 0) = false ∧
      (D_of s).crossOdd (u_of s) (psh_of s) ((H_of s).curve 1) = false ∧
      (D_of s).crossOdd (u_of s) (psh_of s) ((H_of s).curve 2) = false)
    (h_free_parity : ∀ s : S, IsPlanar s → evalCube (encode s) cube = true →
      (D_of s).crossOdd (u_of s) (pfr_of s) ((H_of s).curve 0) = (f_of s 1 != f_of s 2) ∧
      (D_of s).crossOdd (u_of s) (pfr_of s) ((H_of s).curve 1) = (f_of s 2 != f_of s 0) ∧
      (D_of s).crossOdd (u_of s) (pfr_of s) ((H_of s).curve 2) = (f_of s 0 != f_of s 1) ∧
      f_of s (sh_of s) = false)
    (h_distinct : ∀ s : S, IsPlanar s → evalCube (encode s) cube = true →
      j_of s ≠ sh_of s ∧ k_of s ≠ sh_of s ∧ j_of s ≠ k_of s)
    (h_viol : ∀ s : S, IsPlanar s → evalCube (encode s) cube = true →
      (H_of s).sector (u_of s) ≠ (H_of s).sector (psh_of s) ∨
      f_of s (j_of s) ≠
        xor ((H_of s).sector (psh_of s) == k_of s) ((H_of s).sector (pfr_of s) == k_of s)) :
    ∀ s : S, IsPlanar s → evalClause (encode s) (blockingClause cube) = true := by
  apply cegar_oracle_cut_sound IsPlanar encode cube
  intro s hs
  cases hcube : evalCube (encode s) cube with
  | false => rfl
  | true =>
    have ⟨hs0, hs1, hs2⟩ := h_shared_zero s hs hcube
    have ⟨hf0, hf1, hf2, hno⟩ := h_free_parity s hs hcube
    have ⟨hj, hk, hjk⟩ := h_distinct s hs hcube
    have ⟨hpin, hxor⟩ := v5_adjacent_hub_sector_pin (D_of s) (H_of s)
      (u_of s) (psh_of s) (pfr_of s) (sh_of s) (f_of s)
      hs0 hs1 hs2 hf0 hf1 hf2 hno
    cases h_viol s hs hcube with
    | inl hbad_pin => exact False.elim (hbad_pin hpin)
    | inr hbad_bit => exact False.elim (hbad_bit (hxor (j_of s) (k_of s) hj hk hjk))

end CegarBridges

end Db666

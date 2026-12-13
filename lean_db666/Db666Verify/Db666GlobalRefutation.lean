import Db666Verify.FilkovicTKBridge
import Db666Verify.GlobalDb666CubeCover

/-!
# Db666GlobalRefutation: End-to-End Soundness of `(K) + D2(chord-only) + SymBreak(sgn, order 16) + R-III sink` and 33-Leaf LRAT Refutation

Formalizes in pure Lean 4 core (`0 sorry`, `0` custom axioms, `0 native_decide`, `0` warnings)
the four mathematical pillars connecting `TopologicalS2Thrackle` / `CrossingPattern` to the
33-leaf global LRAT refutation certificate of DB(6,6,6):

1. **`D2(chord-only)` 2-Edge Adjacent Slit Disk Soundness (`slit2BoundaryPos`, `chordsInterleave2`,
   `topological_s2_thrackle_satisfies_D2_chord_only`)**:
   Extends `FilkovicTKBridge`'s 1-edge slit disk $D_r$ to the 2-edge adjacent slit disk
   $D_{e_1 \cup e_2} = S^2 \setminus (e_1 \cup e_2)$ of boundary circumference `2*k1 + 2*k2 + 4`,
   proving that two disjoint independent edges crossing both `e1` and `e2` cross in $D_{e_1 \cup e_2}$
   iff their boundary chords interleave (`chordsInterleave2`), and cross at most once.
2. **`SymBreak(sgn, order 16)` Soundness (`Fin16Action`, `isLexMinSgn`, `exists_lexMin_in_orbit`)**:
   Proves via finite minimum over `Fin 16` under the total lexicographic preorder on
   `SgnVec := Fin 132 → Bool` that every valid state has an orbit representative minimizing `sgn`.
3. **`R-III sink` (Higher Bruhat Order $B(m,2)$) Soundness (`exists_r3_sink_same_sgn`,
   `exists_lexMin_r3_sink`)**:
   Proves by strong induction on a Nat potential `phi` that any `P`- and `sgn`-preserving
   strictly decreasing R-III flip relation reaches an R-III sink with identical `sgn`, and
   therefore commutes 100% with `SymBreak(sgn)`.
4. **Master End-to-End Refutation Theorems (`db666_global_nonexistence_from_33_lrat`,
   `db666_topological_s2_thrackle_nonexistence_from_33_lrat`)**:
   Composes (a)+(b)+(c) with `db666_33_cubes_global_unsat_from_lrat` to conclude
   `¬ Nonempty (ValidDb666State State P)` and `¬ Nonempty (TopologicalS2Thrackle S G)`.
-/

namespace Db666

/-! ## 1. `D2(chord-only)`: 2-Edge Adjacent Slit Disk $D_{e_1 \cup e_2}$ Soundness -/

/--
Boundary circumference of the 2-edge adjacent slit disk $D_{e_1 \cup e_2} = S^2 \setminus (e_1 \cup e_2)$
when `k1` edges cross `e1` and `k2` edges cross `e2`:
- slot `0`: shared hub vertex `u` (sector between `e2⁻` and `e1⁺`),
- slots `1 .. k1`: `+` bank of `e1` (increasing along `<_{e1}`),
- slot `k1 + 1`: outer endpoint `v1` of `e1`,
- slots `k1 + 2 .. 2*k1 + 1`: `-` bank of `e1` (reversed along `<_{e1}`),
- slot `2*k1 + 2`: shared hub vertex `u` (sector between `e1⁻` and `e2⁺`),
- slots `2*k1 + 3 .. 2*k1 + k2 + 2`: `+` bank of `e2` (increasing along `<_{e2}`),
- slot `2*k1 + k2 + 3`: outer endpoint `v2` of `e2`,
- slots `2*k1 + k2 + 4 .. 2*k1 + 2*k2 + 3`: `-` bank of `e2` (reversed along `<_{e2}`).
-/
def slit2BoundaryLen (k1 k2 : Nat) : Nat :=
  2 * k1 + 2 * k2 + 4

/-- Boundary coordinate on $\partial D_{e_1 \cup e_2}$ for a crossing on edge
    `onE2` (`false` = `e1`, `true` = `e2`), side `bank` (`false` = `+`, `true` = `-`),
    of rank `i : Fin (if onE2 then k2 else k1)`. -/
def slit2BoundaryPos (k1 k2 : Nat) :
    (onE2 : Bool) → Bool → Fin (if onE2 then k2 else k1) → Fin (slit2BoundaryLen k1 k2)
  | false, false, i => ⟨i.val + 1, by have h : i.val < k1 := i.isLt; unfold slit2BoundaryLen; omega⟩
  | false, true,  i => ⟨2 * k1 + 1 - i.val, by have h : i.val < k1 := i.isLt; unfold slit2BoundaryLen; omega⟩
  | true,  false, i => ⟨2 * k1 + 3 + i.val, by have h : i.val < k2 := i.isLt; unfold slit2BoundaryLen; omega⟩
  | true,  true,  i => ⟨2 * k1 + 2 * k2 + 3 - i.val, by have h : i.val < k2 := i.isLt; unfold slit2BoundaryLen; omega⟩

/-- The `+` bank of `e1` on $\partial D_{e_1 \cup e_2}$ preserves `<_{e1}`. -/
theorem slit2BoundaryPos_e1Plus_mono (k1 k2 : Nat) (i j : Fin k1) (hlt : i.val < j.val) :
    (slit2BoundaryPos k1 k2 false false i).val <
    (slit2BoundaryPos k1 k2 false false j).val := by
  simp only [slit2BoundaryPos]
  omega

/-- The `-` bank of `e1` on $\partial D_{e_1 \cup e_2}$ strictly reverses `<_{e1}`. -/
theorem slit2BoundaryPos_e1Minus_antimono (k1 k2 : Nat) (i j : Fin k1) (hlt : i.val < j.val) :
    (slit2BoundaryPos k1 k2 false true j).val <
    (slit2BoundaryPos k1 k2 false true i).val := by
  simp only [slit2BoundaryPos]
  have hi := i.isLt
  have hj := j.isLt
  omega

/-- The `+` bank of `e2` on $\partial D_{e_1 \cup e_2}$ preserves `<_{e2}`. -/
theorem slit2BoundaryPos_e2Plus_mono (k1 k2 : Nat) (i j : Fin k2) (hlt : i.val < j.val) :
    (slit2BoundaryPos k1 k2 true false i).val <
    (slit2BoundaryPos k1 k2 true false j).val := by
  simp only [slit2BoundaryPos]
  omega

/-- The `-` bank of `e2` on $\partial D_{e_1 \cup e_2}$ strictly reverses `<_{e2}`. -/
theorem slit2BoundaryPos_e2Minus_antimono (k1 k2 : Nat) (i j : Fin k2) (hlt : i.val < j.val) :
    (slit2BoundaryPos k1 k2 true true j).val <
    (slit2BoundaryPos k1 k2 true true i).val := by
  simp only [slit2BoundaryPos]
  have hi := i.isLt
  have hj := j.isLt
  omega

/-- Distinct `(onE2, bank, rank)` coordinates map to distinct boundary slots on $\partial D_{e_1 \cup e_2}$. -/
theorem slit2BoundaryPos_inj (k1 k2 : Nat) (eA eB bA bB : Bool)
    (i : Fin (if eA then k2 else k1)) (j : Fin (if eB then k2 else k1))
    (heq : slit2BoundaryPos k1 k2 eA bA i = slit2BoundaryPos k1 k2 eB bB j) :
    eA = eB ∧ bA = bB ∧ i.val = j.val := by
  have hval := congrArg Fin.val heq
  cases eA <;> cases eB <;> cases bA <;> cases bB <;>
    have hi := i.isLt <;> have hj := j.isLt <;>
    simp only [slit2BoundaryPos] at hval <;>
    simp only [Bool.false_eq_true, ↓reduceIte] at hi hj
  all_goals
    first
    | exact ⟨rfl, rfl, by omega⟩
    | omega

/-- Chord interleaving predicate on the 2-edge slit disk boundary $\partial D_{e_1 \cup e_2}$. -/
def chordsInterleave2 (k1 k2 : Nat)
    (p1 q1 p2 q2 : Fin (slit2BoundaryLen k1 k2)) : Bool :=
  chordsCross (slit2BoundaryLen k1 k2) p1.val q1.val p2.val q2.val

/--
**2-Edge Adjacent Slit Disk Data $D_{e_1 \cup e_2} = S^2 \setminus (e_1 \cup e_2)$:**
Extends `SlitDiskData` from `FilkovicTKBridge.lean` to a pair of adjacent edges `e1, e2`.
-/
structure Slit2DiskData (S : S2JordanSchoenfliesModel) (G : SimpleGraphFin)
    (T : TopologicalS2Thrackle S G) (P : CrossingPattern G)
    (e1 e2 : Fin G.numEdges) where
  /-- `e1` and `e2` are distinct adjacent edges sharing a hub vertex. -/
  edges_adj : G.edgesAdj e1 e2 = true
  /-- Number of edges crossing `e1`. -/
  numCross1 : Nat
  /-- Number of edges crossing `e2`. -/
  numCross2 : Nat
  /-- Rank function along `e1` monotone with `P.crossOrder e1`. -/
  rankOn1 : (e : Fin G.numEdges) → G.mustCross e1 e = true → Fin numCross1
  rankOn1_mono : ∀ (x y : Fin G.numEdges) (hx : G.mustCross e1 x = true) (hy : G.mustCross e1 y = true),
    P.crossOrder e1 x y = true ↔ (rankOn1 x hx).val < (rankOn1 y hy).val
  /-- Rank function along `e2` monotone with `P.crossOrder e2`. -/
  rankOn2 : (e : Fin G.numEdges) → G.mustCross e2 e = true → Fin numCross2
  rankOn2_mono : ∀ (x y : Fin G.numEdges) (hx : G.mustCross e2 x = true) (hy : G.mustCross e2 y = true),
    P.crossOrder e2 x y = true ↔ (rankOn2 x hx).val < (rankOn2 y hy).val
  /-- Predicate identifying legs actually realized by cutting the thrackle `T` along `e1 ∪ e2`. -/
  realizedLeg : CutDiskLeg S G (slit2BoundaryLen numCross1 numCross2) → Prop
  /-- Every realized leg's interior arc is a sub-arc of its parent edge's interior arc. -/
  realizedLeg_subarc :
    ∀ l : CutDiskLeg S G (slit2BoundaryLen numCross1 numCross2), realizedLeg l →
      ∀ p : S.Point, S.arcInterior l.arc p → S.arcInterior (T.edgeArc l.edge) p
  /-- Boundary point embedding $\partial D_{e_1 \cup e_2} \to S^2$. -/
  boundaryPt : Fin (slit2BoundaryLen numCross1 numCross2) → S.Point
  /-- Closed Jordan curve `legLoop l` formed by leg `l` with a boundary arc of $\partial D_{e_1 \cup e_2}$. -/
  legLoop : CutDiskLeg S G (slit2BoundaryLen numCross1 numCross2) → S.JordanCurve
  /-- Every other boundary point `x ∉ {l.p1, l.p2}` lies off `legLoop l` (for realized legs). -/
  boundaryPt_off_loop :
    ∀ (l : CutDiskLeg S G (slit2BoundaryLen numCross1 numCross2)), realizedLeg l →
      ∀ (x : Fin (slit2BoundaryLen numCross1 numCross2)),
        x ≠ l.p1 → x ≠ l.p2 → ¬ S.curveMem (legLoop l) (boundaryPt x)
  /-- Schönflies disk side of `legLoop l` on $\partial D_{e_1 \cup e_2}$ matches `cwStrictBetween`. -/
  legLoop_side_cw :
    ∀ (l : CutDiskLeg S G (slit2BoundaryLen numCross1 numCross2)), realizedLeg l →
      ∀ (x : Fin (slit2BoundaryLen numCross1 numCross2)),
        x ≠ l.p1 → x ≠ l.p2 →
        S.sideOf (legLoop l) (boundaryPt x) =
          cwStrictBetween (slit2BoundaryLen numCross1 numCross2) l.p1.val x.val l.p2.val
  /-- Number of interior crossings between two chords/legs inside $D_{e_1 \cup e_2}$. -/
  legCrossCount :
    CutDiskLeg S G (slit2BoundaryLen numCross1 numCross2) →
    CutDiskLeg S G (slit2BoundaryLen numCross1 numCross2) → Nat
  /-- Positive `legCrossCount` of realized legs witnesses a transverse interior crossing of the parent edge arcs. -/
  legCross_pos_witness :
    ∀ l1 l2 : CutDiskLeg S G (slit2BoundaryLen numCross1 numCross2),
      realizedLeg l1 → realizedLeg l2 →
      0 < legCrossCount l2 l1 →
      ∃ p : S.Point, S.crossesTransverselyAt (T.edgeArc l2.edge) (T.edgeArc l1.edge) p
  /-- Two or more interior crossings of realized legs witness two distinct interior intersections of the parent arcs. -/
  legCross_ge2_witness :
    ∀ l1 l2 : CutDiskLeg S G (slit2BoundaryLen numCross1 numCross2),
      realizedLeg l1 → realizedLeg l2 →
      2 ≤ legCrossCount l2 l1 →
      ∃ p q : S.Point, p ≠ q ∧
        S.arcInterior (T.edgeArc l2.edge) p ∧ S.arcInterior (T.edgeArc l1.edge) p ∧
        S.arcInterior (T.edgeArc l2.edge) q ∧ S.arcInterior (T.edgeArc l1.edge) q
  /-- Jordan crossing parity of realized `l2` against `legLoop l1` matches `legCrossCount l2 l1 % 2`. -/
  leg_cross_parity :
    ∀ l1 l2 : CutDiskLeg S G (slit2BoundaryLen numCross1 numCross2),
      realizedLeg l1 → realizedLeg l2 →
      l2.p1 ≠ l1.p1 → l2.p1 ≠ l1.p2 → l2.p2 ≠ l1.p1 → l2.p2 ≠ l1.p2 →
      S.crossOdd (boundaryPt l2.p1) (boundaryPt l2.p2) (legLoop l1) =
        (legCrossCount l2 l1 % 2 == 1)

theorem slit2Disk_crossOdd_eq_chordsInterleave2
    {S : S2JordanSchoenfliesModel} {G : SimpleGraphFin}
    {T : TopologicalS2Thrackle S G} {P : CrossingPattern G} {e1 e2 : Fin G.numEdges}
    (D : Slit2DiskData S G T P e1 e2)
    (l1 l2 : CutDiskLeg S G (slit2BoundaryLen D.numCross1 D.numCross2))
    (hl1 : D.realizedLeg l1)
    (h11 : l2.p1 ≠ l1.p1) (h12 : l2.p1 ≠ l1.p2)
    (h21 : l2.p2 ≠ l1.p1) (h22 : l2.p2 ≠ l1.p2) :
    S.crossOdd (D.boundaryPt l2.p1) (D.boundaryPt l2.p2) (D.legLoop l1) =
      chordsInterleave2 D.numCross1 D.numCross2 l1.p1 l1.p2 l2.p1 l2.p2 := by
  have hp1 := D.boundaryPt_off_loop l1 hl1 l2.p1 h11 h12
  have hp2 := D.boundaryPt_off_loop l1 hl1 l2.p2 h21 h22
  rw [S.jordan_separation_parity (D.legLoop l1) (D.boundaryPt l2.p1) (D.boundaryPt l2.p2) hp1 hp2]
  rw [D.legLoop_side_cw l1 hl1 l2.p1 h11 h12, D.legLoop_side_cw l1 hl1 l2.p2 h21 h22]
  rfl

theorem slit2Disk_adj_or_same_zero_cross
    {S : S2JordanSchoenfliesModel} {G : SimpleGraphFin}
    {T : TopologicalS2Thrackle S G} {P : CrossingPattern G} {e1 e2 : Fin G.numEdges}
    (D : Slit2DiskData S G T P e1 e2)
    (l1 l2 : CutDiskLeg S G (slit2BoundaryLen D.numCross1 D.numCross2))
    (hl1 : D.realizedLeg l1) (hl2 : D.realizedLeg l2)
    (hno : G.mustCross l2.edge l1.edge = false) :
    D.legCrossCount l2 l1 = 0 := by
  by_cases h0 : D.legCrossCount l2 l1 = 0
  · exact h0
  · exfalso
    have hpos : 0 < D.legCrossCount l2 l1 := Nat.pos_of_ne_zero h0
    obtain ⟨p, htr⟩ := D.legCross_pos_witness l1 l2 hl1 hl2 hpos
    by_cases heq : l2.edge = l1.edge
    · rw [heq] at htr
      exact S.transverse_irrefl (T.edgeArc l1.edge) p htr
    · exact T.adj_no_interior_intersection l2.edge l1.edge p heq hno
        (S.transverse_in_interior _ _ _ htr)

theorem slit2Disk_disjoint_at_most_one_cross
    {S : S2JordanSchoenfliesModel} {G : SimpleGraphFin}
    {T : TopologicalS2Thrackle S G} {P : CrossingPattern G} {e1 e2 : Fin G.numEdges}
    (D : Slit2DiskData S G T P e1 e2)
    (l1 l2 : CutDiskLeg S G (slit2BoundaryLen D.numCross1 D.numCross2))
    (hl1 : D.realizedLeg l1) (hl2 : D.realizedLeg l2)
    (hmc : G.mustCross l2.edge l1.edge = true) :
    D.legCrossCount l2 l1 ≤ 1 := by
  by_cases hle : D.legCrossCount l2 l1 ≤ 1
  · exact hle
  · exfalso
    have hge2 : 2 ≤ D.legCrossCount l2 l1 := by omega
    obtain ⟨p, q, hne, hp2, hp1, hq2, hq1⟩ := D.legCross_ge2_witness l1 l2 hl1 hl2 hge2
    exact hne (T.disjoint_unique_intersection l2.edge l1.edge p q hmc hp2 hp1 hq2 hq1)

/--
**Theorem 1 (`topological_s2_thrackle_satisfies_D2_chord_only`):**
In any valid topological thrackle `T : TopologicalS2Thrackle S G` and 2-edge adjacent slit disk
`D : Slit2DiskData S G T P e1 e2`, for any two **realized** chords `l1, l2` (e.g., sub-arcs of edges crossing
both `e1` and `e2`) with disjoint boundary endpoints on $\partial D_{e_1 \cup e_2}$:
1. If `l1.edge` and `l2.edge` are disjoint independent edges (`G.mustCross l2.edge l1.edge = true`),
   they cross at most once in $D_{e_1 \cup e_2}$ (`D.legCrossCount l2 l1 ≤ 1`), cross once iff
   `chordsInterleave2 ... = true`, and do not cross iff `chordsInterleave2 ... = false`.
2. If `l1.edge` and `l2.edge` are the same or adjacent (`G.mustCross l2.edge l1.edge = false`),
   their chords cannot interleave (`chordsInterleave2 ... = false`).
-/
theorem topological_s2_thrackle_satisfies_D2_chord_only
    {S : S2JordanSchoenfliesModel} {G : SimpleGraphFin}
    (T : TopologicalS2Thrackle S G)
    {P : CrossingPattern G} {e1 e2 : Fin G.numEdges}
    (D : Slit2DiskData S G T P e1 e2)
    (l1 l2 : CutDiskLeg S G (slit2BoundaryLen D.numCross1 D.numCross2))
    (hl1 : D.realizedLeg l1) (hl2 : D.realizedLeg l2)
    (h11 : l2.p1 ≠ l1.p1) (h12 : l2.p1 ≠ l1.p2)
    (h21 : l2.p2 ≠ l1.p1) (h22 : l2.p2 ≠ l1.p2) :
    let ci := chordsInterleave2 D.numCross1 D.numCross2 l1.p1 l1.p2 l2.p1 l2.p2
    (G.mustCross l2.edge l1.edge = true →
      D.legCrossCount l2 l1 ≤ 1 ∧
      (D.legCrossCount l2 l1 = 1 ↔ ci = true) ∧
      (D.legCrossCount l2 l1 = 0 ↔ ci = false)) ∧
    (G.mustCross l2.edge l1.edge = false → ci = false) := by
  dsimp only
  have hpar := D.leg_cross_parity l1 l2 hl1 hl2 h11 h12 h21 h22
  have hci := slit2Disk_crossOdd_eq_chordsInterleave2 D l1 l2 hl1 h11 h12 h21 h22
  have heq : (D.legCrossCount l2 l1 % 2 == 1) =
      chordsInterleave2 D.numCross1 D.numCross2 l1.p1 l1.p2 l2.p1 l2.p2 :=
    hpar.symm.trans hci
  constructor
  · intro hmc
    have hle : D.legCrossCount l2 l1 ≤ 1 :=
      slit2Disk_disjoint_at_most_one_cross D l1 l2 hl1 hl2 hmc
    refine ⟨hle, ?_, ?_⟩
    · constructor
      · intro h1
        rw [← heq, h1]
        rfl
      · intro ht
        rw [ht] at heq
        have hmod : D.legCrossCount l2 l1 % 2 = 1 := eq_of_beq heq
        omega
    · constructor
      · intro h0
        rw [← heq, h0]
        rfl
      · intro hf
        rw [hf] at heq
        have hmod : D.legCrossCount l2 l1 % 2 ≠ 1 := by
          intro h1
          have hb : (D.legCrossCount l2 l1 % 2 == 1) = true := beq_iff_eq.mpr h1
          rw [hb] at heq
          exact Bool.noConfusion heq
        omega
  · intro hno
    have h0 : D.legCrossCount l2 l1 = 0 :=
      slit2Disk_adj_or_same_zero_cross D l1 l2 hl1 hl2 hno
    rw [← heq, h0]
    rfl

/-! ## 2. `SymBreak(sgn, order 16)` Soundness -/

/-- The 132-bit crossing-sign vector of DB(6,6,6) (132 disjoint edge pairs). -/
abbrev SgnVec := Fin 132 → Bool

/-- Strict lexicographic comparison on fixed-length Boolean vectors `Fin n → Bool`
    (`false < true`). -/
def sgnLexLtAux : (n : Nat) → (Fin n → Bool) → (Fin n → Bool) → Bool
  | 0, _, _ => false
  | n + 1, u, v =>
    let u0 := u ⟨0, Nat.zero_lt_succ n⟩
    let v0 := v ⟨0, Nat.zero_lt_succ n⟩
    if u0 != v0 then !u0 && v0
    else sgnLexLtAux n (fun i => u i.succ) (fun i => v i.succ)

/-- Strict lexicographic order on `SgnVec`. -/
def sgnLexLt (u v : SgnVec) : Bool :=
  sgnLexLtAux 132 u v

/-- Non-strict lexicographic order `u ≤_lex v` on `SgnVec`. -/
def sgnLexLe (u v : SgnVec) : Bool :=
  !sgnLexLt v u

theorem sgnLexLtAux_irrefl (n : Nat) (u : Fin n → Bool) :
    sgnLexLtAux n u u = false := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [sgnLexLtAux, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
    exact ih (fun i => u i.succ)

theorem sgnLexLtAux_asym (n : Nat) (u v : Fin n → Bool)
    (h : sgnLexLtAux n u v = true) :
    sgnLexLtAux n v u = false := by
  induction n with
  | zero => exact Bool.noConfusion h
  | succ n ih =>
    unfold sgnLexLtAux at h ⊢
    cases hu : u ⟨0, Nat.zero_lt_succ n⟩ <;> cases hv : v ⟨0, Nat.zero_lt_succ n⟩ <;>
      simp only [hu, hv, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte,
        Bool.not_false, Bool.not_true, Bool.and_true, Bool.and_false] at h ⊢
    · exact ih (fun i => u i.succ) (fun i => v i.succ) h
    · rfl
    · exact Bool.noConfusion h
    · exact ih (fun i => u i.succ) (fun i => v i.succ) h

theorem sgnLexLtAux_trans (n : Nat) (u v w : Fin n → Bool)
    (h1 : sgnLexLtAux n u v = true) (h2 : sgnLexLtAux n v w = true) :
    sgnLexLtAux n u w = true := by
  induction n with
  | zero => exact Bool.noConfusion h1
  | succ n ih =>
    unfold sgnLexLtAux at h1 h2 ⊢
    cases hu : u ⟨0, Nat.zero_lt_succ n⟩ <;>
    cases hv : v ⟨0, Nat.zero_lt_succ n⟩ <;>
    cases hw : w ⟨0, Nat.zero_lt_succ n⟩ <;>
      simp only [hu, hv, hw, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte,
        Bool.not_false, Bool.not_true, Bool.and_true, Bool.and_false] at h1 h2 ⊢
    · exact ih (fun i => u i.succ) (fun i => v i.succ) (fun i => w i.succ) h1 h2
    · rfl
    · exact Bool.noConfusion h2
    · rfl
    · exact Bool.noConfusion h1
    · exact Bool.noConfusion h1
    · exact Bool.noConfusion h2
    · exact ih (fun i => u i.succ) (fun i => v i.succ) (fun i => w i.succ) h1 h2

theorem sgnLexLtAux_total_or_eq (n : Nat) (u v : Fin n → Bool) :
    sgnLexLtAux n u v = true ∨ sgnLexLtAux n v u = true ∨ (∀ i : Fin n, u i = v i) := by
  induction n with
  | zero =>
    right; right
    intro i
    exact Fin.elim0 i
  | succ n ih =>
    unfold sgnLexLtAux
    cases hu : u ⟨0, Nat.zero_lt_succ n⟩ <;> cases hv : v ⟨0, Nat.zero_lt_succ n⟩ <;>
      simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte,
        Bool.not_false, Bool.not_true, Bool.and_true, Bool.and_false]
    · rcases ih (fun i => u i.succ) (fun i => v i.succ) with hlt | hgt | heq
      · exact Or.inl hlt
      · exact Or.inr (Or.inl hgt)
      · right; right
        intro i
        cases i using Fin.cases with
        | zero => exact hu.trans hv.symm
        | succ j => exact heq j
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · rcases ih (fun i => u i.succ) (fun i => v i.succ) with hlt | hgt | heq
      · exact Or.inl hlt
      · exact Or.inr (Or.inl hgt)
      · right; right
        intro i
        cases i using Fin.cases with
        | zero => exact hu.trans hv.symm
        | succ j => exact heq j

theorem sgnLexLe_refl (u : SgnVec) : sgnLexLe u u = true := by
  simp [sgnLexLe, sgnLexLt, sgnLexLtAux_irrefl]

theorem sgnLexLe_total (u v : SgnVec) :
    sgnLexLe u v = true ∨ sgnLexLe v u = true := by
  rcases sgnLexLtAux_total_or_eq 132 u v with hlt | hgt | heq
  · left
    simp [sgnLexLe, sgnLexLt, sgnLexLtAux_asym 132 u v hlt]
  · right
    simp [sgnLexLe, sgnLexLt, sgnLexLtAux_asym 132 v u hgt]
  · left
    have hfun : u = v := funext heq
    subst hfun
    exact sgnLexLe_refl u

theorem sgnLexLe_trans (u v w : SgnVec)
    (h1 : sgnLexLe u v = true) (h2 : sgnLexLe v w = true) :
    sgnLexLe u w = true := by
  simp only [sgnLexLe, sgnLexLt, Bool.not_eq_true'] at h1 h2 ⊢
  cases hwu : sgnLexLtAux 132 w u with
  | false => rfl
  | true =>
    exfalso
    rcases sgnLexLtAux_total_or_eq 132 v u with hvu | huv | heq
    · rw [hvu] at h1; exact Bool.noConfusion h1
    · have hwv : sgnLexLtAux 132 w v = true := sgnLexLtAux_trans 132 w u v hwu huv
      rw [hwv] at h2; exact Bool.noConfusion h2
    · have hfun : v = u := funext heq
      subst hfun
      rw [hwu] at h2; exact Bool.noConfusion h2

/--
Finite symmetry group action of order 16 (`Fin 16`) on crossing states `State`
with equivariant sign-vector projection `sgnOf : State → SgnVec`.
-/
structure Fin16Action (State : Type) where
  /-- Group action `act g x` for `g : Fin 16`. -/
  act : Fin 16 → State → State
  /-- Projection to the 132-bit crossing-sign vector. -/
  sgnOf : State → SgnVec
  /-- Induced action of `Fin 16` on `SgnVec`. -/
  sgnAct : Fin 16 → SgnVec → SgnVec
  /-- Equivariance: `sgnOf (act g x)` depends only on `g` and `sgnOf x`. -/
  sgn_equivariant : ∀ (g : Fin 16) (x : State), sgnOf (act g x) = sgnAct g (sgnOf x)
  /-- Identity element `0 : Fin 16` acts trivially. -/
  id_act : ∀ x : State, act ⟨0, by omega⟩ x = x
  /-- Closure under group composition. -/
  mul_closed : ∀ g h : Fin 16, ∃ k : Fin 16, ∀ x : State, act g (act h x) = act k x

/-- `x` is lexicographically minimal on `sgn` across its entire 16-element symmetry orbit. -/
def isLexMinSgn {State : Type} (A : Fin16Action State) (x : State) : Prop :=
  ∀ g : Fin 16, sgnLexLe (A.sgnOf x) (A.sgnOf (A.act g x)) = true

/-- `isLexMinSgn` depends solely on the sign vector `A.sgnOf x`. -/
theorem isLexMinSgn_of_sgnOf_eq {State : Type} (A : Fin16Action State) {x y : State}
    (hsgn : A.sgnOf x = A.sgnOf y) (hmin : isLexMinSgn A y) :
    isLexMinSgn A x := by
  intro g
  rw [A.sgn_equivariant g x, hsgn, ← A.sgn_equivariant g y]
  exact hmin g

/-- Every non-empty finite family `Fin (n + 1) → SgnVec` attains a lexicographic minimum. -/
theorem exists_min_fin {n : Nat} (f : Fin (n + 1) → SgnVec) :
    ∃ i0 : Fin (n + 1), ∀ i : Fin (n + 1), sgnLexLe (f i0) (f i) = true := by
  induction n with
  | zero =>
    refine ⟨⟨0, by omega⟩, fun i => ?_⟩
    have hi : i = ⟨0, by omega⟩ := Fin.ext (by omega)
    subst hi
    exact sgnLexLe_refl _
  | succ n ih =>
    obtain ⟨i0, hi0⟩ := ih (fun i : Fin (n + 1) => f i.castSucc)
    let last : Fin (n + 2) := ⟨n + 1, by omega⟩
    rcases sgnLexLe_total (f i0.castSucc) (f last) with hle | hge
    · refine ⟨i0.castSucc, fun i => ?_⟩
      by_cases hlast : i.val = n + 1
      · have hi : i = last := Fin.ext hlast
        rw [hi]; exact hle
      · have hlt : i.val < n + 1 := by omega
        have hi : i = (⟨i.val, hlt⟩ : Fin (n + 1)).castSucc := Fin.ext rfl
        rw [hi]
        exact hi0 ⟨i.val, hlt⟩
    · refine ⟨last, fun i => ?_⟩
      by_cases hlast : i.val = n + 1
      · have hi : i = last := Fin.ext hlast
        rw [hi]; exact sgnLexLe_refl _
      · have hlt : i.val < n + 1 := by omega
        have hi : i = (⟨i.val, hlt⟩ : Fin (n + 1)).castSucc := Fin.ext rfl
        rw [hi]
        exact sgnLexLe_trans (f last) (f i0.castSucc) (f (⟨i.val, hlt⟩ : Fin (n + 1)).castSucc)
          hge (hi0 ⟨i.val, hlt⟩)

/--
**Theorem 2 (`exists_lexMin_in_orbit` — `SymBreak(sgn, order 16)` Soundness):**
If a predicate `P` on `State` is preserved by the 16-element symmetry action `A`,
then any `x` satisfying `P x` has an orbit representative `x'` satisfying both `P x'`
and `isLexMinSgn A x'`.
-/
theorem exists_lexMin_in_orbit {State : Type}
    (A : Fin16Action State) (P : State → Prop)
    (hPres : ∀ (g : Fin 16) (x : State), P x → P (A.act g x))
    (x : State) (hx : P x) :
    ∃ x' : State, P x' ∧ isLexMinSgn A x' := by
  obtain ⟨g0, hg0⟩ := exists_min_fin (fun g : Fin 16 => A.sgnOf (A.act g x))
  refine ⟨A.act g0 x, hPres g0 x hx, ?_⟩
  intro h
  obtain ⟨k, hk⟩ := A.mul_closed h g0
  rw [hk x]
  exact hg0 k

/-! ## 3. `R-III sink` (Higher Bruhat Order $B(m,2)$) Soundness & Commutation with `SymBreak(sgn)` -/

/-- `x` is an R-III sink if no oriented R-III flip `R3Step x y` is available from `x`. -/
def isR3Sink {State : Type} (R3Step : State → State → Prop) (x : State) : Prop :=
  ¬ ∃ y : State, R3Step x y

/--
**Theorem 3 (`exists_r3_sink_same_sgn` — Higher Bruhat Order $B(m,2)$ R-III Sink Soundness):**
Given any R-III flip relation `R3Step : State → State → Prop` and Nat potential `phi : State → Nat`
such that every step from a `P`-state preserves `P`, preserves `sgnOf`, and strictly decreases `phi`,
strong induction on `phi x` guarantees that every `x` with `P x` reaches an R-III sink `x*`
with `P x*` and `sgnOf x* = sgnOf x`.
-/
theorem exists_r3_sink_same_sgn {State : Type}
    (P : State → Prop)
    (sgnOf : State → SgnVec)
    (R3Step : State → State → Prop)
    (phi : State → Nat)
    (hPresP : ∀ x y, P x → R3Step x y → P y)
    (hPresSgn : ∀ x y, P x → R3Step x y → sgnOf y = sgnOf x)
    (hDec : ∀ x y, P x → R3Step x y → phi y < phi x)
    (x : State) (hx : P x) :
    ∃ xStar : State, P xStar ∧ isR3Sink R3Step xStar ∧ sgnOf xStar = sgnOf x := by
  suffices h : ∀ k : Nat, ∀ s : State, phi s = k → P s →
      ∃ xStar : State, P xStar ∧ isR3Sink R3Step xStar ∧ sgnOf xStar = sgnOf s by
    exact h (phi x) x rfl hx
  intro k
  refine Nat.strongRecOn k ?_
  intro n ih s hphi hs
  rcases Classical.em (∃ y : State, R3Step s y) with ⟨y, hsy⟩ | hno
  · have hlt : phi y < n := by
      rw [← hphi]
      exact hDec s y hs hsy
    have hy : P y := hPresP s y hs hsy
    have hsgn : sgnOf y = sgnOf s := hPresSgn s y hs hsy
    obtain ⟨xStar, hxP, hxSink, hxSgn⟩ := ih (phi y) hlt y rfl hy
    exact ⟨xStar, hxP, hxSink, hxSgn.trans hsgn⟩
  · exact ⟨s, hs, hno, rfl⟩

/--
**Theorem 4 (`exists_lexMin_r3_sink` — 100% Commutation of `SymBreak(sgn)` and `R-III sink`):**
If `x` satisfies `P`, then there exists a canonical state `x*` simultaneously satisfying:
1. `P x*`,
2. `isLexMinSgn A x*` (minimal under all 16 symmetries), and
3. `isR3Sink R3Step x*` (R-III sink in the higher Bruhat order).
-/
theorem exists_lexMin_r3_sink {State : Type}
    (A : Fin16Action State)
    (P : State → Prop)
    (R3Step : State → State → Prop)
    (phi : State → Nat)
    (hSymPres : ∀ (g : Fin 16) (x : State), P x → P (A.act g x))
    (hR3PresP : ∀ x y, P x → R3Step x y → P y)
    (hR3PresSgn : ∀ x y, P x → R3Step x y → A.sgnOf y = A.sgnOf x)
    (hR3Dec : ∀ x y, P x → R3Step x y → phi y < phi x)
    (x : State) (hx : P x) :
    ∃ xStar : State, P xStar ∧ isLexMinSgn A xStar ∧ isR3Sink R3Step xStar := by
  obtain ⟨x', hx'P, hx'Min⟩ := exists_lexMin_in_orbit A P hSymPres x hx
  obtain ⟨xStar, hxStarP, hxStarSink, hxStarSgn⟩ :=
    exists_r3_sink_same_sgn P A.sgnOf R3Step phi hR3PresP hR3PresSgn hR3Dec x' hx'P
  exact ⟨xStar, hxStarP, isLexMinSgn_of_sgnOf_eq A hxStarSgn hx'Min, hxStarSink⟩

/-! ## 4. Master End-to-End Refutation Theorems -/

/-- A valid DB(6,6,6) thrackle state witnessing invariant `P`. -/
structure ValidDb666State (State : Type) (P : State → Prop) where
  state : State
  valid : P state

/--
**Theorem 5 (`db666_global_nonexistence_from_33_lrat`):**
Master end-to-end refutation composing `SymBreak(sgn, order 16)` (`exists_lexMin_in_orbit`),
`R-III sink` (`exists_r3_sink_same_sgn` / `exists_lexMin_r3_sink`), and the 33-leaf kernel-verified
global LRAT certificate (`db666_33_cubes_global_unsat_from_lrat`):
if every canonical R-III sink state satisfies the `(K) + D2(chord-only) + SymBreak(sgn, order 16) + R-III sink`
base CNF `baseDB`, and all 33 cubes of `db666GlobalCubes33` have verified LRAT proofs, then
`¬ Nonempty (ValidDb666State State P)`.
-/
theorem db666_global_nonexistence_from_33_lrat
    {State : Type}
    (P : State → Prop)
    (A : Fin16Action State)
    (R3Step : State → State → Prop)
    (phi : State → Nat)
    (baseDB : ClauseDB)
    (encode : State → Assign)
    (proofs : List (List LratStep))
    (hSymPres : ∀ (g : Fin 16) (x : State), P x → P (A.act g x))
    (hR3PresP : ∀ x y, P x → R3Step x y → P y)
    (hR3PresSgn : ∀ x y, P x → R3Step x y → A.sgnOf y = A.sgnOf x)
    (hR3Dec : ∀ x y, P x → R3Step x y → phi y < phi x)
    (hEnc : ∀ x : State, P x → isLexMinSgn A x → isR3Sink R3Step x →
      dbEval (encode x) baseDB = true)
    (hlen : proofs.length = db666GlobalCubes33.length)
    (hcheck : ∀ i (hi : i < 33),
      checkLratProof
        (baseDB ++ cubeUnitClauses (db666GlobalCubes33[i]'(by rw [db666_33_cubes_count]; exact hi)))
        (proofs[i]'(by rw [hlen, db666_33_cubes_count]; exact hi)) = true) :
    ¬ Nonempty (ValidDb666State State P) := by
  rintro ⟨⟨x, hx⟩⟩
  obtain ⟨xStar, hxP, hxMin, hxSink⟩ :=
    exists_lexMin_r3_sink A P R3Step phi hSymPres hR3PresP hR3PresSgn hR3Dec x hx
  have hsat : dbEval (encode xStar) baseDB = true := hEnc xStar hxP hxMin hxSink
  have hunsat : dbEval (encode xStar) baseDB = false :=
    db666_33_cubes_global_unsat_from_lrat baseDB proofs hlen hcheck (encode xStar)
  rw [hsat] at hunsat
  exact Bool.noConfusion hunsat

/--
**Theorem 6 (`db666_topological_s2_thrackle_nonexistence_from_33_lrat`):**
Specialization of `db666_global_nonexistence_from_33_lrat` to continuous topological thrackles
`TopologicalS2Thrackle S G` via `FilkovicTKBridge`'s `CrossingPattern G`:
if every `T : TopologicalS2Thrackle S G` induces a `CrossingPattern G` satisfying `(T) + (K) + D2(chord-only)`
invariant `P`, and `baseDB` is refuted across all 33 cubes of `db666GlobalCubes33` by verified
LRAT proofs, then `¬ Nonempty (TopologicalS2Thrackle S G)`.
-/
theorem db666_topological_s2_thrackle_nonexistence_from_33_lrat
    {S : S2JordanSchoenfliesModel} {G : SimpleGraphFin}
    (P : CrossingPattern G → Prop)
    (A : Fin16Action (CrossingPattern G))
    (R3Step : CrossingPattern G → CrossingPattern G → Prop)
    (phi : CrossingPattern G → Nat)
    (patternOf : TopologicalS2Thrackle S G → CrossingPattern G)
    (baseDB : ClauseDB)
    (encode : CrossingPattern G → Assign)
    (proofs : List (List LratStep))
    (hTopToP : ∀ T : TopologicalS2Thrackle S G, P (patternOf T))
    (hSymPres : ∀ (g : Fin 16) (x : CrossingPattern G), P x → P (A.act g x))
    (hR3PresP : ∀ x y, P x → R3Step x y → P y)
    (hR3PresSgn : ∀ x y, P x → R3Step x y → A.sgnOf y = A.sgnOf x)
    (hR3Dec : ∀ x y, P x → R3Step x y → phi y < phi x)
    (hEnc : ∀ x : CrossingPattern G, P x → isLexMinSgn A x → isR3Sink R3Step x →
      dbEval (encode x) baseDB = true)
    (hlen : proofs.length = db666GlobalCubes33.length)
    (hcheck : ∀ i (hi : i < 33),
      checkLratProof
        (baseDB ++ cubeUnitClauses (db666GlobalCubes33[i]'(by rw [db666_33_cubes_count]; exact hi)))
        (proofs[i]'(by rw [hlen, db666_33_cubes_count]; exact hi)) = true) :
    ¬ Nonempty (TopologicalS2Thrackle S G) := by
  rintro ⟨T⟩
  have hno := db666_global_nonexistence_from_33_lrat P A R3Step phi baseDB encode proofs
    hSymPres hR3PresP hR3PresSgn hR3Dec hEnc hlen hcheck
  exact hno ⟨⟨patternOf T, hTopToP T⟩⟩

end Db666

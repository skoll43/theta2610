import Db666Verify.ThetaAllTwistedSanity
import Db666Verify.Theta2610GlobalRefutation
import Db666Verify.Theta288GlobalRefutation

/-!
# ThetaLpsParity: Constructive Rotation Extraction & Combinatorial LPS Parity for $\Theta(2,6,10)$ and $\Theta(2,8,8)$

Closes two concrete obligations on the topological bridge in pure Lean 4 core
(`0 sorry`, `0` custom axioms, `0 native_decide`, `0` warnings):

1. **Constructive Original-Vertex Rotation Extraction (`origSigmaFin`)**:
   From ANY `T : TopologicalS2Thrackle S G`, pulls back `T.sigma` along `T.endpointDart`
   and `T.endpointDartInv` to obtain a permutation `T.origSigmaFin : Fin (2 * G.numEdges) → Fin (2 * G.numEdges)`
   that preserves `origDartVert G` and forms a single cycle of length `G.vertexDeg v` around
   every original vertex `v`.
2. **Exact Transport to the Four Explicit Maps (`extractTheta2610_matches_poleRotation`,
   `extractTheta288_matches_poleRotation`)**:
   With **zero extra hypotheses** on `T`, proves that `T.origSigmaFin` agrees dart-for-dart
   on all 36 darts with `thetaPoleRotation r.1 r.2` (for $\Theta(2,6,10)$) and
   `theta288PoleRotation r.1 r.2` (for $\Theta(2,8,8)$), where `r : Bool × Bool` records
   the local cyclic orientation at poles `0` and `1`.
3. **Exact Path-Pair Crossing Counts & LPS Parity Dichotomy**:
   Verifies from `SimpleGraphFin.mustCross` that the cross-path edge crossings satisfy:
   - $\Theta(2,6,10)$: `|X(A,B)| = 10`, `|X(A,C)| = 18`, `|X(B,C)| = 58`, sum `= 86` (even).
   - $\Theta(2,8,8)$: `|X(A,B)| = 14`, `|X(A,C)| = 14`, `|X(B,C)| = 62`, sum `= 90` (even).
   Together with the general LPS parity theorem `lps_theta_parity_forbids_rot0`, any
   drawing obeying the spherical $\mathbb{F}_2$ cycle-intersection parity law
   (`(|X(A,B)| + |X(A,C)| + |X(B,C)| + 1_{rot0}) % 2 = 0`) forbids `rot0` on both
   $\Theta(2,6,10)$ and $\Theta(2,8,8)`.
-/

namespace Db666

/-! ## 1. Constructive Extraction of Original-Vertex Rotation from `TopologicalS2Thrackle` -/

/-- Pack an original-graph dart `(e, b)` into `Fin (2 * m)` as `2 * e + (if b then 1 else 0)`. -/
def packOrigDart {m : Nat} (eb : Fin m × Bool) : Fin (2 * m) :=
  ⟨2 * eb.1.val + (if eb.2 then 1 else 0), by
    cases eb.2 <;> simp <;> omega⟩

/-- Unpack `d : Fin (2 * m)` into `(e, b) : Fin m × Bool`. -/
def unpackOrigDart {m : Nat} (d : Fin (2 * m)) : Fin m × Bool :=
  (⟨d.val / 2, by omega⟩, decide (d.val % 2 = 1))

theorem unpack_packOrigDart {m : Nat} (eb : Fin m × Bool) :
    unpackOrigDart (packOrigDart eb) = eb := by
  rcases eb with ⟨⟨e, he⟩, b⟩
  cases b <;> apply Prod.ext <;> simp [unpackOrigDart, packOrigDart] <;> omega

theorem pack_unpackOrigDart {m : Nat} (d : Fin (2 * m)) :
    packOrigDart (unpackOrigDart d) = d := by
  rcases d with ⟨k, hk⟩
  apply Fin.ext
  unfold packOrigDart unpackOrigDart
  by_cases hodd : k % 2 = 1 <;> simp [hodd] <;> omega

/-- Origin vertex of a packed original-graph dart `d : Fin (2 * G.numEdges)`. -/
def origDartVert (G : SimpleGraphFin) (d : Fin (2 * G.numEdges)) : Fin G.numVerts :=
  let eb := unpackOrigDart d
  if eb.2 then (G.endpoints eb.1).2 else (G.endpoints eb.1).1

/-- Pullback of `T.sigma` to original-graph darts `Fin (2 * G.numEdges)`. -/
def TopologicalS2Thrackle.origSigmaFin {S : S2JordanSchoenfliesModel} {G : SimpleGraphFin}
    (T : TopologicalS2Thrackle S G) (d : Fin (2 * G.numEdges)) : Fin (2 * G.numEdges) :=
  let eb := unpackOrigDart d
  let x := T.endpointDart eb.1 eb.2
  have hx : ∃ v, T.dartVert (T.sigma x) = Sum.inl v :=
    ⟨origDartVert G d, by rw [T.dartVert_sigma, T.endpointDart_vert]; rfl⟩
  packOrigDart (T.endpointDartInv (T.sigma x) hx)

/-- `T.endpointDart` commutes with `T.origSigmaFin` and `T.sigma`. -/
theorem TopologicalS2Thrackle.endpointDart_origSigmaFin
    {S : S2JordanSchoenfliesModel} {G : SimpleGraphFin}
    (T : TopologicalS2Thrackle S G) (d : Fin (2 * G.numEdges)) :
    T.endpointDart (unpackOrigDart (T.origSigmaFin d)).1 (unpackOrigDart (T.origSigmaFin d)).2 =
      T.sigma (T.endpointDart (unpackOrigDart d).1 (unpackOrigDart d).2) := by
  unfold TopologicalS2Thrackle.origSigmaFin
  rw [unpack_packOrigDart]
  exact T.endpointDart_right_inv _ _

/-- Iterating `T.origSigmaFin` commutes with iterating `T.sigma` on endpoint darts. -/
theorem TopologicalS2Thrackle.endpointDart_iter_origSigmaFin
    {S : S2JordanSchoenfliesModel} {G : SimpleGraphFin}
    (T : TopologicalS2Thrackle S G) (k : Nat) (d : Fin (2 * G.numEdges)) :
    T.endpointDart (unpackOrigDart (iterFun T.origSigmaFin k d)).1
                   (unpackOrigDart (iterFun T.origSigmaFin k d)).2 =
      iterFun T.sigma k (T.endpointDart (unpackOrigDart d).1 (unpackOrigDart d).2) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [iterFun]
    rw [T.endpointDart_origSigmaFin, ih]

/-- `T.origSigmaFin` preserves the original vertex of every dart. -/
theorem TopologicalS2Thrackle.origSigmaFin_preserves_vert
    {S : S2JordanSchoenfliesModel} {G : SimpleGraphFin}
    (T : TopologicalS2Thrackle S G) (d : Fin (2 * G.numEdges)) :
    origDartVert G (T.origSigmaFin d) = origDartVert G d := by
  have h1 : T.dartVert (T.endpointDart (unpackOrigDart (T.origSigmaFin d)).1
                                       (unpackOrigDart (T.origSigmaFin d)).2) =
            Sum.inl (origDartVert G (T.origSigmaFin d)) :=
    T.endpointDart_vert _ _
  rw [T.endpointDart_origSigmaFin, T.dartVert_sigma, T.endpointDart_vert] at h1
  exact (Sum.inl.inj h1).symm

/-- `T.endpointDart` is injective on `Fin (2 * G.numEdges)`. -/
theorem TopologicalS2Thrackle.endpointDart_pack_inj
    {S : S2JordanSchoenfliesModel} {G : SimpleGraphFin}
    (T : TopologicalS2Thrackle S G) {d₁ d₂ : Fin (2 * G.numEdges)}
    (h : T.endpointDart (unpackOrigDart d₁).1 (unpackOrigDart d₁).2 =
         T.endpointDart (unpackOrigDart d₂).1 (unpackOrigDart d₂).2) :
    d₁ = d₂ := by
  have h1 := T.endpointDart_left_inv (unpackOrigDart d₁).1 (unpackOrigDart d₁).2
  have h2 := T.endpointDart_left_inv (unpackOrigDart d₂).1 (unpackOrigDart d₂).2
  have hinv : T.endpointDartInv (T.endpointDart (unpackOrigDart d₁).1 (unpackOrigDart d₁).2)
                ⟨_, T.endpointDart_vert _ _⟩ =
              T.endpointDartInv (T.endpointDart (unpackOrigDart d₂).1 (unpackOrigDart d₂).2)
                ⟨_, T.endpointDart_vert _ _⟩ := by
    congr 1
  rw [h1, h2] at hinv
  have heq : unpackOrigDart d₁ = unpackOrigDart d₂ := by
    apply Prod.ext
    · exact congrArg Prod.fst hinv
    · exact congrArg Prod.snd hinv
  rw [← pack_unpackOrigDart d₁, ← pack_unpackOrigDart d₂, heq]

/-- Around every original vertex `v` of degree `k ≥ 1`, `T.origSigmaFin` is a single
    cycle of exact period `k`. -/
theorem TopologicalS2Thrackle.origSigmaFin_single_cycle
    {S : S2JordanSchoenfliesModel} {G : SimpleGraphFin}
    (T : TopologicalS2Thrackle S G) (d : Fin (2 * G.numEdges))
    (hdeg : 1 ≤ G.vertexDeg (origDartVert G d)) :
    (∀ j, 1 ≤ j → j < G.vertexDeg (origDartVert G d) → iterFun T.origSigmaFin j d ≠ d) ∧
    iterFun T.origSigmaFin (G.vertexDeg (origDartVert G d)) d = d := by
  have hv : T.dartVert (T.endpointDart (unpackOrigDart d).1 (unpackOrigDart d).2) =
            Sum.inl (origDartVert G d) :=
    T.endpointDart_vert _ _
  obtain ⟨hlt, heq⟩ := T.origVert_single_cycle (origDartVert G d) _ hv hdeg
  refine ⟨?_, ?_⟩
  · intro j hj1 hjk hcontra
    apply hlt j hj1 hjk
    rw [← T.endpointDart_iter_origSigmaFin j d, hcontra]
  · apply T.endpointDart_pack_inj
    rw [T.endpointDart_iter_origSigmaFin, heq]

/-! ## 2. Degree-3 Cyclic Dichotomy Lemma -/

/-- If a vertex has exactly three incident darts `a, b, c`, any vertex-preserving map `f`
    whose orbit on `a` has exact period 3 is either `(a → b → c → a)` or `(a → c → b → a)`. -/
private theorem deg3_dichotomy {n : Nat} {f : Fin n → Fin n} {a b c : Fin n}
    (hdom : ∀ x, x = a ∨ x = b ∨ x = c → f x = a ∨ f x = b ∨ f x = c)
    (h1 : f a ≠ a) (h2 : f (f a) ≠ a) (h3 : f (f (f a)) = a) :
    (f a = b ∧ f b = c ∧ f c = a) ∨ (f a = c ∧ f c = b ∧ f b = a) := by
  rcases hdom a (Or.inl rfl) with ha | hb | hc
  · exact absurd ha h1
  · left
    have hfb : f b = a ∨ f b = b ∨ f b = c := hdom b (Or.inr (Or.inl rfl))
    rcases hfb with hba | hbb | hbc
    · exfalso; rw [hb] at h2; exact h2 hba
    · exfalso; rw [hb, hbb, hbb] at h3; exact h1 (hb.trans h3)
    · refine ⟨hb, hbc, ?_⟩
      rw [hb, hbc] at h3
      exact h3
  · right
    have hfc : f c = a ∨ f c = b ∨ f c = c := hdom c (Or.inr (Or.inr rfl))
    rcases hfc with hca | hcb | hcc
    · exfalso; rw [hc] at h2; exact h2 hca
    · refine ⟨hc, hcb, ?_⟩
      rw [hc, hcb] at h3
      exact h3
    · exfalso; rw [hc, hcc, hcc] at h3; exact h1 (hc.trans h3)

/-! ## 3. Exact Transport of Any `TopologicalS2Thrackle` on $\Theta(2,6,10)$ and $\Theta(2,8,8)$ -/

/-- Canonical pole-orientation bits `(reverseFirst, reverseSecond)` extracted directly from
    any `T : TopologicalS2Thrackle S theta2610SimpleGraph`. -/
def extractTheta2610PoleBits {S : S2JordanSchoenfliesModel}
    (T : TopologicalS2Thrackle S theta2610SimpleGraph) : Bool × Bool :=
  (decide (T.origSigmaFin ⟨0, by decide⟩ = ⟨16, by decide⟩),
   decide (T.origSigmaFin ⟨3, by decide⟩ = ⟨35, by decide⟩))

/-- Canonical `Theta2610Rot` extracted from any `T : TopologicalS2Thrackle S theta2610SimpleGraph`. -/
def theta2610RotOf {S : S2JordanSchoenfliesModel}
    (T : TopologicalS2Thrackle S theta2610SimpleGraph) : Theta2610Rot :=
  let r := extractTheta2610PoleBits T
  if r.1 == r.2 then .rot0 else .rot1

private theorem theta2610_pole0_dom (d : Fin 36) :
    origDartVert theta2610SimpleGraph d = ⟨0, by decide⟩ ↔
      d = ⟨0, by decide⟩ ∨ d = ⟨4, by decide⟩ ∨ d = ⟨16, by decide⟩ := by
  have hall : (List.finRange 36).all (fun d =>
      (origDartVert theta2610SimpleGraph d == ⟨0, by decide⟩) ==
      (d == ⟨0, by decide⟩ || d == ⟨4, by decide⟩ || d == ⟨16, by decide⟩)) = true := by decide
  have hm := (List.all_eq_true.mp hall) d (List.mem_finRange d)
  simp only [beq_iff_eq] at hm
  constructor
  · intro h; have : (d = ⟨0, by decide⟩ ∨ d = ⟨4, by decide⟩) ∨ d = ⟨16, by decide⟩ := by
      have h1 : (origDartVert theta2610SimpleGraph d == ⟨0, by decide⟩) = true := beq_iff_eq.mpr h
      rw [hm] at h1; simpa [Bool.or_eq_true, beq_iff_eq] using h1
    rcases this with (h1 | h2) | h3
    · exact Or.inl h1
    · exact Or.inr (Or.inl h2)
    · exact Or.inr (Or.inr h3)
  · intro h
    have h1 : (d == ⟨0, by decide⟩ || d == ⟨4, by decide⟩ || d == ⟨16, by decide⟩) = true := by
      rcases h with rfl | rfl | rfl <;> decide
    rw [← hm] at h1
    exact beq_iff_eq.mp h1

private theorem theta2610_pole1_dom (d : Fin 36) :
    origDartVert theta2610SimpleGraph d = ⟨1, by decide⟩ ↔
      d = ⟨3, by decide⟩ ∨ d = ⟨15, by decide⟩ ∨ d = ⟨35, by decide⟩ := by
  have hall : (List.finRange 36).all (fun d =>
      (origDartVert theta2610SimpleGraph d == ⟨1, by decide⟩) ==
      (d == ⟨3, by decide⟩ || d == ⟨15, by decide⟩ || d == ⟨35, by decide⟩)) = true := by decide
  have hm := (List.all_eq_true.mp hall) d (List.mem_finRange d)
  simp only [beq_iff_eq] at hm
  constructor
  · intro h; have h1 : (origDartVert theta2610SimpleGraph d == ⟨1, by decide⟩) = true := beq_iff_eq.mpr h
    rw [hm] at h1
    simp only [Bool.or_eq_true, beq_iff_eq] at h1
    rcases h1 with (h1 | h2) | h3
    · exact Or.inl h1
    · exact Or.inr (Or.inl h2)
    · exact Or.inr (Or.inr h3)
  · intro h
    have h1 : (d == ⟨3, by decide⟩ || d == ⟨15, by decide⟩ || d == ⟨35, by decide⟩) = true := by
      rcases h with rfl | rfl | rfl <;> decide
    rw [← hm] at h1
    exact beq_iff_eq.mp h1

private theorem theta2610_deg2_unique (d : Fin 36) (x : Fin 36) :
    origDartVert theta2610SimpleGraph d ≠ ⟨0, by decide⟩ →
    origDartVert theta2610SimpleGraph d ≠ ⟨1, by decide⟩ →
    origDartVert theta2610SimpleGraph x = origDartVert theta2610SimpleGraph d →
    x ≠ d →
    x.val = (thetaPoleRotation false false)[d.val]! := by
  have hall : (List.finRange 36).all (fun d => (List.finRange 36).all (fun x =>
      (origDartVert theta2610SimpleGraph d == ⟨0, by decide⟩) ||
      (origDartVert theta2610SimpleGraph d == ⟨1, by decide⟩) ||
      !(origDartVert theta2610SimpleGraph x == origDartVert theta2610SimpleGraph d) ||
      (x == d) ||
      (x.val == (thetaPoleRotation false false)[d.val]!))) = true := by decide
  intro h0 h1 hv hne
  have hm := (List.all_eq_true.mp ((List.all_eq_true.mp hall) d (List.mem_finRange d))) x (List.mem_finRange x)
  simp only [Bool.or_eq_true, Bool.not_eq_true', beq_eq_false_iff_ne, beq_iff_eq] at hm
  rcases hm with (((h | h) | h) | h) | h
  · exact absurd h h0
  · exact absurd h h1
  · exact absurd hv h
  · exact absurd h hne
  · exact h

private theorem theta2610_deg2_array_indep (r0 r1 : Bool) (d : Fin 36) :
    origDartVert theta2610SimpleGraph d ≠ ⟨0, by decide⟩ →
    origDartVert theta2610SimpleGraph d ≠ ⟨1, by decide⟩ →
    (thetaPoleRotation r0 r1)[d.val]! = (thetaPoleRotation false false)[d.val]! := by
  have hall : ∀ (a b : Bool), (List.finRange 36).all (fun d =>
      (origDartVert theta2610SimpleGraph d == ⟨0, by decide⟩) ||
      (origDartVert theta2610SimpleGraph d == ⟨1, by decide⟩) ||
      ((thetaPoleRotation a b)[d.val]! == (thetaPoleRotation false false)[d.val]!)) = true := by
    intro a b; cases a <;> cases b <;> decide
  intro h0 h1
  have hm := (List.all_eq_true.mp (hall r0 r1)) d (List.mem_finRange d)
  simp only [Bool.or_eq_true, beq_iff_eq] at hm
  rcases hm with (h | h) | h
  · exact absurd h h0
  · exact absurd h h1
  · exact h

/-- **Exact Transport Theorem for $\Theta(2,6,10)$**:
    For ANY `T : TopologicalS2Thrackle S theta2610SimpleGraph`, its induced original-vertex
    rotation `T.origSigmaFin` agrees dart-for-dart on all 36 darts with `thetaPoleRotation r.1 r.2`,
    with **zero extra hypotheses**. -/
theorem extractTheta2610_matches_poleRotation {S : S2JordanSchoenfliesModel}
    (T : TopologicalS2Thrackle S theta2610SimpleGraph) (d : Fin 36) :
    (T.origSigmaFin d).val =
      (thetaPoleRotation (extractTheta2610PoleBits T).1 (extractTheta2610PoleBits T).2)[d.val]! := by
  have hp0_deg : theta2610SimpleGraph.vertexDeg (origDartVert theta2610SimpleGraph ⟨0, by decide⟩) = 3 := by
    decide
  obtain ⟨hp0_lt, hp0_eq⟩ := T.origSigmaFin_single_cycle ⟨0, by decide⟩ (by omega)
  rw [hp0_deg] at hp0_lt hp0_eq
  have hp0_dich :
      (T.origSigmaFin ⟨0, by decide⟩ = ⟨4, by decide⟩ ∧
       T.origSigmaFin ⟨4, by decide⟩ = ⟨16, by decide⟩ ∧
       T.origSigmaFin ⟨16, by decide⟩ = ⟨0, by decide⟩) ∨
      (T.origSigmaFin ⟨0, by decide⟩ = ⟨16, by decide⟩ ∧
       T.origSigmaFin ⟨16, by decide⟩ = ⟨4, by decide⟩ ∧
       T.origSigmaFin ⟨4, by decide⟩ = ⟨0, by decide⟩) :=
    deg3_dichotomy
      (fun x hx => (theta2610_pole0_dom _).mp
        ((T.origSigmaFin_preserves_vert x).trans ((theta2610_pole0_dom x).mpr hx)))
      (hp0_lt 1 (by omega) (by omega))
      (hp0_lt 2 (by omega) (by omega))
      hp0_eq
  have hp1_deg : theta2610SimpleGraph.vertexDeg (origDartVert theta2610SimpleGraph ⟨3, by decide⟩) = 3 := by
    decide
  obtain ⟨hp1_lt, hp1_eq⟩ := T.origSigmaFin_single_cycle ⟨3, by decide⟩ (by omega)
  rw [hp1_deg] at hp1_lt hp1_eq
  have hp1_dich :
      (T.origSigmaFin ⟨3, by decide⟩ = ⟨15, by decide⟩ ∧
       T.origSigmaFin ⟨15, by decide⟩ = ⟨35, by decide⟩ ∧
       T.origSigmaFin ⟨35, by decide⟩ = ⟨3, by decide⟩) ∨
      (T.origSigmaFin ⟨3, by decide⟩ = ⟨35, by decide⟩ ∧
       T.origSigmaFin ⟨35, by decide⟩ = ⟨15, by decide⟩ ∧
       T.origSigmaFin ⟨15, by decide⟩ = ⟨3, by decide⟩) :=
    deg3_dichotomy
      (fun x hx => (theta2610_pole1_dom _).mp
        ((T.origSigmaFin_preserves_vert x).trans ((theta2610_pole1_dom x).mpr hx)))
      (hp1_lt 1 (by omega) (by omega))
      (hp1_lt 2 (by omega) (by omega))
      hp1_eq
  by_cases hv0 : origDartVert theta2610SimpleGraph d = ⟨0, by decide⟩
  · rcases (theta2610_pole0_dom d).mp hv0 with rfl | rfl | rfl
    · rcases hp0_dich with ⟨h0, _, _⟩ | ⟨h0, _, _⟩ <;>
      exact (congrArg Fin.val h0).trans (by unfold extractTheta2610PoleBits; rw [h0]; cases decide (T.origSigmaFin ⟨3, by decide⟩ = ⟨35, by decide⟩) <;> decide)
    · rcases hp0_dich with ⟨h0, h4, _⟩ | ⟨h0, _, h4⟩ <;>
      exact (congrArg Fin.val h4).trans (by unfold extractTheta2610PoleBits; rw [h0]; cases decide (T.origSigmaFin ⟨3, by decide⟩ = ⟨35, by decide⟩) <;> decide)
    · rcases hp0_dich with ⟨h0, _, h16⟩ | ⟨h0, h16, _⟩ <;>
      exact (congrArg Fin.val h16).trans (by unfold extractTheta2610PoleBits; rw [h0]; cases decide (T.origSigmaFin ⟨3, by decide⟩ = ⟨35, by decide⟩) <;> decide)
  · by_cases hv1 : origDartVert theta2610SimpleGraph d = ⟨1, by decide⟩
    · rcases (theta2610_pole1_dom d).mp hv1 with rfl | rfl | rfl
      · rcases hp1_dich with ⟨h3, _, _⟩ | ⟨h3, _, _⟩ <;>
        exact (congrArg Fin.val h3).trans (by unfold extractTheta2610PoleBits; rw [h3]; cases decide (T.origSigmaFin ⟨0, by decide⟩ = ⟨16, by decide⟩) <;> decide)
      · rcases hp1_dich with ⟨h3, h15, _⟩ | ⟨h3, _, h15⟩ <;>
        exact (congrArg Fin.val h15).trans (by unfold extractTheta2610PoleBits; rw [h3]; cases decide (T.origSigmaFin ⟨0, by decide⟩ = ⟨16, by decide⟩) <;> decide)
      · rcases hp1_dich with ⟨h3, _, h35⟩ | ⟨h3, h35, _⟩ <;>
        exact (congrArg Fin.val h35).trans (by unfold extractTheta2610PoleBits; rw [h3]; cases decide (T.origSigmaFin ⟨0, by decide⟩ = ⟨16, by decide⟩) <;> decide)
    · have hdeg2 : theta2610SimpleGraph.vertexDeg (origDartVert theta2610SimpleGraph d) = 2 := by
        have hvge : 2 ≤ (origDartVert theta2610SimpleGraph d).val := by
          have hne0 : (origDartVert theta2610SimpleGraph d).val ≠ 0 :=
            fun h => hv0 (Fin.ext h)
          have hne1 : (origDartVert theta2610SimpleGraph d).val ≠ 1 :=
            fun h => hv1 (Fin.ext h)
          omega
        exact theta2610_degree_sequence.2.2 _ hvge
      obtain ⟨hlt, _⟩ := T.origSigmaFin_single_cycle d (by omega)
      have hne : T.origSigmaFin d ≠ d := hlt 1 (by omega) (by omega)
      rw [theta2610_deg2_array_indep _ _ d hv0 hv1]
      exact theta2610_deg2_unique d (T.origSigmaFin d) hv0 hv1 (T.origSigmaFin_preserves_vert d) hne

/-- Canonical pole-orientation bits `(reverseFirst, reverseSecond)` extracted directly from
    any `T : TopologicalS2Thrackle S theta288SimpleGraph`. -/
def extractTheta288PoleBits {S : S2JordanSchoenfliesModel}
    (T : TopologicalS2Thrackle S theta288SimpleGraph) : Bool × Bool :=
  (decide (T.origSigmaFin ⟨0, by decide⟩ = ⟨20, by decide⟩),
   decide (T.origSigmaFin ⟨3, by decide⟩ = ⟨35, by decide⟩))

/-- Canonical `Theta288Rot` extracted from any `T : TopologicalS2Thrackle S theta288SimpleGraph`. -/
def theta288RotOf {S : S2JordanSchoenfliesModel}
    (T : TopologicalS2Thrackle S theta288SimpleGraph) : Theta288Rot :=
  let r := extractTheta288PoleBits T
  if r.1 == r.2 then .rot0 else .rot1

private theorem theta288_pole0_dom (d : Fin 36) :
    origDartVert theta288SimpleGraph d = ⟨0, by decide⟩ ↔
      d = ⟨0, by decide⟩ ∨ d = ⟨4, by decide⟩ ∨ d = ⟨20, by decide⟩ := by
  have hall : (List.finRange 36).all (fun d =>
      (origDartVert theta288SimpleGraph d == ⟨0, by decide⟩) ==
      (d == ⟨0, by decide⟩ || d == ⟨4, by decide⟩ || d == ⟨20, by decide⟩)) = true := by decide
  have hm := (List.all_eq_true.mp hall) d (List.mem_finRange d)
  simp only [beq_iff_eq] at hm
  constructor
  · intro h; have h1 : (origDartVert theta288SimpleGraph d == ⟨0, by decide⟩) = true := beq_iff_eq.mpr h
    rw [hm] at h1
    simp only [Bool.or_eq_true, beq_iff_eq] at h1
    rcases h1 with (h1 | h2) | h3
    · exact Or.inl h1
    · exact Or.inr (Or.inl h2)
    · exact Or.inr (Or.inr h3)
  · intro h
    have h1 : (d == ⟨0, by decide⟩ || d == ⟨4, by decide⟩ || d == ⟨20, by decide⟩) = true := by
      rcases h with rfl | rfl | rfl <;> decide
    rw [← hm] at h1
    exact beq_iff_eq.mp h1

private theorem theta288_pole1_dom (d : Fin 36) :
    origDartVert theta288SimpleGraph d = ⟨1, by decide⟩ ↔
      d = ⟨3, by decide⟩ ∨ d = ⟨19, by decide⟩ ∨ d = ⟨35, by decide⟩ := by
  have hall : (List.finRange 36).all (fun d =>
      (origDartVert theta288SimpleGraph d == ⟨1, by decide⟩) ==
      (d == ⟨3, by decide⟩ || d == ⟨19, by decide⟩ || d == ⟨35, by decide⟩)) = true := by decide
  have hm := (List.all_eq_true.mp hall) d (List.mem_finRange d)
  simp only [beq_iff_eq] at hm
  constructor
  · intro h; have h1 : (origDartVert theta288SimpleGraph d == ⟨1, by decide⟩) = true := beq_iff_eq.mpr h
    rw [hm] at h1
    simp only [Bool.or_eq_true, beq_iff_eq] at h1
    rcases h1 with (h1 | h2) | h3
    · exact Or.inl h1
    · exact Or.inr (Or.inl h2)
    · exact Or.inr (Or.inr h3)
  · intro h
    have h1 : (d == ⟨3, by decide⟩ || d == ⟨19, by decide⟩ || d == ⟨35, by decide⟩) = true := by
      rcases h with rfl | rfl | rfl <;> decide
    rw [← hm] at h1
    exact beq_iff_eq.mp h1

private theorem theta288_deg2_unique (d : Fin 36) (x : Fin 36) :
    origDartVert theta288SimpleGraph d ≠ ⟨0, by decide⟩ →
    origDartVert theta288SimpleGraph d ≠ ⟨1, by decide⟩ →
    origDartVert theta288SimpleGraph x = origDartVert theta288SimpleGraph d →
    x ≠ d →
    x.val = (theta288PoleRotation false false)[d.val]! := by
  have hall : (List.finRange 36).all (fun d => (List.finRange 36).all (fun x =>
      (origDartVert theta288SimpleGraph d == ⟨0, by decide⟩) ||
      (origDartVert theta288SimpleGraph d == ⟨1, by decide⟩) ||
      !(origDartVert theta288SimpleGraph x == origDartVert theta288SimpleGraph d) ||
      (x == d) ||
      (x.val == (theta288PoleRotation false false)[d.val]!))) = true := by decide
  intro h0 h1 hv hne
  have hm := (List.all_eq_true.mp ((List.all_eq_true.mp hall) d (List.mem_finRange d))) x (List.mem_finRange x)
  simp only [Bool.or_eq_true, Bool.not_eq_true', beq_eq_false_iff_ne, beq_iff_eq] at hm
  rcases hm with (((h | h) | h) | h) | h
  · exact absurd h h0
  · exact absurd h h1
  · exact absurd hv h
  · exact absurd h hne
  · exact h

private theorem theta288_deg2_array_indep (r0 r1 : Bool) (d : Fin 36) :
    origDartVert theta288SimpleGraph d ≠ ⟨0, by decide⟩ →
    origDartVert theta288SimpleGraph d ≠ ⟨1, by decide⟩ →
    (theta288PoleRotation r0 r1)[d.val]! = (theta288PoleRotation false false)[d.val]! := by
  have hall : ∀ (a b : Bool), (List.finRange 36).all (fun d =>
      (origDartVert theta288SimpleGraph d == ⟨0, by decide⟩) ||
      (origDartVert theta288SimpleGraph d == ⟨1, by decide⟩) ||
      ((theta288PoleRotation a b)[d.val]! == (theta288PoleRotation false false)[d.val]!)) = true := by
    intro a b; cases a <;> cases b <;> decide
  intro h0 h1
  have hm := (List.all_eq_true.mp (hall r0 r1)) d (List.mem_finRange d)
  simp only [Bool.or_eq_true, beq_iff_eq] at hm
  rcases hm with (h | h) | h
  · exact absurd h h0
  · exact absurd h h1
  · exact h

/-- **Exact Transport Theorem for $\Theta(2,8,8)$**:
    For ANY `T : TopologicalS2Thrackle S theta288SimpleGraph`, its induced original-vertex
    rotation `T.origSigmaFin` agrees dart-for-dart on all 36 darts with `theta288PoleRotation r.1 r.2`,
    with **zero extra hypotheses**. -/
theorem extractTheta288_matches_poleRotation {S : S2JordanSchoenfliesModel}
    (T : TopologicalS2Thrackle S theta288SimpleGraph) (d : Fin 36) :
    (T.origSigmaFin d).val =
      (theta288PoleRotation (extractTheta288PoleBits T).1 (extractTheta288PoleBits T).2)[d.val]! := by
  have hp0_deg : theta288SimpleGraph.vertexDeg (origDartVert theta288SimpleGraph ⟨0, by decide⟩) = 3 := by
    decide
  obtain ⟨hp0_lt, hp0_eq⟩ := T.origSigmaFin_single_cycle ⟨0, by decide⟩ (by omega)
  rw [hp0_deg] at hp0_lt hp0_eq
  have hp0_dich :
      (T.origSigmaFin ⟨0, by decide⟩ = ⟨4, by decide⟩ ∧
       T.origSigmaFin ⟨4, by decide⟩ = ⟨20, by decide⟩ ∧
       T.origSigmaFin ⟨20, by decide⟩ = ⟨0, by decide⟩) ∨
      (T.origSigmaFin ⟨0, by decide⟩ = ⟨20, by decide⟩ ∧
       T.origSigmaFin ⟨20, by decide⟩ = ⟨4, by decide⟩ ∧
       T.origSigmaFin ⟨4, by decide⟩ = ⟨0, by decide⟩) :=
    deg3_dichotomy
      (fun x hx => (theta288_pole0_dom _).mp
        ((T.origSigmaFin_preserves_vert x).trans ((theta288_pole0_dom x).mpr hx)))
      (hp0_lt 1 (by omega) (by omega))
      (hp0_lt 2 (by omega) (by omega))
      hp0_eq
  have hp1_deg : theta288SimpleGraph.vertexDeg (origDartVert theta288SimpleGraph ⟨3, by decide⟩) = 3 := by
    decide
  obtain ⟨hp1_lt, hp1_eq⟩ := T.origSigmaFin_single_cycle ⟨3, by decide⟩ (by omega)
  rw [hp1_deg] at hp1_lt hp1_eq
  have hp1_dich :
      (T.origSigmaFin ⟨3, by decide⟩ = ⟨19, by decide⟩ ∧
       T.origSigmaFin ⟨19, by decide⟩ = ⟨35, by decide⟩ ∧
       T.origSigmaFin ⟨35, by decide⟩ = ⟨3, by decide⟩) ∨
      (T.origSigmaFin ⟨3, by decide⟩ = ⟨35, by decide⟩ ∧
       T.origSigmaFin ⟨35, by decide⟩ = ⟨19, by decide⟩ ∧
       T.origSigmaFin ⟨19, by decide⟩ = ⟨3, by decide⟩) :=
    deg3_dichotomy
      (fun x hx => (theta288_pole1_dom _).mp
        ((T.origSigmaFin_preserves_vert x).trans ((theta288_pole1_dom x).mpr hx)))
      (hp1_lt 1 (by omega) (by omega))
      (hp1_lt 2 (by omega) (by omega))
      hp1_eq
  by_cases hv0 : origDartVert theta288SimpleGraph d = ⟨0, by decide⟩
  · rcases (theta288_pole0_dom d).mp hv0 with rfl | rfl | rfl
    · rcases hp0_dich with ⟨h0, _, _⟩ | ⟨h0, _, _⟩ <;>
      exact (congrArg Fin.val h0).trans (by unfold extractTheta288PoleBits; rw [h0]; cases decide (T.origSigmaFin ⟨3, by decide⟩ = ⟨35, by decide⟩) <;> decide)
    · rcases hp0_dich with ⟨h0, h4, _⟩ | ⟨h0, _, h4⟩ <;>
      exact (congrArg Fin.val h4).trans (by unfold extractTheta288PoleBits; rw [h0]; cases decide (T.origSigmaFin ⟨3, by decide⟩ = ⟨35, by decide⟩) <;> decide)
    · rcases hp0_dich with ⟨h0, _, h20⟩ | ⟨h0, h20, _⟩ <;>
      exact (congrArg Fin.val h20).trans (by unfold extractTheta288PoleBits; rw [h0]; cases decide (T.origSigmaFin ⟨3, by decide⟩ = ⟨35, by decide⟩) <;> decide)
  · by_cases hv1 : origDartVert theta288SimpleGraph d = ⟨1, by decide⟩
    · rcases (theta288_pole1_dom d).mp hv1 with rfl | rfl | rfl
      · rcases hp1_dich with ⟨h3, _, _⟩ | ⟨h3, _, _⟩ <;>
        exact (congrArg Fin.val h3).trans (by unfold extractTheta288PoleBits; rw [h3]; cases decide (T.origSigmaFin ⟨0, by decide⟩ = ⟨20, by decide⟩) <;> decide)
      · rcases hp1_dich with ⟨h3, h19, _⟩ | ⟨h3, _, h19⟩ <;>
        exact (congrArg Fin.val h19).trans (by unfold extractTheta288PoleBits; rw [h3]; cases decide (T.origSigmaFin ⟨0, by decide⟩ = ⟨20, by decide⟩) <;> decide)
      · rcases hp1_dich with ⟨h3, _, h35⟩ | ⟨h3, h35, _⟩ <;>
        exact (congrArg Fin.val h35).trans (by unfold extractTheta288PoleBits; rw [h3]; cases decide (T.origSigmaFin ⟨0, by decide⟩ = ⟨20, by decide⟩) <;> decide)
    · have hdeg2 : theta288SimpleGraph.vertexDeg (origDartVert theta288SimpleGraph d) = 2 := by
        have hvge : 2 ≤ (origDartVert theta288SimpleGraph d).val := by
          have hne0 : (origDartVert theta288SimpleGraph d).val ≠ 0 :=
            fun h => hv0 (Fin.ext h)
          have hne1 : (origDartVert theta288SimpleGraph d).val ≠ 1 :=
            fun h => hv1 (Fin.ext h)
          omega
        exact theta288_degree_sequence.2.2 _ hvge
      obtain ⟨hlt, _⟩ := T.origSigmaFin_single_cycle d (by omega)
      have hne : T.origSigmaFin d ≠ d := hlt 1 (by omega) (by omega)
      rw [theta288_deg2_array_indep _ _ d hv0 hv1]
      exact theta288_deg2_unique d (T.origSigmaFin d) hv0 hv1 (T.origSigmaFin_preserves_vert d) hne

/-! ## 4. Exact Path-Pair Crossing Counts & LPS Parity Dichotomy -/

/-- Count mandatory crossings between two disjoint edge-index lists in `G`. -/
def pathPairCrossings (G : SimpleGraphFin) (P Q : List (Fin G.numEdges)) : Nat :=
  (P.foldl (fun acc e1 =>
    acc + (Q.filter (fun e2 => G.mustCross e1 e2)).length) 0)

/-- Exact cross-path crossing counts for $\Theta(2,6,10)$:
    `A = [0,1]` (len 2), `B = [2..7]` (len 6), `C = [8..17]` (len 10). -/
theorem theta2610_path_pair_crossings :
    let P_A : List (Fin 18) := (List.finRange 18).filter (fun e => e.val < 2)
    let P_B : List (Fin 18) := (List.finRange 18).filter (fun e => 2 ≤ e.val ∧ e.val < 8)
    let P_C : List (Fin 18) := (List.finRange 18).filter (fun e => 8 ≤ e.val)
    pathPairCrossings theta2610SimpleGraph P_A P_B = 10 ∧
    pathPairCrossings theta2610SimpleGraph P_A P_C = 18 ∧
    pathPairCrossings theta2610SimpleGraph P_B P_C = 58 ∧
    (pathPairCrossings theta2610SimpleGraph P_A P_B +
     pathPairCrossings theta2610SimpleGraph P_A P_C +
     pathPairCrossings theta2610SimpleGraph P_B P_C) % 2 = 0 := by
  decide

/-- Exact cross-path crossing counts for $\Theta(2,8,8)$:
    `A = [0,1]` (len 2), `B = [2..9]` (len 8), `C = [10..17]` (len 8). -/
theorem theta288_path_pair_crossings :
    let P_A : List (Fin 18) := (List.finRange 18).filter (fun e => e.val < 2)
    let P_B : List (Fin 18) := (List.finRange 18).filter (fun e => 2 ≤ e.val ∧ e.val < 10)
    let P_C : List (Fin 18) := (List.finRange 18).filter (fun e => 10 ≤ e.val)
    pathPairCrossings theta288SimpleGraph P_A P_B = 14 ∧
    pathPairCrossings theta288SimpleGraph P_A P_C = 14 ∧
    pathPairCrossings theta288SimpleGraph P_B P_C = 62 ∧
    (pathPairCrossings theta288SimpleGraph P_A P_B +
     pathPairCrossings theta288SimpleGraph P_A P_C +
     pathPairCrossings theta288SimpleGraph P_B P_C) % 2 = 0 := by
  decide

/-- **General LPS Theta Parity Lemma (Filković Lemma 3.3(c) / Lovász–Pach–Szegedy)**:
    For any theta graph $\Theta(a,b,c)$ ($a,b,c \ge 2$) with `(a*b + b*c + c*a) % 2 = 0`,
    any drawing satisfying the spherical $\mathbb{F}_2$ cycle-intersection parity law
    `((a*b - 2) + (a*c - 2) + (b*c - 2) + (if sameCyclic then 1 else 0)) % 2 = 0`
    must have `sameCyclic = false` (forbidding `rot0`). -/
theorem lps_theta_parity_forbids_rot0 (a b c : Nat)
    (ha : 2 ≤ a) (hb : 2 ≤ b) (hc : 2 ≤ c)
    (heven : (a * b + b * c + c * a) % 2 = 0)
    (sameCyclic : Bool)
    (hS2Parity : ((a * b - 2) + (a * c - 2) + (b * c - 2) + (if sameCyclic then 1 else 0)) % 2 = 0) :
    sameCyclic = false := by
  have hab : 2 ≤ a * b := Nat.le_trans (by decide : 2 ≤ 2 * 2) (Nat.mul_le_mul ha hb)
  have hac : 2 ≤ a * c := Nat.le_trans (by decide : 2 ≤ 2 * 2) (Nat.mul_le_mul ha hc)
  have hbc : 2 ≤ b * c := Nat.le_trans (by decide : 2 ≤ 2 * 2) (Nat.mul_le_mul hb hc)
  cases sameCyclic with
  | false => rfl
  | true =>
    simp only [↓reduceIte] at hS2Parity
    have hsum : (a * b - 2) + (a * c - 2) + (b * c - 2) + 1 + 6 = a * b + b * c + c * a + 1 := by
      have : a * c = c * a := Nat.mul_comm a c
      omega
    omega

/-- Concrete `hRot0Impossible` closure for $\Theta(2,6,10)$ from spherical $\mathbb{F}_2$
    cycle-intersection parity of `(A + B, A + C)`. -/
theorem theta2610_rot0_impossible_of_s2_parity {S : S2JordanSchoenfliesModel}
    (T : TopologicalS2Thrackle S theta2610SimpleGraph)
    (hS2Parity :
      ((2 * 6 - 2) + (2 * 10 - 2) + (6 * 10 - 2) +
        (if theta2610RotOf T == .rot0 then 1 else 0)) % 2 = 0) :
    theta2610RotOf T ≠ .rot0 := by
  have h := lps_theta_parity_forbids_rot0 2 6 10 (by decide) (by decide) (by decide) (by decide)
    (theta2610RotOf T == .rot0) hS2Parity
  intro heq
  rw [heq] at h
  simp at h

/-- Concrete `hRot0Impossible` closure for $\Theta(2,8,8)$ from spherical $\mathbb{F}_2$
    cycle-intersection parity of `(A + B, A + C)`. -/
theorem theta288_rot0_impossible_of_s2_parity {S : S2JordanSchoenfliesModel}
    (T : TopologicalS2Thrackle S theta288SimpleGraph)
    (hS2Parity :
      ((2 * 8 - 2) + (2 * 8 - 2) + (8 * 8 - 2) +
        (if theta288RotOf T == .rot0 then 1 else 0)) % 2 = 0) :
    theta288RotOf T ≠ .rot0 := by
  have h := lps_theta_parity_forbids_rot0 2 8 8 (by decide) (by decide) (by decide) (by decide)
    (theta288RotOf T == .rot0) hS2Parity
  intro heq
  rw [heq] at h
  simp at h

end Db666

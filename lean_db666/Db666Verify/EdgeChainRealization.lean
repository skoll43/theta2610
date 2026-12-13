import Db666Verify.Genus0FaceColoring
import Db666Verify.NonVacuityWitness

/-!
# EdgeChainRealization: Chain-Subdivision Realization, Map Connectivity & Global Closure

Completes the structural connectivity link for `v3.8` in pure Lean 4 core
(`0 sorry`, `0` custom axioms, `0 native_decide`, `0` warnings, zero modifications to
`ContinuousTopologyBridge.lean`, `ThetaLpsParity.lean`, `ThetaFaceColorParity.lean`,
or `Genus0FaceColoring.lean`):

1. **`IsConnectedGraph G`**:
   Standard graph reachability (`GraphReachable G u v`) across undirected edges of `G`.
2. **`EdgeChainRealization T`**:
   Minimal constructive witness that each original edge `e` of `G` is realized in the
   planarization $G^\times$ by a single contiguous chain of darts from
   `T.endpointDart e false` to `T.endpointDart e true`, advancing by `alphaFin` (along sub-arcs)
   or `T.sigma ∘ T.sigma` (straight through degree-4 crossings), and covering every dart
   with `T.dartEdge d = e`.
3. **Connectivity Theorem (`edgeChainRealization_implies_connected`)**:
   Proves `EdgeChainRealization T → IsConnectedGraph G → (∀ v, 1 ≤ G.vertexDeg v) → IsConnectedMap T.sigma T.sigmaInv`,
   using `T.origVert_single_cycle` (via exact finite counting) to connect all darts around
   each original vertex and chaining across `G` via `EdgeChainRealization T`.
4. **Constructive Positive Witness on $C_5$ (`c5EdgeChainRealization`)**:
   Demonstrates non-vacuity of `EdgeChainRealization` on `c5PentagramThrackle`, proving
   `c5_connected_from_chains : IsConnectedMap c5PentagramThrackle.sigma c5PentagramThrackle.sigmaInv`
   and `c5_faceColoring_exists : Nonempty (FaceColoring c5PentagramThrackle (fun _ => true))`.
5. **End-to-End `rot0` Closure & Strengthened Global Refutations**:
   - `theta2610_chainRealization_forbids_rot0` and `theta288_chainRealization_forbids_rot0`
   - `theta2610_no_connected_topological_s2_thrackle_fast` / `theta2610_no_chainRealized_topological_s2_thrackle_fast`
   - `theta288_no_connected_topological_s2_thrackle_fast` / `theta288_no_chainRealized_topological_s2_thrackle_fast`
   replacing the external `rotOf` and `hRot0Impossible` premises with the constructively
   extracted `theta2610RotOf` / `theta288RotOf` and `IsConnectedMap` / `EdgeChainRealization`.
-/

namespace Db666

/-! ## 1. Graph Connectivity & `MapReachable` Symmetry -/

/-- Undirected reachability between vertices of `G : SimpleGraphFin`. -/
inductive GraphReachable (G : SimpleGraphFin) : Fin G.numVerts → Fin G.numVerts → Prop where
  | refl (v : Fin G.numVerts) : GraphReachable G v v
  | step_fwd (e : Fin G.numEdges) :
      GraphReachable G (G.endpoints e).1 (G.endpoints e).2
  | step_bwd (e : Fin G.numEdges) :
      GraphReachable G (G.endpoints e).2 (G.endpoints e).1
  | trans {u v w : Fin G.numVerts} :
      GraphReachable G u v → GraphReachable G v w → GraphReachable G u w

/-- A finite simple graph `G` is connected iff every pair of vertices is mutually reachable. -/
def IsConnectedGraph (G : SimpleGraphFin) : Prop :=
  ∀ u v : Fin G.numVerts, GraphReachable G u v

theorem MapReachable.symm {m : Nat} {sigma sigmaInv : Fin (2 * m) → Fin (2 * m)}
    (hL : ∀ d, sigmaInv (sigma d) = d) (hR : ∀ d, sigma (sigmaInv d) = d)
    {d₁ d₂ : Fin (2 * m)} (h : MapReachable sigma sigmaInv d₁ d₂) :
    MapReachable sigma sigmaInv d₂ d₁ := by
  induction h with
  | refl d => exact MapReachable.refl d
  | step_sigma d =>
    have := MapReachable.step_sigmaInv (sigma := sigma) (sigmaInv := sigmaInv) (sigma d)
    rw [hL] at this
    exact this
  | step_sigmaInv d =>
    have := MapReachable.step_sigma (sigma := sigma) (sigmaInv := sigmaInv) (sigmaInv d)
    rw [hR] at this
    exact this
  | step_alpha d =>
    have := MapReachable.step_alpha (sigma := sigma) (sigmaInv := sigmaInv) (alphaFin d)
    rw [alphaFin_involutive] at this
    exact this
  | trans _ _ ih1 ih2 => exact MapReachable.trans ih2 ih1

theorem MapReachable.iter_sigma {m : Nat} {sigma sigmaInv : Fin (2 * m) → Fin (2 * m)}
    (d : Fin (2 * m)) (k : Nat) :
    MapReachable sigma sigmaInv d (iterFun sigma k d) := by
  induction k with
  | zero => exact MapReachable.refl d
  | succ k ih => exact MapReachable.trans ih (MapReachable.step_sigma _)

/-! ## 2. Same Original Vertex Implies `MapReachable` (via `origVert_single_cycle`) -/

private theorem subset_nodup_eq_of_length_ge {α : Type} [BEq α] [LawfulBEq α]
    (l₁ l₂ : List α) (hnd₁ : l₁.Nodup) (hsub : ∀ x ∈ l₁, x ∈ l₂)
    (hlen : l₂.length ≤ l₁.length) :
    ∀ x ∈ l₂, x ∈ l₁ := by
  -- Prove by induction on l₁ generalizing l₂ using List.erase
  induction l₁ generalizing l₂ with
  | nil =>
    intro x hx
    cases l₂ with
    | nil => cases hx
    | cons _ _ => simp at hlen
  | cons a rest ih =>
    rw [List.nodup_cons] at hnd₁
    have ha₂ : a ∈ l₂ := hsub a (List.mem_cons_self ..)
    have hsub' : ∀ x ∈ rest, x ∈ l₂.erase a := by
      intro x hx
      have hxa : x ≠ a := fun heq => hnd₁.1 (heq ▸ hx)
      exact (List.mem_erase_of_ne hxa).mpr (hsub x (List.mem_cons_of_mem _ hx))
    have hlen_erase : (l₂.erase a).length = l₂.length - 1 := List.length_erase_of_mem ha₂
    have hlen' : (l₂.erase a).length ≤ rest.length := by
      simp only [List.length_cons] at hlen
      omega
    intro x hx
    by_cases hxa : x = a
    · subst hxa; exact List.mem_cons_self ..
    · exact List.mem_cons_of_mem _ (ih (l₂.erase a) hnd₁.2 hsub' hlen' x ((List.mem_erase_of_ne hxa).mpr hx))

private theorem iterFun_add {α : Type} (f : α → α) (a b : Nat) (x : α) :
    iterFun f (a + b) x = iterFun f a (iterFun f b x) := by
  induction a with
  | zero => simp [iterFun]
  | succ a ih =>
    have : a + 1 + b = (a + b) + 1 := by omega
    rw [this]
    simp only [iterFun, ih]

private theorem iterFun_dartVert {S : S2JordanSchoenfliesModel} {G : SimpleGraphFin}
    (T : TopologicalS2Thrackle S G) (d : Fin (2 * T.numPlanarEdges)) (k : Nat) :
    T.dartVert (iterFun T.sigma k d) = T.dartVert d := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [iterFun, T.dartVert_sigma, ih]

/-- Count of darts in `G^\times` incident to original vertex `v` equals `G.vertexDeg v`. -/
private theorem origVert_dart_count {S : S2JordanSchoenfliesModel} {G : SimpleGraphFin}
    (T : TopologicalS2Thrackle S G) (v : Fin G.numVerts) :
    ((List.finRange (2 * T.numPlanarEdges)).filter (fun d => T.dartVert d == Sum.inl v)).length =
      G.vertexDeg v := by
  -- Step 1: express G.vertexDeg v as count of (e, b) in Fin (2 * G.numEdges) with endpoint = v
  have hDeg : G.vertexDeg v =
      ((List.finRange (2 * G.numEdges)).filter (fun d0 =>
        (if (unpackOrigDart d0).2 then (G.endpoints (unpackOrigDart d0).1).2
         else (G.endpoints (unpackOrigDart d0).1).1) == v)).length := by
    unfold SimpleGraphFin.vertexDeg
    have hfold : ∀ (l : List (Fin G.numEdges)) (init : Nat),
        l.foldl (fun acc e => acc + (if (G.endpoints e).1 == v then 1 else 0) +
                                    (if (G.endpoints e).2 == v then 1 else 0)) init =
        init + (l.map (fun e => (if (G.endpoints e).1 == v then 1 else 0) +
                                (if (G.endpoints e).2 == v then 1 else 0))).sum := by
      intro l
      induction l with
      | nil => intro init; simp
      | cons e rest ih =>
        intro init
        simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih]
        omega
    rw [hfold, Nat.zero_add]
    -- Compare via List.range (2*k) vs List.range k
    have hgen : ∀ (k : Nat) (hk : k ≤ G.numEdges),
        ((List.range k).map (fun i =>
          if hi : i < G.numEdges then
            (if (G.endpoints ⟨i, hi⟩).1 == v then 1 else 0) +
            (if (G.endpoints ⟨i, hi⟩).2 == v then 1 else 0)
          else 0)).sum =
        ((List.range (2 * k)).filter (fun j =>
          if hj : j < 2 * G.numEdges then
            (if (unpackOrigDart ⟨j, hj⟩).2 then (G.endpoints (unpackOrigDart ⟨j, hj⟩).1).2
             else (G.endpoints (unpackOrigDart ⟨j, hj⟩).1).1) == v
          else false)).length := by
      intro k
      induction k with
      | zero => intro _; rfl
      | succ k ih =>
        intro hk
        have h2 : 2 * (k + 1) = (2 * k + 1) + 1 := by omega
        rw [h2, List.range_succ, List.range_succ, List.range_succ]
        simp only [List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
                   List.filter_append, List.length_append, List.filter_cons, List.filter_nil]
        rw [ih (by omega)]
        have hk_lt : k < G.numEdges := by omega
        have h2k_lt : 2 * k < 2 * G.numEdges := by omega
        have h2k1_lt : 2 * k + 1 < 2 * G.numEdges := by omega
        have hu0 : unpackOrigDart (⟨2 * k, h2k_lt⟩ : Fin (2 * G.numEdges)) = (⟨k, hk_lt⟩, false) := by
          apply Prod.ext
          · apply Fin.ext; simp [unpackOrigDart]
          · simp [unpackOrigDart]
        have hu1 : unpackOrigDart (⟨2 * k + 1, h2k1_lt⟩ : Fin (2 * G.numEdges)) = (⟨k, hk_lt⟩, true) := by
          apply Prod.ext
          · apply Fin.ext; simp [unpackOrigDart]; omega
          · simp [unpackOrigDart]
        simp only [hk_lt, h2k_lt, h2k1_lt, ↓reduceDIte, hu0, hu1]
        cases h1 : ((G.endpoints ⟨k, hk_lt⟩).1 == v) <;> cases h2 : ((G.endpoints ⟨k, hk_lt⟩).2 == v) <;> simp [h1, h2] <;> omega
    have hL : ((List.finRange G.numEdges).map (fun e =>
        (if (G.endpoints e).1 == v then 1 else 0) + (if (G.endpoints e).2 == v then 1 else 0))).sum =
        ((List.range G.numEdges).map (fun i =>
          if hi : i < G.numEdges then
            (if (G.endpoints ⟨i, hi⟩).1 == v then 1 else 0) + (if (G.endpoints ⟨i, hi⟩).2 == v then 1 else 0)
          else 0)).sum := by
      have hzip : List.finRange G.numEdges = (List.range G.numEdges).attach.map (fun ⟨j, hj⟩ => ⟨j, List.mem_range.mp hj⟩) := by
        apply List.ext_getElem <;> simp
      rw [hzip, List.map_map]
      have hatt : ∀ (l : List Nat) (hl : ∀ j ∈ l, j < G.numEdges),
          (l.attach.map (fun x => (if (G.endpoints ⟨x.1, hl x.1 x.2⟩).1 == v then 1 else 0) +
                                  (if (G.endpoints ⟨x.1, hl x.1 x.2⟩).2 == v then 1 else 0))).sum =
          (l.map (fun i => if hi : i < G.numEdges then
            (if (G.endpoints ⟨i, hi⟩).1 == v then 1 else 0) + (if (G.endpoints ⟨i, hi⟩).2 == v then 1 else 0)
            else 0)).sum := by
        intro l
        induction l with
        | nil => intro _; rfl
        | cons a rest ih =>
          intro hl
          have ha : a < G.numEdges := hl a (List.mem_cons_self ..)
          rw [List.attach_cons, List.map_cons, List.sum_cons, List.map_cons, List.sum_cons, List.map_map]
          simp only [ha, ↓reduceDIte]
          congr 1
          exact ih (fun j hj => hl j (List.mem_cons_of_mem _ hj))
      exact hatt (List.range G.numEdges) (fun _ hj => List.mem_range.mp hj)
    have hR : ((List.finRange (2 * G.numEdges)).filter (fun d0 =>
        (if (unpackOrigDart d0).2 then (G.endpoints (unpackOrigDart d0).1).2
         else (G.endpoints (unpackOrigDart d0).1).1) == v)).length =
        ((List.range (2 * G.numEdges)).filter (fun j =>
          if hj : j < 2 * G.numEdges then
            (if (unpackOrigDart ⟨j, hj⟩).2 then (G.endpoints (unpackOrigDart ⟨j, hj⟩).1).2
             else (G.endpoints (unpackOrigDart ⟨j, hj⟩).1).1) == v
          else false)).length := by
      have hzip : List.finRange (2 * G.numEdges) =
          (List.range (2 * G.numEdges)).attach.map (fun ⟨j, hj⟩ => ⟨j, List.mem_range.mp hj⟩) := by
        apply List.ext_getElem <;> simp
      rw [hzip, List.filter_map, List.length_map]
      have hatt : ∀ (l : List Nat) (hl : ∀ j ∈ l, j < 2 * G.numEdges),
          (l.attach.filter (fun x =>
            (if (unpackOrigDart ⟨x.1, hl x.1 x.2⟩).2 then (G.endpoints (unpackOrigDart ⟨x.1, hl x.1 x.2⟩).1).2
             else (G.endpoints (unpackOrigDart ⟨x.1, hl x.1 x.2⟩).1).1) == v)).length =
          (l.filter (fun j => if hj : j < 2 * G.numEdges then
            (if (unpackOrigDart ⟨j, hj⟩).2 then (G.endpoints (unpackOrigDart ⟨j, hj⟩).1).2
             else (G.endpoints (unpackOrigDart ⟨j, hj⟩).1).1) == v
            else false)).length := by
        intro l
        induction l with
        | nil => intro _; rfl
        | cons a rest ih =>
          intro hl
          have ha : a < 2 * G.numEdges := hl a (List.mem_cons_self ..)
          rw [List.attach_cons, List.filter_cons, List.filter_cons]
          simp only [ha, ↓reduceDIte]
          have hrest : ((rest.attach.map fun x => (⟨x.1, List.mem_cons_of_mem a x.2⟩ : { j // j ∈ a :: rest })).filter
              (fun x => (if (unpackOrigDart ⟨x.1, hl x.1 x.2⟩).2 then (G.endpoints (unpackOrigDart ⟨x.1, hl x.1 x.2⟩).1).2
                         else (G.endpoints (unpackOrigDart ⟨x.1, hl x.1 x.2⟩).1).1) == v)).length =
              (rest.attach.filter (fun x =>
                (if (unpackOrigDart ⟨x.1, hl x.1 (List.mem_cons_of_mem a x.2)⟩).2 then (G.endpoints (unpackOrigDart ⟨x.1, hl x.1 (List.mem_cons_of_mem a x.2)⟩).1).2
                 else (G.endpoints (unpackOrigDart ⟨x.1, hl x.1 (List.mem_cons_of_mem a x.2)⟩).1).1) == v)).length := by
            rw [List.filter_map, List.length_map]; rfl
          cases ((if (unpackOrigDart ⟨a, ha⟩).2 then (G.endpoints (unpackOrigDart ⟨a, ha⟩).1).2
                  else (G.endpoints (unpackOrigDart ⟨a, ha⟩).1).1) == v) <;>
            simp [hrest, ih (fun j hj => hl j (List.mem_cons_of_mem _ hj))]
      exact hatt (List.range (2 * G.numEdges)) (fun _ hj => List.mem_range.mp hj)
    rw [hL, hR]
    exact hgen G.numEdges (Nat.le_refl _)
  rw [hDeg]
  -- Step 2: Bijection via endpointDart between the two filtered lists!
  have hle_sub : ∀ l₁ l₂ : List (Fin (2 * T.numPlanarEdges)),
      l₁.Nodup → (∀ x ∈ l₁, x ∈ l₂) → l₁.length ≤ l₂.length := by
    intro l₁
    induction l₁ with
    | nil => intro _ _ _; exact Nat.zero_le _
    | cons a rest ih =>
      intro l₂ hnd hsub
      rw [List.nodup_cons] at hnd
      have ha : a ∈ l₂ := hsub a (List.mem_cons_self ..)
      have hsub' : ∀ x ∈ rest, x ∈ l₂.erase a := by
        intro x hx
        have hne : x ≠ a := fun h => hnd.1 (h ▸ hx)
        exact (List.mem_erase_of_ne hne).mpr (hsub x (List.mem_cons_of_mem _ hx))
      have hle := ih (l₂.erase a) hnd.2 hsub'
      have her := List.length_erase_of_mem ha
      have hpos : 0 < l₂.length := List.length_pos_of_mem ha
      simp only [List.length_cons]
      omega
  have h1 : ∀ l₁ l₂ : List (Fin (2 * T.numPlanarEdges)),
      l₁.Nodup → l₂.Nodup → (∀ x, x ∈ l₁ ↔ x ∈ l₂) → l₁.length = l₂.length := by
    intro l₁ l₂ hnd1 hnd2 hiff
    have ha := hle_sub l₁ l₂ hnd1 (fun x hx => (hiff x).mp hx)
    have hb := hle_sub l₂ l₁ hnd2 (fun x hx => (hiff x).mpr hx)
    omega
  let mapped := ((List.finRange (2 * G.numEdges)).filter (fun d0 =>
      (if (unpackOrigDart d0).2 then (G.endpoints (unpackOrigDart d0).1).2
       else (G.endpoints (unpackOrigDart d0).1).1) == v)).map
      (fun d0 => T.endpointDart (unpackOrigDart d0).1 (unpackOrigDart d0).2)
  have hlen_mapped : mapped.length =
      ((List.finRange (2 * G.numEdges)).filter (fun d0 =>
        (if (unpackOrigDart d0).2 then (G.endpoints (unpackOrigDart d0).1).2
         else (G.endpoints (unpackOrigDart d0).1).1) == v)).length := List.length_map _
  rw [← hlen_mapped]
  apply h1
  · exact (List.nodup_finRange _).filter _
  · exact nodup_map_of_inj (fun _ _ h => T.endpointDart_pack_inj h) ((List.nodup_finRange _).filter _)
  · intro d
    simp only [List.mem_filter, List.mem_finRange, true_and, beq_iff_eq, mapped, List.mem_map]
    constructor
    · intro hv
      refine ⟨packOrigDart (T.endpointDartInv d ⟨v, hv⟩), ?_, ?_⟩
      · have hr := T.endpointDart_right_inv d ⟨v, hv⟩
        have hv' := T.endpointDart_vert (T.endpointDartInv d ⟨v, hv⟩).1 (T.endpointDartInv d ⟨v, hv⟩).2
        have hvv := (congrArg T.dartVert hr).symm.trans hv'
        simp only [unpack_packOrigDart]
        exact (Sum.inl.inj (hv.symm.trans hvv)).symm
      · simp only [unpack_packOrigDart]
        exact T.endpointDart_right_inv d ⟨v, hv⟩
    · rintro ⟨d0, hd0, rfl⟩
      rw [T.endpointDart_vert, hd0]

/-- Any two darts incident to the same original vertex `v` (`G.vertexDeg v ≥ 1`) are `MapReachable`. -/
theorem origVert_same_reachable {S : S2JordanSchoenfliesModel} {G : SimpleGraphFin}
    (T : TopologicalS2Thrackle S G) (v : Fin G.numVerts) (hdeg : 1 ≤ G.vertexDeg v)
    (d₁ d₂ : Fin (2 * T.numPlanarEdges))
    (h1 : T.dartVert d₁ = Sum.inl v) (h2 : T.dartVert d₂ = Sum.inl v) :
    MapReachable T.sigma T.sigmaInv d₁ d₂ := by
  obtain ⟨hlt, heq⟩ := T.origVert_single_cycle v d₁ h1 hdeg
  let k := G.vertexDeg v
  let orbitList := (List.range k).map (fun j => iterFun T.sigma j d₁)
  have hnd : orbitList.Nodup := by
    have hinj : ∀ a ∈ List.range k, ∀ b ∈ List.range k,
        iterFun T.sigma a d₁ = iterFun T.sigma b d₁ → a = b := by
      intro a ha b hb hab
      rw [List.mem_range] at ha hb
      by_cases hlt_ab : a < b
      · exfalso
        have hdiff : iterFun T.sigma (b - a) d₁ = d₁ := by
          have hiter_inj : ∀ n (x y : Fin (2 * T.numPlanarEdges)),
              iterFun T.sigma n x = iterFun T.sigma n y → x = y := by
            intro n
            induction n with
            | zero => intro _ _ h; exact h
            | succ n ih =>
              intro x y h
              simp only [iterFun] at h
              have := congrArg T.sigmaInv h
              rw [T.sigma_left_inv, T.sigma_left_inv] at this
              exact ih x y this
          apply hiter_inj a
          rw [← iterFun_add, show a + (b - a) = b by omega]
          exact hab.symm
        exact hlt (b - a) (by omega) (by omega) hdiff
      · by_cases hlt_ba : b < a
        · exfalso
          have hdiff : iterFun T.sigma (a - b) d₁ = d₁ := by
            have hiter_inj : ∀ n (x y : Fin (2 * T.numPlanarEdges)),
                iterFun T.sigma n x = iterFun T.sigma n y → x = y := by
              intro n
              induction n with
              | zero => intro _ _ h; exact h
              | succ n ih =>
                intro x y h
                simp only [iterFun] at h
                have := congrArg T.sigmaInv h
                rw [T.sigma_left_inv, T.sigma_left_inv] at this
                exact ih x y this
            apply hiter_inj b
            rw [← iterFun_add, show b + (a - b) = a by omega]
            exact hab
          exact hlt (a - b) (by omega) (by omega) hdiff
        · omega
    -- Nodup of map injective on elements of List.range k
    have hgen : ∀ (l : List Nat), l.Nodup →
        (∀ a ∈ l, ∀ b ∈ l, iterFun T.sigma a d₁ = iterFun T.sigma b d₁ → a = b) →
        (l.map (fun j => iterFun T.sigma j d₁)).Nodup := by
      intro l
      induction l with
      | nil => intro _ _; exact List.nodup_nil
      | cons a rest ih =>
        intro hnd_l hinj_l
        rw [List.nodup_cons] at hnd_l
        rw [List.map_cons, List.nodup_cons]
        refine ⟨?_, ih hnd_l.2 (fun x hx y hy hxy => hinj_l x (List.mem_cons_of_mem _ hx) y (List.mem_cons_of_mem _ hy) hxy)⟩
        intro hmem
        rw [List.mem_map] at hmem
        obtain ⟨b, hb, hba⟩ := hmem
        have heq_ab := hinj_l b (List.mem_cons_of_mem _ hb) a (List.mem_cons_self ..) hba
        subst heq_ab
        exact hnd_l.1 hb
    exact hgen (List.range k) List.nodup_range hinj
  let fiber := (List.finRange (2 * T.numPlanarEdges)).filter (fun d => T.dartVert d == Sum.inl v)
  have hsub : ∀ d ∈ orbitList, d ∈ fiber := by
    intro d hd
    rw [List.mem_map] at hd
    obtain ⟨j, _, rfl⟩ := hd
    simp only [fiber, List.mem_filter, List.mem_finRange, true_and, beq_iff_eq]
    rw [iterFun_dartVert, h1]
  have hlen : fiber.length ≤ orbitList.length := by
    have hfl : fiber.length = k := origVert_dart_count T v
    have hol : orbitList.length = k := by simp [orbitList]
    omega
  have hd2_fib : d₂ ∈ fiber := by
    simp only [fiber, List.mem_filter, List.mem_finRange, true_and, beq_iff_eq]
    exact h2
  have hd2_orb : d₂ ∈ orbitList := subset_nodup_eq_of_length_ge orbitList fiber hnd hsub hlen d₂ hd2_fib
  rw [List.mem_map] at hd2_orb
  obtain ⟨j, _, rfl⟩ := hd2_orb
  exact MapReachable.iter_sigma d₁ j

/-! ## 3. `EdgeChainRealization` & Connectivity Theorem -/

/-- Minimal structural witness that each original edge `e` of `G` is realized in `G^\times`
    by a single contiguous chain of darts from `endpointDart e false` to `endpointDart e true`
    covering all darts with `dartEdge d = e`. -/
structure EdgeChainRealization {S : S2JordanSchoenfliesModel} {G : SimpleGraphFin}
    (T : TopologicalS2Thrackle S G) where
  chain : Fin G.numEdges → List (Fin (2 * T.numPlanarEdges))
  chain_nonempty : ∀ e, chain e ≠ []
  chain_head : ∀ e, (chain e).head (chain_nonempty e) = T.endpointDart e false
  chain_last : ∀ e, (chain e).getLast (chain_nonempty e) = T.endpointDart e true
  chain_steps : ∀ (e : Fin G.numEdges) (i : Nat) (hi : i + 1 < (chain e).length),
    let d := (chain e)[i]'(Nat.lt_of_succ_lt hi)
    let d' := (chain e)[i + 1]'hi
    d' = alphaFin d ∨ d' = T.sigma (T.sigma d)
  chain_exhaustive : ∀ d : Fin (2 * T.numPlanarEdges), d ∈ chain (T.dartEdge d)

private theorem getElem_zero_eq_head {α : Type} (l : List α) (hne : l ≠ []) (h0 : 0 < l.length) :
    l[0]'h0 = l.head hne := by
  cases l with
  | nil => exact absurd rfl hne
  | cons _ _ => rfl

private theorem chain_head_reachable {S : S2JordanSchoenfliesModel} {G : SimpleGraphFin}
    {T : TopologicalS2Thrackle S G} (R : EdgeChainRealization T)
    (e : Fin G.numEdges) (i : Nat) (hi : i < (R.chain e).length) :
    MapReachable T.sigma T.sigmaInv (T.endpointDart e false) ((R.chain e)[i]'hi) := by
  induction i with
  | zero =>
    have h0 : (R.chain e)[0]'hi = (R.chain e).head (R.chain_nonempty e) :=
      getElem_zero_eq_head (R.chain e) (R.chain_nonempty e) hi
    rw [h0, R.chain_head e]
    exact MapReachable.refl _
  | succ i ih =>
    have hprev := ih (Nat.lt_of_succ_lt hi)
    have hstep := R.chain_steps e i hi
    rcases hstep with ha | hs
    · rw [ha]
      exact MapReachable.trans hprev (MapReachable.step_alpha _)
    · rw [hs]
      exact MapReachable.trans hprev
        (MapReachable.trans (MapReachable.step_sigma _) (MapReachable.step_sigma _))

/-- **Main Structural Connectivity Theorem (`edgeChainRealization_implies_connected`)**:
    Any `TopologicalS2Thrackle S G` on a connected graph `G` (with positive vertex degrees)
    admitting an `EdgeChainRealization T` has a connected planarization `IsConnectedMap T.sigma T.sigmaInv`. -/
theorem edgeChainRealization_implies_connected {S : S2JordanSchoenfliesModel} {G : SimpleGraphFin}
    (T : TopologicalS2Thrackle S G)
    (R : EdgeChainRealization T)
    (hConnG : IsConnectedGraph G)
    (hDegPos : ∀ v : Fin G.numVerts, 1 ≤ G.vertexDeg v) :
    IsConnectedMap T.sigma T.sigmaInv := by
  -- Every dart reaches endpointDart (dartEdge d) false
  have hDartToEnd : ∀ d : Fin (2 * T.numPlanarEdges),
      MapReachable T.sigma T.sigmaInv (T.endpointDart (T.dartEdge d) false) d := by
    intro d
    have hmem := R.chain_exhaustive d
    obtain ⟨i, hi, hid⟩ := List.getElem_of_mem hmem
    have hreach := chain_head_reachable R (T.dartEdge d) i hi
    rw [hid] at hreach
    exact hreach
  -- For every edge e, endpointDart e false reaches endpointDart e true
  have hEdgeAcross : ∀ e : Fin G.numEdges,
      MapReachable T.sigma T.sigmaInv (T.endpointDart e false) (T.endpointDart e true) := by
    intro e
    have hne := R.chain_nonempty e
    have hpos : 0 < (R.chain e).length := List.length_pos_iff.mpr hne
    have hlast : (R.chain e)[(R.chain e).length - 1]'(by omega) = (R.chain e).getLast hne :=
      (List.getLast_eq_getElem hne).symm
    rw [← R.chain_last e, ← hlast]
    exact chain_head_reachable R e ((R.chain e).length - 1) (by omega)
  -- Any two original-vertex darts at vertices u, v are mutually MapReachable via hConnG!
  have hOrigReach : ∀ (u v : Fin G.numVerts) (du dv : Fin (2 * T.numPlanarEdges)),
      T.dartVert du = Sum.inl u → T.dartVert dv = Sum.inl v →
      MapReachable T.sigma T.sigmaInv du dv := by
    intro u v du dv hdu hdv
    have hgr := hConnG u v
    induction hgr generalizing du dv with
    | refl w =>
      exact origVert_same_reachable T w (hDegPos w) du dv hdu hdv
    | step_fwd e =>
      have h1 := origVert_same_reachable T (G.endpoints e).1 (hDegPos _) du (T.endpointDart e false)
        hdu (T.endpointDart_vert e false)
      have h2 := hEdgeAcross e
      have h3 := origVert_same_reachable T (G.endpoints e).2 (hDegPos _) (T.endpointDart e true) dv
        (T.endpointDart_vert e true) hdv
      exact MapReachable.trans h1 (MapReachable.trans h2 h3)
    | step_bwd e =>
      have h1 := origVert_same_reachable T (G.endpoints e).2 (hDegPos _) du (T.endpointDart e true)
        hdu (T.endpointDart_vert e true)
      have h2 := (hEdgeAcross e).symm T.sigma_left_inv T.sigma_right_inv
      have h3 := origVert_same_reachable T (G.endpoints e).1 (hDegPos _) (T.endpointDart e false) dv
        (T.endpointDart_vert e false) hdv
      exact MapReachable.trans h1 (MapReachable.trans h2 h3)
    | trans h1 h2 ih1 ih2 =>
      rename_i a b c
      -- Need an arbitrary dart at intermediate vertex b (exists since vertexDeg b ≥ 1!)
      -- Actually: from h1 (or h2), or simpler: prove ∃ db, dartVert db = Sum.inl b from hDegPos b!
      have hdb : ∃ db : Fin (2 * T.numPlanarEdges), T.dartVert db = Sum.inl b := by
        have hcnt := origVert_dart_count T b
        have hpos : 0 < ((List.finRange (2 * T.numPlanarEdges)).filter (fun d => T.dartVert d == Sum.inl b)).length := by
          have := hDegPos b; omega
        cases hf : (List.finRange (2 * T.numPlanarEdges)).filter (fun d => T.dartVert d == Sum.inl b) with
        | nil => rw [hf] at hpos; simp at hpos
        | cons db _ =>
          have hmem : db ∈ (List.finRange (2 * T.numPlanarEdges)).filter (fun d => T.dartVert d == Sum.inl b) := by
            rw [hf]; exact List.mem_cons_self ..
          exact ⟨db, beq_iff_eq.mp (List.mem_filter.mp hmem).2⟩
      obtain ⟨db, hdb_v⟩ := hdb
      exact MapReachable.trans (ih1 du db hdu hdb_v) (ih2 db dv hdb_v hdv)
  -- Put everything together for arbitrary d₁, d₂!
  intro d₁ d₂
  let e₁ := T.dartEdge d₁
  let e₂ := T.dartEdge d₂
  have h1 := (hDartToEnd d₁).symm T.sigma_left_inv T.sigma_right_inv
  have h2 := hOrigReach (G.endpoints e₁).1 (G.endpoints e₂).1
    (T.endpointDart e₁ false) (T.endpointDart e₂ false)
    (T.endpointDart_vert e₁ false) (T.endpointDart_vert e₂ false)
  have h3 := hDartToEnd d₂
  exact MapReachable.trans h1 (MapReachable.trans h2 h3)

/-! ## 4. Constructive Positive Witness on $C_5$ (`c5EdgeChainRealization`) -/

private def c5Chain (e : Fin 5) : List (Fin 30) :=
  [ ⟨6 * e.val, by omega⟩
  , ⟨6 * e.val + 1, by omega⟩
  , ⟨6 * e.val + 2, by omega⟩
  , ⟨6 * e.val + 3, by omega⟩
  , ⟨6 * e.val + 4, by omega⟩
  , ⟨6 * e.val + 5, by omega⟩ ]

/-- **Non-Vacuity Witness**: `c5PentagramThrackle` constructively satisfies `EdgeChainRealization`. -/
def c5EdgeChainRealization : EdgeChainRealization c5PentagramThrackle where
  chain := c5Chain
  chain_nonempty := by intro e; exact List.cons_ne_nil _ _
  chain_head := by decide
  chain_last := by decide
  chain_steps := by
    have hall : (List.finRange 5).all (fun e =>
        (List.range 5).all (fun i =>
          let c := c5Chain e
          if hi : i + 1 < c.length then
            let d := c[i]'(Nat.lt_of_succ_lt hi)
            let d' := c[i + 1]'hi
            (d'.val == (@alphaFin 15 d).val) || (d'.val == (c5PentagramThrackle.sigma (c5PentagramThrackle.sigma d)).val)
          else true)) = true := by decide
    intro e i hi
    have he := List.all_eq_true.mp hall e (List.mem_finRange (e : Fin 5))
    have hi' : i + 1 < (c5Chain e).length := hi
    have hlen : (c5Chain e).length = 6 := rfl
    have hi5 : i < 5 := by omega
    have hstep := List.all_eq_true.mp he i (List.mem_range.mpr hi5)
    dsimp only at hstep
    rw [dite_eq_left hi'] at hstep
    simp only [Bool.or_eq_true, beq_iff_eq] at hstep
    rcases hstep with h1 | h2
    · exact Or.inl (Fin.ext h1)
    · exact Or.inr (Fin.ext h2)
  chain_exhaustive := by
    have hall : (List.finRange 30).all (fun d => (c5Chain (c5PentagramThrackle.dartEdge d)).contains d) = true := by decide
    intro d
    have hd : (c5Chain (c5PentagramThrackle.dartEdge d)).contains (d : Fin 30) = true :=
      List.all_eq_true.mp hall (d : Fin 30) (List.mem_finRange (d : Fin 30))
    exact (@List.contains_iff_mem (Fin 30) _ _ (d : Fin 30) (c5Chain (c5PentagramThrackle.dartEdge d))).mp hd

/-- Helper: reachability from vertex `0` to every vertex proves `IsConnectedGraph G`. -/
private theorem isConnectedGraph_of_from_zero (G : SimpleGraphFin) (h0 : 0 < G.numVerts)
    (hfrom : ∀ v : Fin G.numVerts, GraphReachable G ⟨0, h0⟩ v) :
    IsConnectedGraph G := by
  have hsymm : ∀ {u v : Fin G.numVerts}, GraphReachable G u v → GraphReachable G v u := by
    intro u v h
    induction h with
    | refl w => exact GraphReachable.refl w
    | step_fwd e => exact GraphReachable.step_bwd e
    | step_bwd e => exact GraphReachable.step_fwd e
    | trans _ _ ih1 ih2 => exact GraphReachable.trans ih2 ih1
  intro u v
  exact GraphReachable.trans (hsymm (hfrom u)) (hfrom v)

theorem c5_isConnectedGraph : IsConnectedGraph c5SimpleGraph := by
  apply isConnectedGraph_of_from_zero c5SimpleGraph (by decide)
  intro v
  have h01 : GraphReachable c5SimpleGraph ⟨0, by decide⟩ ⟨1, by decide⟩ :=
    GraphReachable.step_fwd ⟨0, by decide⟩
  have h12 : GraphReachable c5SimpleGraph ⟨1, by decide⟩ ⟨2, by decide⟩ :=
    GraphReachable.step_fwd ⟨1, by decide⟩
  have h23 : GraphReachable c5SimpleGraph ⟨2, by decide⟩ ⟨3, by decide⟩ :=
    GraphReachable.step_fwd ⟨2, by decide⟩
  have h34 : GraphReachable c5SimpleGraph ⟨3, by decide⟩ ⟨4, by decide⟩ :=
    GraphReachable.step_fwd ⟨3, by decide⟩
  rcases v with ⟨val, hlt⟩
  match val with
  | 0 => exact GraphReachable.refl _
  | 1 => exact h01
  | 2 => exact GraphReachable.trans h01 h12
  | 3 => exact GraphReachable.trans h01 (GraphReachable.trans h12 h23)
  | 4 => exact GraphReachable.trans h01 (GraphReachable.trans h12 (GraphReachable.trans h23 h34))
  | _ + 5 => change _ < 5 at hlt; omega

/-- Positive control: `c5PentagramThrackle` is connected via `c5EdgeChainRealization`. -/
theorem c5_connected_from_chains :
    IsConnectedMap c5PentagramThrackle.sigma c5PentagramThrackle.sigmaInv := by
  apply edgeChainRealization_implies_connected c5PentagramThrackle c5EdgeChainRealization c5_isConnectedGraph
  intro v
  have hall : (List.finRange 5).all (fun u => decide (1 ≤ c5SimpleGraph.vertexDeg u)) = true := by decide
  exact of_decide_eq_true (List.all_eq_true.mp hall v (List.mem_finRange v))

/-- Positive control: `c5PentagramThrackle` admits a `FaceColoring` for the full 5-cycle. -/
theorem c5_faceColoring_exists :
    Nonempty (FaceColoring c5PentagramThrackle (fun _ => true)) := by
  apply exists_faceColoring_of_connected_thrackle c5PentagramThrackle (by decide)
  · intro v
    have hall : (List.finRange 5).all (fun v =>
        (List.finRange 5).any (fun e =>
          (c5SimpleGraph.endpoints e).1 == v || (c5SimpleGraph.endpoints e).2 == v)) = true := by decide
    have hv := List.all_eq_true.mp hall v (List.mem_finRange v)
    rw [List.any_eq_true] at hv
    obtain ⟨e, _, he⟩ := hv
    simp only [Bool.or_eq_true, beq_iff_eq] at he
    rcases he with h1 | h2
    · exact ⟨e, false, h1⟩
    · exact ⟨e, true, h2⟩
  · exact c5_connected_from_chains
  · intro v
    have hall : (List.finRange 5).all (fun v =>
        xorFin (fun d0 : Fin (2 * c5SimpleGraph.numEdges) =>
          if (if (unpackOrigDart d0).2 then (c5SimpleGraph.endpoints (unpackOrigDart d0).1).2
              else (c5SimpleGraph.endpoints (unpackOrigDart d0).1).1) == v
          then true else false) == false) = true := by decide
    exact beq_iff_eq.mp (List.all_eq_true.mp hall v (List.mem_finRange v))

/-! ## 5. $\Theta(2,6,10)$ and $\Theta(2,8,8)$ Graph Connectivity & Strengthened Global Refutations -/

private theorem theta2610_step_edge (e : Fin theta2610SimpleGraph.numEdges) (u v : Fin theta2610SimpleGraph.numVerts)
    (h1 : (theta2610SimpleGraph.endpoints e).1 = u)
    (h2 : (theta2610SimpleGraph.endpoints e).2 = v) :
    GraphReachable theta2610SimpleGraph u v := by
  rw [← h1, ← h2]; exact GraphReachable.step_fwd e

theorem theta2610_isConnectedGraph : IsConnectedGraph theta2610SimpleGraph := by
  apply isConnectedGraph_of_from_zero theta2610SimpleGraph (by decide)
  -- Path A: 0 -e0-> 2 -e1-> 1
  -- Path B: 0 -e2-> 3 -e3-> 4 -e4-> 5 -e5-> 6 -e6-> 7
  -- Path C: 0 -e8-> 8 -e9-> 9 -e10-> 10 -e11-> 11 -e12-> 12 -e13-> 13 -e14-> 14 -e15-> 15 -e16-> 16
  have r2 : GraphReachable theta2610SimpleGraph ⟨0, by decide⟩ ⟨2, by decide⟩ :=
    theta2610_step_edge ⟨0, by decide⟩ _ _ rfl rfl
  have r1 : GraphReachable theta2610SimpleGraph ⟨0, by decide⟩ ⟨1, by decide⟩ :=
    GraphReachable.trans r2 (theta2610_step_edge ⟨1, by decide⟩ _ _ rfl rfl)
  have r3 : GraphReachable theta2610SimpleGraph ⟨0, by decide⟩ ⟨3, by decide⟩ :=
    theta2610_step_edge ⟨2, by decide⟩ _ _ rfl rfl
  have r4 : GraphReachable theta2610SimpleGraph ⟨0, by decide⟩ ⟨4, by decide⟩ :=
    GraphReachable.trans r3 (theta2610_step_edge ⟨3, by decide⟩ _ _ rfl rfl)
  have r5 : GraphReachable theta2610SimpleGraph ⟨0, by decide⟩ ⟨5, by decide⟩ :=
    GraphReachable.trans r4 (theta2610_step_edge ⟨4, by decide⟩ _ _ rfl rfl)
  have r6 : GraphReachable theta2610SimpleGraph ⟨0, by decide⟩ ⟨6, by decide⟩ :=
    GraphReachable.trans r5 (theta2610_step_edge ⟨5, by decide⟩ _ _ rfl rfl)
  have r7 : GraphReachable theta2610SimpleGraph ⟨0, by decide⟩ ⟨7, by decide⟩ :=
    GraphReachable.trans r6 (theta2610_step_edge ⟨6, by decide⟩ _ _ rfl rfl)
  have r8 : GraphReachable theta2610SimpleGraph ⟨0, by decide⟩ ⟨8, by decide⟩ :=
    theta2610_step_edge ⟨8, by decide⟩ _ _ rfl rfl
  have r9 : GraphReachable theta2610SimpleGraph ⟨0, by decide⟩ ⟨9, by decide⟩ :=
    GraphReachable.trans r8 (theta2610_step_edge ⟨9, by decide⟩ _ _ rfl rfl)
  have r10 : GraphReachable theta2610SimpleGraph ⟨0, by decide⟩ ⟨10, by decide⟩ :=
    GraphReachable.trans r9 (theta2610_step_edge ⟨10, by decide⟩ _ _ rfl rfl)
  have r11 : GraphReachable theta2610SimpleGraph ⟨0, by decide⟩ ⟨11, by decide⟩ :=
    GraphReachable.trans r10 (theta2610_step_edge ⟨11, by decide⟩ _ _ rfl rfl)
  have r12 : GraphReachable theta2610SimpleGraph ⟨0, by decide⟩ ⟨12, by decide⟩ :=
    GraphReachable.trans r11 (theta2610_step_edge ⟨12, by decide⟩ _ _ rfl rfl)
  have r13 : GraphReachable theta2610SimpleGraph ⟨0, by decide⟩ ⟨13, by decide⟩ :=
    GraphReachable.trans r12 (theta2610_step_edge ⟨13, by decide⟩ _ _ rfl rfl)
  have r14 : GraphReachable theta2610SimpleGraph ⟨0, by decide⟩ ⟨14, by decide⟩ :=
    GraphReachable.trans r13 (theta2610_step_edge ⟨14, by decide⟩ _ _ rfl rfl)
  have r15 : GraphReachable theta2610SimpleGraph ⟨0, by decide⟩ ⟨15, by decide⟩ :=
    GraphReachable.trans r14 (theta2610_step_edge ⟨15, by decide⟩ _ _ rfl rfl)
  have r16 : GraphReachable theta2610SimpleGraph ⟨0, by decide⟩ ⟨16, by decide⟩ :=
    GraphReachable.trans r15 (theta2610_step_edge ⟨16, by decide⟩ _ _ rfl rfl)
  intro v
  rcases v with ⟨val, hlt⟩
  match val with
  | 0 => exact GraphReachable.refl _
  | 1 => exact r1 | 2 => exact r2 | 3 => exact r3 | 4 => exact r4
  | 5 => exact r5 | 6 => exact r6 | 7 => exact r7 | 8 => exact r8
  | 9 => exact r9 | 10 => exact r10 | 11 => exact r11 | 12 => exact r12
  | 13 => exact r13 | 14 => exact r14 | 15 => exact r15 | 16 => exact r16
  | _ + 17 => change _ < 17 at hlt; omega

private theorem theta288_step_edge (e : Fin theta288SimpleGraph.numEdges) (u v : Fin theta288SimpleGraph.numVerts)
    (h1 : (theta288SimpleGraph.endpoints e).1 = u)
    (h2 : (theta288SimpleGraph.endpoints e).2 = v) :
    GraphReachable theta288SimpleGraph u v := by
  rw [← h1, ← h2]; exact GraphReachable.step_fwd e

theorem theta288_isConnectedGraph : IsConnectedGraph theta288SimpleGraph := by
  apply isConnectedGraph_of_from_zero theta288SimpleGraph (by decide)
  -- Path A: 0 -e0-> 2 -e1-> 1
  -- Path B: 0 -e2-> 3 -e3-> 4 -e4-> 5 -e5-> 6 -e6-> 7 -e7-> 8 -e8-> 9
  -- Path C: 0 -e10-> 10 -e11-> 11 -e12-> 12 -e13-> 13 -e14-> 14 -e15-> 15 -e16-> 16
  have r2 : GraphReachable theta288SimpleGraph ⟨0, by decide⟩ ⟨2, by decide⟩ :=
    theta288_step_edge ⟨0, by decide⟩ _ _ rfl rfl
  have r1 : GraphReachable theta288SimpleGraph ⟨0, by decide⟩ ⟨1, by decide⟩ :=
    GraphReachable.trans r2 (theta288_step_edge ⟨1, by decide⟩ _ _ rfl rfl)
  have r3 : GraphReachable theta288SimpleGraph ⟨0, by decide⟩ ⟨3, by decide⟩ :=
    theta288_step_edge ⟨2, by decide⟩ _ _ rfl rfl
  have r4 : GraphReachable theta288SimpleGraph ⟨0, by decide⟩ ⟨4, by decide⟩ :=
    GraphReachable.trans r3 (theta288_step_edge ⟨3, by decide⟩ _ _ rfl rfl)
  have r5 : GraphReachable theta288SimpleGraph ⟨0, by decide⟩ ⟨5, by decide⟩ :=
    GraphReachable.trans r4 (theta288_step_edge ⟨4, by decide⟩ _ _ rfl rfl)
  have r6 : GraphReachable theta288SimpleGraph ⟨0, by decide⟩ ⟨6, by decide⟩ :=
    GraphReachable.trans r5 (theta288_step_edge ⟨5, by decide⟩ _ _ rfl rfl)
  have r7 : GraphReachable theta288SimpleGraph ⟨0, by decide⟩ ⟨7, by decide⟩ :=
    GraphReachable.trans r6 (theta288_step_edge ⟨6, by decide⟩ _ _ rfl rfl)
  have r8 : GraphReachable theta288SimpleGraph ⟨0, by decide⟩ ⟨8, by decide⟩ :=
    GraphReachable.trans r7 (theta288_step_edge ⟨7, by decide⟩ _ _ rfl rfl)
  have r9 : GraphReachable theta288SimpleGraph ⟨0, by decide⟩ ⟨9, by decide⟩ :=
    GraphReachable.trans r8 (theta288_step_edge ⟨8, by decide⟩ _ _ rfl rfl)
  have r10 : GraphReachable theta288SimpleGraph ⟨0, by decide⟩ ⟨10, by decide⟩ :=
    theta288_step_edge ⟨10, by decide⟩ _ _ rfl rfl
  have r11 : GraphReachable theta288SimpleGraph ⟨0, by decide⟩ ⟨11, by decide⟩ :=
    GraphReachable.trans r10 (theta288_step_edge ⟨11, by decide⟩ _ _ rfl rfl)
  have r12 : GraphReachable theta288SimpleGraph ⟨0, by decide⟩ ⟨12, by decide⟩ :=
    GraphReachable.trans r11 (theta288_step_edge ⟨12, by decide⟩ _ _ rfl rfl)
  have r13 : GraphReachable theta288SimpleGraph ⟨0, by decide⟩ ⟨13, by decide⟩ :=
    GraphReachable.trans r12 (theta288_step_edge ⟨13, by decide⟩ _ _ rfl rfl)
  have r14 : GraphReachable theta288SimpleGraph ⟨0, by decide⟩ ⟨14, by decide⟩ :=
    GraphReachable.trans r13 (theta288_step_edge ⟨14, by decide⟩ _ _ rfl rfl)
  have r15 : GraphReachable theta288SimpleGraph ⟨0, by decide⟩ ⟨15, by decide⟩ :=
    GraphReachable.trans r14 (theta288_step_edge ⟨15, by decide⟩ _ _ rfl rfl)
  have r16 : GraphReachable theta288SimpleGraph ⟨0, by decide⟩ ⟨16, by decide⟩ :=
    GraphReachable.trans r15 (theta288_step_edge ⟨16, by decide⟩ _ _ rfl rfl)
  intro v
  rcases v with ⟨val, hlt⟩
  match val with
  | 0 => exact GraphReachable.refl _
  | 1 => exact r1 | 2 => exact r2 | 3 => exact r3 | 4 => exact r4
  | 5 => exact r5 | 6 => exact r6 | 7 => exact r7 | 8 => exact r8
  | 9 => exact r9 | 10 => exact r10 | 11 => exact r11 | 12 => exact r12
  | 13 => exact r13 | 14 => exact r14 | 15 => exact r15 | 16 => exact r16
  | _ + 17 => change _ < 17 at hlt; omega

private theorem theta2610_deg_pos : ∀ v : Fin theta2610SimpleGraph.numVerts, 1 ≤ theta2610SimpleGraph.vertexDeg v := by
  intro v
  have hall : (List.finRange 17).all (fun u => decide (1 ≤ theta2610SimpleGraph.vertexDeg u)) = true := by decide
  exact of_decide_eq_true (List.all_eq_true.mp hall v (List.mem_finRange v))

private theorem theta288_deg_pos : ∀ v : Fin theta288SimpleGraph.numVerts, 1 ≤ theta288SimpleGraph.vertexDeg v := by
  intro v
  have hall : (List.finRange 17).all (fun u => decide (1 ≤ theta288SimpleGraph.vertexDeg u)) = true := by decide
  exact of_decide_eq_true (List.all_eq_true.mp hall v (List.mem_finRange v))

/-- **`rot0` Impossibility for $\Theta(2,6,10)$ from `EdgeChainRealization`**: -/
theorem theta2610_chainRealization_forbids_rot0 {S : S2JordanSchoenfliesModel}
    (T : TopologicalS2Thrackle S theta2610SimpleGraph)
    (R : EdgeChainRealization T) :
    theta2610RotOf T ≠ .rot0 :=
  theta2610_connected_forbids_rot0 T
    (edgeChainRealization_implies_connected T R theta2610_isConnectedGraph theta2610_deg_pos)

/-- **`rot0` Impossibility for $\Theta(2,8,8)$ from `EdgeChainRealization`**: -/
theorem theta288_chainRealization_forbids_rot0 {S : S2JordanSchoenfliesModel}
    (T : TopologicalS2Thrackle S theta288SimpleGraph)
    (R : EdgeChainRealization T) :
    theta288RotOf T ≠ .rot0 :=
  theta288_connected_forbids_rot0 T
    (edgeChainRealization_implies_connected T R theta288_isConnectedGraph theta288_deg_pos)

/-- **Strengthened Global Refutation of $\Theta(2,6,10)$ (Connected Planarization)**:
    Eliminates both `rotOf` and `hRot0Impossible` by constructively using `theta2610RotOf`
    and `theta2610_connected_forbids_rot0`. -/
theorem theta2610_no_connected_topological_s2_thrackle_fast
    (S : S2JordanSchoenfliesModel)
    (baseDB : FastClauseDB)
    (hRot1Encodes : ∀ T : TopologicalS2Thrackle S theta2610SimpleGraph,
      theta2610RotOf T = .rot1 → ∃ a : Assign, fastDbEval a baseDB)
    (hLeafUnsat : ∀ c ∈ theta2610GlobalCubes293,
      ∀ a : Assign, ¬ fastDbEval a (appendCubeUnitsFast baseDB c)) :
    ¬ ∃ T : TopologicalS2Thrackle S theta2610SimpleGraph, IsConnectedMap T.sigma T.sigmaInv := by
  rintro ⟨T, hConn⟩
  cases hrot : theta2610RotOf T with
  | rot0 => exact theta2610_connected_forbids_rot0 T hConn hrot
  | rot1 =>
    obtain ⟨a, ha⟩ := hRot1Encodes T hrot
    exact theta2610_293_cubes_global_unsat_fast baseDB hLeafUnsat a ha

/-- **Strengthened Global Refutation of $\Theta(2,6,10)$ (Edge-Chain Realization)**:
    Eliminates `rotOf`, `hRot0Impossible`, and `IsConnectedMap` in favor of `EdgeChainRealization`. -/
theorem theta2610_no_chainRealized_topological_s2_thrackle_fast
    (S : S2JordanSchoenfliesModel)
    (baseDB : FastClauseDB)
    (hRot1Encodes : ∀ T : TopologicalS2Thrackle S theta2610SimpleGraph,
      theta2610RotOf T = .rot1 → ∃ a : Assign, fastDbEval a baseDB)
    (hLeafUnsat : ∀ c ∈ theta2610GlobalCubes293,
      ∀ a : Assign, ¬ fastDbEval a (appendCubeUnitsFast baseDB c)) :
    ¬ ∃ T : TopologicalS2Thrackle S theta2610SimpleGraph, Nonempty (EdgeChainRealization T) := by
  rintro ⟨T, ⟨R⟩⟩
  exact theta2610_no_connected_topological_s2_thrackle_fast S baseDB hRot1Encodes hLeafUnsat
    ⟨T, edgeChainRealization_implies_connected T R theta2610_isConnectedGraph theta2610_deg_pos⟩

/-- **Strengthened Global Refutation of $\Theta(2,8,8)$ (Connected Planarization)**:
    Eliminates both `rotOf` and `hRot0Impossible` by constructively using `theta288RotOf`
    and `theta288_connected_forbids_rot0`. -/
theorem theta288_no_connected_topological_s2_thrackle_fast
    (S : S2JordanSchoenfliesModel)
    (baseDB : FastClauseDB)
    (hRot1Encodes : ∀ T : TopologicalS2Thrackle S theta288SimpleGraph,
      theta288RotOf T = .rot1 → ∃ a : Assign, fastDbEval a baseDB)
    (hLeafUnsat : ∀ c ∈ theta288GlobalCubes34,
      ∀ a : Assign, ¬ fastDbEval a (appendCubeUnitsFast baseDB c)) :
    ¬ ∃ T : TopologicalS2Thrackle S theta288SimpleGraph, IsConnectedMap T.sigma T.sigmaInv := by
  rintro ⟨T, hConn⟩
  cases hrot : theta288RotOf T with
  | rot0 => exact theta288_connected_forbids_rot0 T hConn hrot
  | rot1 =>
    obtain ⟨a, ha⟩ := hRot1Encodes T hrot
    exact theta288_34_cubes_global_unsat_fast baseDB hLeafUnsat a ha

/-- **Strengthened Global Refutation of $\Theta(2,8,8)$ (Edge-Chain Realization)**:
    Eliminates `rotOf`, `hRot0Impossible`, and `IsConnectedMap` in favor of `EdgeChainRealization`. -/
theorem theta288_no_chainRealized_topological_s2_thrackle_fast
    (S : S2JordanSchoenfliesModel)
    (baseDB : FastClauseDB)
    (hRot1Encodes : ∀ T : TopologicalS2Thrackle S theta288SimpleGraph,
      theta288RotOf T = .rot1 → ∃ a : Assign, fastDbEval a baseDB)
    (hLeafUnsat : ∀ c ∈ theta288GlobalCubes34,
      ∀ a : Assign, ¬ fastDbEval a (appendCubeUnitsFast baseDB c)) :
    ¬ ∃ T : TopologicalS2Thrackle S theta288SimpleGraph, Nonempty (EdgeChainRealization T) := by
  rintro ⟨T, ⟨R⟩⟩
  exact theta288_no_connected_topological_s2_thrackle_fast S baseDB hRot1Encodes hLeafUnsat
    ⟨T, edgeChainRealization_implies_connected T R theta288_isConnectedGraph theta288_deg_pos⟩

end Db666

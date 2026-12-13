import Db666Verify.ContinuousTopologyBridge
import Db666Verify.FilkovicTKBridge
import Db666Verify.Db666GlobalRefutation

/-!
# NonVacuityWitness: Constructive Positive Witnesses for `TopologicalS2Thrackle`,
`SlitDiskData`, and `Slit2DiskData`

Constructs an explicit finite `S2JordanSchoenfliesModel` and explicit positive witnesses
realizing the regular pentagram thrackle of $C_5$ on $S^2$
(`|V| = 5, |E| = 5, |X| = 5, |V^×| = 10, |E^×| = 15, |F^×| = 7, χ = 2`),
proving in pure Lean 4 core (`0 sorry`, `0` custom axioms, `0 native_decide`, `0` warnings):
1. `topologicalS2Thrackle_nonvacuous : ∃ S, Nonempty (TopologicalS2Thrackle S c5SimpleGraph)`
2. `slitDiskData_nonvacuous`: inhabits `SlitDiskData` on $D_{e_0}$ (`numCrossR = 2`, `L = 6`)
   with explicit realized legs exercising both `(K1)` (disjoint crossing) and `(K2)` (adjacent non-interleaving).
3. `slit2DiskData_nonvacuous`: inhabits `Slit2DiskData` on $D_{e_0 \cup e_1}$ (`numCross1 = 2`,
   `numCross2 = 2`, `L = 12`) with explicit realized legs exercising both crossing and non-interleaving.
-/

namespace Db666

/-- The 5-cycle $C_5$ (`|V| = 5, |E| = 5, |X| = 5`). -/
def c5SimpleGraph : SimpleGraphFin where
  numVerts := 5
  numEdges := 5
  endpoints := fun e => (e, ⟨(e.val + 1) % 5, Nat.mod_lt _ (by decide)⟩)
  no_loops := by decide
  no_parallel := by decide

/-- Explicit finite Jordan–Schoenflies model supporting the $C_5$ pentagram thrackle
    and its slit disks ($L = 6$ and $L = 12$).
    - Points `0..4`: original vertices of $C_5$.
    - Points `5..9`: the 5 transverse edge crossings.
    - Points `10..21`: up to 12 boundary coordinates on slit-disk boundaries.
    - `JordanCurve := Nat × Nat × Nat` encodes `(L, p1, p2)` for a leg loop with boundary endpoints `p1, p2 < L`. -/
def c5CrossingTable : Fin 5 → Fin 5 → Option (Fin 5) := fun e1 e2 =>
  match e1.val, e2.val with
  | 0, 2 => some ⟨0, by decide⟩
  | 0, 3 => some ⟨1, by decide⟩
  | 1, 3 => some ⟨2, by decide⟩
  | 1, 4 => some ⟨3, by decide⟩
  | 2, 0 => some ⟨0, by decide⟩
  | 2, 4 => some ⟨4, by decide⟩
  | 3, 0 => some ⟨1, by decide⟩
  | 3, 1 => some ⟨2, by decide⟩
  | 4, 1 => some ⟨3, by decide⟩
  | 4, 2 => some ⟨4, by decide⟩
  | _, _ => none

def c5CrossingPair : Fin 5 → Fin 5 × Fin 5 := fun x =>
  match x.val with
  | 0 => (⟨0, by decide⟩, ⟨2, by decide⟩)
  | 1 => (⟨0, by decide⟩, ⟨3, by decide⟩)
  | 2 => (⟨1, by decide⟩, ⟨3, by decide⟩)
  | 3 => (⟨1, by decide⟩, ⟨4, by decide⟩)
  | 4 => (⟨2, by decide⟩, ⟨4, by decide⟩)
  | _ => (⟨0, by decide⟩, ⟨2, by decide⟩)

def c5ArcInteriorBool (e : Fin 5) (p : Fin 22) : Bool :=
  if _h : 5 ≤ p.val ∧ p.val < 10 then
    let x : Fin 5 := ⟨p.val - 5, by omega⟩
    (c5CrossingPair x).1 == e || (c5CrossingPair x).2 == e
  else false

def c5CrossTransBool (e1 e2 : Fin 5) (p : Fin 22) : Bool :=
  if _h : 5 ≤ p.val ∧ p.val < 10 then
    match c5CrossingTable e1 e2 with
    | some x => x.val == p.val - 5
    | none => false
  else false

def c5SideOf (c : Nat × Nat × Nat) (p : Fin 22) : Bool :=
  if p.val ≥ 10 then
    cwStrictBetween c.1 c.2.1 (p.val - 10) c.2.2
  else
    decide (p.val < 5)

def c5S2Model : S2JordanSchoenfliesModel where
  Point := Fin 22
  SimpleArc := Fin 5
  JordanCurve := Nat × Nat × Nat
  arcMem := fun e p =>
    p.val = (c5SimpleGraph.endpoints e).1.val ∨
    p.val = (c5SimpleGraph.endpoints e).2.val ∨
    c5ArcInteriorBool e p = true
  arcInterior := fun e p => c5ArcInteriorBool e p = true
  arcEndpoints := fun e =>
    (⟨(c5SimpleGraph.endpoints e).1.val, Nat.lt_trans (c5SimpleGraph.endpoints e).1.isLt (by decide)⟩,
     ⟨(c5SimpleGraph.endpoints e).2.val, Nat.lt_trans (c5SimpleGraph.endpoints e).2.isLt (by decide)⟩)
  arc_endpoints_ne := by decide
  arc_endpoints_mem := by intro e; exact ⟨Or.inl rfl, Or.inr (Or.inl rfl)⟩
  arc_interior_subset := by intro e p hp; exact Or.inr (Or.inr hp)
  arc_interior_ne_endpoints := by decide
  curveMem := fun c p => p.val = 10 + c.2.1 ∨ p.val = 10 + c.2.2
  sideOf := c5SideOf
  crossOdd := fun p q c => (c5SideOf c p != c5SideOf c q)
  jordan_separation_parity := by intro _ _ _ _ _; rfl
  schoenflies_two_disks_nonempty := by
    intro c
    refine ⟨⟨⟨0, by decide⟩, ?_, rfl⟩, ⟨⟨5, by decide⟩, ?_, rfl⟩⟩
    · intro h; rcases h with h1 | h2 <;> (dsimp at *; omega)
    · intro h; rcases h with h1 | h2 <;> (dsimp at *; omega)
  crossesTransverselyAt := fun e1 e2 p => c5CrossTransBool e1 e2 p = true
  transverse_symm := by decide
  transverse_in_interior := by decide
  transverse_irrefl := by decide

private def c5SigmaArr : Array Nat := #[29, 15, 16, 20, 19, 6, 5, 21, 22, 26, 25, 12, 11, 27, 28, 2, 1, 18, 17, 3, 4, 8, 7, 24, 23, 9, 10, 14, 13, 0]
private def c5SigmaInvArr : Array Nat := #[29, 16, 15, 19, 20, 6, 5, 22, 21, 25, 26, 12, 11, 28, 27, 1, 2, 18, 17, 4, 3, 7, 8, 24, 23, 10, 9, 13, 14, 0]
private def c5DartEdgeArr : Array Nat := #[0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4]
private def c5DartDirArr : Array Bool := #[false, true, false, true, false, false, false, false, true, false, true, false, false, true, false, true, false, false, false, false, true, false, true, false, false, true, false, true, false, false]

private def c5Sigma (d : Fin 30) : Fin 30 :=
  ⟨c5SigmaArr[d.val]! % 30, Nat.mod_lt _ (by decide)⟩

private def c5SigmaInv (d : Fin 30) : Fin 30 :=
  ⟨c5SigmaInvArr[d.val]! % 30, Nat.mod_lt _ (by decide)⟩

private def c5DartVert (d : Fin 30) : Fin 5 ⊕ Fin 5 :=
  match d.val with
  | 0 => Sum.inl ⟨0, by decide⟩
  | 1 => Sum.inr ⟨0, by decide⟩
  | 2 => Sum.inr ⟨0, by decide⟩
  | 3 => Sum.inr ⟨1, by decide⟩
  | 4 => Sum.inr ⟨1, by decide⟩
  | 5 => Sum.inl ⟨1, by decide⟩
  | 6 => Sum.inl ⟨1, by decide⟩
  | 7 => Sum.inr ⟨2, by decide⟩
  | 8 => Sum.inr ⟨2, by decide⟩
  | 9 => Sum.inr ⟨3, by decide⟩
  | 10 => Sum.inr ⟨3, by decide⟩
  | 11 => Sum.inl ⟨2, by decide⟩
  | 12 => Sum.inl ⟨2, by decide⟩
  | 13 => Sum.inr ⟨4, by decide⟩
  | 14 => Sum.inr ⟨4, by decide⟩
  | 15 => Sum.inr ⟨0, by decide⟩
  | 16 => Sum.inr ⟨0, by decide⟩
  | 17 => Sum.inl ⟨3, by decide⟩
  | 18 => Sum.inl ⟨3, by decide⟩
  | 19 => Sum.inr ⟨1, by decide⟩
  | 20 => Sum.inr ⟨1, by decide⟩
  | 21 => Sum.inr ⟨2, by decide⟩
  | 22 => Sum.inr ⟨2, by decide⟩
  | 23 => Sum.inl ⟨4, by decide⟩
  | 24 => Sum.inl ⟨4, by decide⟩
  | 25 => Sum.inr ⟨3, by decide⟩
  | 26 => Sum.inr ⟨3, by decide⟩
  | 27 => Sum.inr ⟨4, by decide⟩
  | 28 => Sum.inr ⟨4, by decide⟩
  | 29 => Sum.inl ⟨0, by decide⟩
  | _ => Sum.inl ⟨0, by decide⟩

private def c5DartEdge (d : Fin 30) : Fin 5 :=
  ⟨c5DartEdgeArr[d.val]! % 5, Nat.mod_lt _ (by decide)⟩

private def c5DartDir (d : Fin 30) : Bool :=
  c5DartDirArr[d.val]!

private def c5EndpointDart (e : Fin 5) (b : Bool) : Fin 30 :=
  match e.val, b with
  | 0, false => ⟨0, by decide⟩
  | 0, true => ⟨5, by decide⟩
  | 1, false => ⟨6, by decide⟩
  | 1, true => ⟨11, by decide⟩
  | 2, false => ⟨12, by decide⟩
  | 2, true => ⟨17, by decide⟩
  | 3, false => ⟨18, by decide⟩
  | 3, true => ⟨23, by decide⟩
  | 4, false => ⟨24, by decide⟩
  | 4, true => ⟨29, by decide⟩
  | _, _ => ⟨0, by decide⟩

private def c5EndpointDartInv (d : Fin 30) : Fin 5 × Bool :=
  match d.val with
  | 0 => (⟨0, by decide⟩, false)
  | 5 => (⟨0, by decide⟩, true)
  | 6 => (⟨1, by decide⟩, false)
  | 11 => (⟨1, by decide⟩, true)
  | 12 => (⟨2, by decide⟩, false)
  | 17 => (⟨2, by decide⟩, true)
  | 18 => (⟨3, by decide⟩, false)
  | 23 => (⟨3, by decide⟩, true)
  | 24 => (⟨4, by decide⟩, false)
  | 29 => (⟨4, by decide⟩, true)
  | _ => (⟨0, by decide⟩, false)

private def c5CrossDart (x : Fin 5) (k : Fin 4) : Fin 30 :=
  match x.val, k.val with
  | 0, 0 => ⟨2, by decide⟩
  | 0, 1 => ⟨16, by decide⟩
  | 0, 2 => ⟨1, by decide⟩
  | 0, 3 => ⟨15, by decide⟩
  | 1, 0 => ⟨4, by decide⟩
  | 1, 1 => ⟨19, by decide⟩
  | 1, 2 => ⟨3, by decide⟩
  | 1, 3 => ⟨20, by decide⟩
  | 2, 0 => ⟨7, by decide⟩
  | 2, 1 => ⟨21, by decide⟩
  | 2, 2 => ⟨8, by decide⟩
  | 2, 3 => ⟨22, by decide⟩
  | 3, 0 => ⟨9, by decide⟩
  | 3, 1 => ⟨26, by decide⟩
  | 3, 2 => ⟨10, by decide⟩
  | 3, 3 => ⟨25, by decide⟩
  | 4, 0 => ⟨14, by decide⟩
  | 4, 1 => ⟨28, by decide⟩
  | 4, 2 => ⟨13, by decide⟩
  | 4, 3 => ⟨27, by decide⟩
  | _, _ => ⟨0, by decide⟩

private def c5VertexOrbits : List (List (Fin 30)) :=
  [ [⟨0, by decide⟩, ⟨29, by decide⟩]
  , [⟨5, by decide⟩, ⟨6, by decide⟩]
  , [⟨11, by decide⟩, ⟨12, by decide⟩]
  , [⟨17, by decide⟩, ⟨18, by decide⟩]
  , [⟨23, by decide⟩, ⟨24, by decide⟩]
  , [⟨2, by decide⟩, ⟨16, by decide⟩, ⟨1, by decide⟩, ⟨15, by decide⟩]
  , [⟨4, by decide⟩, ⟨19, by decide⟩, ⟨3, by decide⟩, ⟨20, by decide⟩]
  , [⟨7, by decide⟩, ⟨21, by decide⟩, ⟨8, by decide⟩, ⟨22, by decide⟩]
  , [⟨9, by decide⟩, ⟨26, by decide⟩, ⟨10, by decide⟩, ⟨25, by decide⟩]
  , [⟨14, by decide⟩, ⟨28, by decide⟩, ⟨13, by decide⟩, ⟨27, by decide⟩]
  ]

private def c5FaceOrbits : List (List (Fin 30)) :=
  [ [⟨0, by decide⟩, ⟨16, by decide⟩, ⟨18, by decide⟩, ⟨4, by decide⟩, ⟨6, by decide⟩, ⟨22, by decide⟩, ⟨24, by decide⟩, ⟨10, by decide⟩, ⟨12, by decide⟩, ⟨28, by decide⟩]
  , [⟨1, by decide⟩, ⟨29, by decide⟩, ⟨14, by decide⟩]
  , [⟨2, by decide⟩, ⟨19, by decide⟩, ⟨17, by decide⟩]
  , [⟨3, by decide⟩, ⟨15, by decide⟩, ⟨27, by decide⟩, ⟨9, by decide⟩, ⟨21, by decide⟩]
  , [⟨5, by decide⟩, ⟨20, by decide⟩, ⟨7, by decide⟩]
  , [⟨8, by decide⟩, ⟨25, by decide⟩, ⟨23, by decide⟩]
  , [⟨11, by decide⟩, ⟨26, by decide⟩, ⟨13, by decide⟩]
  ]

private def c5VertexDecomp : OrbitDecomposition c5Sigma where
  orbits := c5VertexOrbits
  nonempty := by decide
  closed := by decide
  nodup_flatten := by decide
  complete := by decide

private def c5FaceDecomp : OrbitDecomposition (c5SigmaInv ∘ @alphaFin 15) where
  orbits := c5FaceOrbits
  nonempty := by decide
  closed := by decide
  nodup_flatten := by decide
  complete := by decide

/-- Explicit constructive `TopologicalS2Thrackle` witnessing the $C_5$ pentagram thrackle on $S^2$. -/
def c5PentagramThrackle : TopologicalS2Thrackle c5S2Model c5SimpleGraph where
  vertexPos := fun v => ⟨v.val, Nat.lt_trans v.isLt (by decide)⟩
  vertexPos_inj := by intro u v h; exact Fin.ext (by have := congrArg Fin.val h; exact this)
  edgeArc := id
  edge_endpoints := by intro e; rfl
  edge_no_extra_vertex := by dsimp [c5S2Model, c5SimpleGraph]; decide
  adj_no_interior_intersection := by dsimp [c5S2Model, c5SimpleGraph]; decide
  disjoint_exists_transverse := by dsimp [c5S2Model, c5SimpleGraph]; decide
  disjoint_unique_intersection := by dsimp [c5S2Model, c5SimpleGraph]; decide
  no_triple_crossing := by dsimp [c5S2Model, c5SimpleGraph]; decide
  numCrossVerts := 5
  crossPos := fun x => ⟨x.val + 5, by omega⟩
  crossPos_inj := by intro x y h; exact Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)
  crossPos_surj := by dsimp [c5S2Model, c5SimpleGraph]; decide
  crossingOf := c5CrossingTable
  crossingPair := c5CrossingPair
  crossingOf_some_iff := by dsimp [c5S2Model, c5SimpleGraph]; decide
  crossingPair_geom := by dsimp [c5S2Model, c5SimpleGraph]; decide
  numPlanarEdges := 15
  sigma := c5Sigma
  sigmaInv := c5SigmaInv
  sigma_left_inv := by dsimp [c5S2Model, c5SimpleGraph]; decide
  sigma_right_inv := by dsimp [c5S2Model, c5SimpleGraph]; decide
  dartVert := c5DartVert
  dartVert_sigma := by dsimp [c5S2Model, c5SimpleGraph]; decide
  dartEdge := c5DartEdge
  dartDir := c5DartDir
  dartEdge_twin := by dsimp [c5S2Model, c5SimpleGraph]; decide
  endpointDart := c5EndpointDart
  endpointDartInv := fun d _ => c5EndpointDartInv d
  endpointDart_vert := by dsimp [c5S2Model, c5SimpleGraph]; decide
  endpointDart_edge := by dsimp [c5S2Model, c5SimpleGraph]; decide
  endpointDart_left_inv := by dsimp [c5S2Model, c5SimpleGraph]; decide
  endpointDart_right_inv := by
    have haux : ∀ (d : Fin 30) (v : Fin 5), c5DartVert d = Sum.inl v →
        c5EndpointDart (c5EndpointDartInv d).1 (c5EndpointDartInv d).2 = d := by decide
    intro d ⟨v, hv⟩
    exact haux d v hv
  origVert_single_cycle := by
    have hvdeg : ∀ v : Fin 5, c5SimpleGraph.vertexDeg v = 2 := by
      intro v
      have hall : (List.finRange 5).all (fun u => c5SimpleGraph.vertexDeg u == 2) = true := by decide
      exact beq_iff_eq.mp ((List.all_eq_true.mp hall) v (List.mem_finRange v))
    have h1 : ∀ (v : Fin 5) (d : Fin 30), c5DartVert d = Sum.inl v → iterFun c5Sigma 1 d ≠ d := by decide
    have h2 : ∀ (v : Fin 5) (d : Fin 30), c5DartVert d = Sum.inl v → iterFun c5Sigma 2 d = d := by decide
    intro v d hd _
    rw [hvdeg v]
    refine ⟨?_, h2 v d hd⟩
    intro j hj1 hj2
    have hj : j = 1 := by omega
    subst hj
    exact h1 v d hd
  subdivided_edge_twin_is_crossing := by
    have haux : ∀ (e : Fin 5) (b : Bool),
        ∃ x : Fin 5, c5DartVert (@alphaFin 15 (c5EndpointDart e b)) = Sum.inr x := by decide
    intro e _ _ b
    exact haux e b
  crossDart := c5CrossDart
  crossDart_vert := by dsimp [c5S2Model, c5SimpleGraph]; decide
  crossDart_inj := by dsimp [c5S2Model, c5SimpleGraph]; decide
  crossDart_surj := by dsimp [c5S2Model, c5SimpleGraph]; decide
  crossDart_sigma := by dsimp [c5S2Model, c5SimpleGraph]; decide
  crossDart_edge := by dsimp [c5S2Model, c5SimpleGraph]; decide
  crossDart_dir := by decide
  numFaces := 7
  vertexDecomp := c5VertexDecomp
  vertexDecomp_count := rfl
  faceDecomp := c5FaceDecomp
  faceDecomp_count := rfl
  schoenflies_euler_chi := rfl
  combMap_euler_chi := by decide

/-- **Non-Vacuity Theorem 1**: `TopologicalS2Thrackle` is constructively inhabited on $C_5$. -/
theorem topologicalS2Thrackle_nonvacuous :
    ∃ (S : S2JordanSchoenfliesModel), Nonempty (TopologicalS2Thrackle S c5SimpleGraph) :=
  ⟨c5S2Model, ⟨c5PentagramThrackle⟩⟩

/-! ## Constructive Positive Witnesses for `SlitDiskData` and `Slit2DiskData` on $C_5$ -/

private def c5Rot : Fin 5 × Bool → Fin 5 × Bool
  | (e, false) => (⟨(e.val + 4) % 5, Nat.mod_lt _ (by decide)⟩, true)
  | (e, true)  => (⟨(e.val + 1) % 5, Nat.mod_lt _ (by decide)⟩, false)

/-- Explicit `CrossingPattern` for the $C_5$ pentagram thrackle. -/
def c5CrossingPattern : CrossingPattern c5SimpleGraph where
  sgn := fun e1 e2 => decide (e1.val < e2.val)
  sgn_antisymm := by decide
  crossOrder := fun _ x y => decide (x.val < y.val)
  crossOrder_irrefl := by decide
  crossOrder_asym := by decide
  crossOrder_trans := by decide
  crossOrder_total := by decide
  rot := c5Rot
  rotInv := c5Rot
  rot_preserves_vert := by intro ⟨e, b⟩; revert e b; decide
  rot_left_inv := by intro ⟨e, b⟩; cases b <;> exact Prod.ext (Fin.ext (by have := e.isLt; dsimp [c5Rot, c5SimpleGraph] at *; omega)) rfl
  rot_right_inv := by intro ⟨e, b⟩; cases b <;> exact Prod.ext (Fin.ext (by have := e.isLt; dsimp [c5Rot, c5SimpleGraph] at *; omega)) rfl
  rot_single_cycle := by
    have hvdeg : ∀ v : Fin 5, c5SimpleGraph.vertexDeg v = 2 := by
      intro v
      have hall : (List.finRange 5).all (fun u => c5SimpleGraph.vertexDeg u == 2) = true := by decide
      exact beq_iff_eq.mp ((List.all_eq_true.mp hall) v (List.mem_finRange v))
    have h1 : ∀ (e : Fin 5) (b : Bool), iterFun c5Rot 1 (e, b) ≠ (e, b) := by decide
    have h2 : ∀ (e : Fin 5) (b : Bool), iterFun c5Rot 2 (e, b) = (e, b) := by decide
    intro v ⟨e, b⟩ _ _
    rw [hvdeg v]
    refine ⟨?_, h2 e b⟩
    intro j hj1 hj2
    have hj : j = 1 := by omega
    subst hj
    exact h1 e b

/-- Three concrete realized legs inside the 1-edge slit disk $D_{e_0}$ (`L = 6`):
    - `c5Slit1LegE1`: edge `e1` (`0 → 3`)
    - `c5Slit1LegE3`: edge `e3` (`2 → 4`) — disjoint from `e1`, interleaves (`chordsCross 6 0 3 2 4 = true`), `legCrossCount = 1`
    - `c5Slit1LegE2`: edge `e2` (`4 → 5`) — adjacent to `e1` and `e3`, non-interleaving (`chordsCross 6 0 3 4 5 = false`), `legCrossCount = 0` -/
def c5Slit1LegE1 : CutDiskLeg c5S2Model c5SimpleGraph (slitBoundaryLen 2) :=
  { edge := ⟨1, by decide⟩, p1 := ⟨0, by decide⟩, p2 := ⟨3, by decide⟩, endpoints_ne := by decide, arc := ⟨1, by decide⟩ }

def c5Slit1LegE3 : CutDiskLeg c5S2Model c5SimpleGraph (slitBoundaryLen 2) :=
  { edge := ⟨3, by decide⟩, p1 := ⟨2, by decide⟩, p2 := ⟨4, by decide⟩, endpoints_ne := by decide, arc := ⟨3, by decide⟩ }

def c5Slit1LegE2 : CutDiskLeg c5S2Model c5SimpleGraph (slitBoundaryLen 2) :=
  { edge := ⟨2, by decide⟩, p1 := ⟨4, by decide⟩, p2 := ⟨5, by decide⟩, endpoints_ne := by decide, arc := ⟨2, by decide⟩ }

def c5Slit1Realized (l : CutDiskLeg c5S2Model c5SimpleGraph (slitBoundaryLen 2)) : Prop :=
  l = c5Slit1LegE1 ∨ l = c5Slit1LegE3 ∨ l = c5Slit1LegE2

private def c5RankOnE0 (e : Fin 5) (_h : c5SimpleGraph.mustCross ⟨0, by decide⟩ e = true) : Fin 2 :=
  if e.val == 2 then ⟨0, by decide⟩ else ⟨1, by decide⟩

private def c5RankOnE1 (e : Fin 5) (_h : c5SimpleGraph.mustCross ⟨1, by decide⟩ e = true) : Fin 2 :=
  if e.val == 3 then ⟨0, by decide⟩ else ⟨1, by decide⟩

/-- Explicit constructive `SlitDiskData` for $C_5$ cut along edge `e0` (`numCrossR = 2`, `L = 6`). -/
def c5SlitDiskData :
    SlitDiskData c5S2Model c5SimpleGraph c5PentagramThrackle c5CrossingPattern ⟨0, by decide⟩ where
  numCrossR := 2
  rankOnR := c5RankOnE0
  rankOnR_mono := by
    intro x y hx hy
    dsimp [c5RankOnE0, c5CrossingPattern]
    revert x y hx hy
    decide
  realizedLeg := c5Slit1Realized
  realizedLeg_subarc := by
    intro l hl p hp
    rcases hl with rfl | rfl | rfl <;> exact hp
  boundaryPt := fun i => ⟨10 + i.val, by have hi := i.isLt; dsimp [slitBoundaryLen, slit2BoundaryLen] at hi; omega⟩
  legLoop := fun l => (slitBoundaryLen 2, l.p1.val, l.p2.val)
  boundaryPt_off_loop := by
    intro l _ x hx1 hx2 hmem
    dsimp [c5S2Model] at hmem
    rcases hmem with h1 | h2
    · exact hx1 (Fin.ext (by omega))
    · exact hx2 (Fin.ext (by omega))
  legLoop_side_cw := by
    intro l _ x _ _
    dsimp [c5S2Model, c5SideOf]
    have hge : 10 + x.val ≥ 10 := by omega
    simp [hge]
  legCrossCount := fun l2 l1 =>
    if chordsCross (slitBoundaryLen 2) l1.p1.val l1.p2.val l2.p1.val l2.p2.val then 1 else 0
  legCross_pos_witness := by
    intro l1 l2 hl1 hl2 hpos
    rcases hl1 with rfl | rfl | rfl <;> rcases hl2 with rfl | rfl | rfl
    all_goals first
      | (exfalso; revert hpos; decide)
      | exact ⟨⟨7, by decide⟩, by dsimp [c5S2Model, c5PentagramThrackle, c5Slit1LegE1, c5Slit1LegE3]; decide⟩
  legCross_ge2_witness := by
    intro l1 l2 _ _ hge2
    split at hge2 <;> omega
  leg_cross_parity := by
    intro l1 l2 _ _ _ _ _ _
    dsimp [c5S2Model, c5SideOf, chordsCross]
    have hge1 : 10 + l2.p1.val ≥ 10 := by omega
    have hge2 : 10 + l2.p2.val ≥ 10 := by omega
    simp only [hge1, hge2, ↓reduceIte, Nat.add_sub_cancel_left]
    by_cases hcc : (cwStrictBetween (slitBoundaryLen 2) l1.p1.val l2.p1.val l1.p2.val !=
        cwStrictBetween (slitBoundaryLen 2) l1.p1.val l2.p2.val l1.p2.val) = true <;> simp [hcc]

/-- **Non-Vacuity Theorem 2**: `SlitDiskData` is constructively inhabited on $C_5$ with `numCrossR = 2` (`L = 6`)
    and non-trivial realized legs witnessing both crossing (`K1`) and non-interleaving (`K2`). -/
theorem slitDiskData_nonvacuous :
    ∃ (D : SlitDiskData c5S2Model c5SimpleGraph c5PentagramThrackle c5CrossingPattern ⟨0, by decide⟩),
      D.numCrossR = 2 ∧
      ∃ l1 l2 l3, D.realizedLeg l1 ∧ D.realizedLeg l2 ∧ D.realizedLeg l3 ∧
        D.legCrossCount l2 l1 = 1 ∧ D.legCrossCount l3 l1 = 0 :=
  ⟨c5SlitDiskData, rfl, c5Slit1LegE1, c5Slit1LegE3, c5Slit1LegE2,
    Or.inl rfl, Or.inr (Or.inl rfl), Or.inr (Or.inr rfl), by decide, by decide⟩

/-- Three concrete realized legs inside the 2-edge adjacent slit disk $D_{e_0 \cup e_1}$ (`L = 12`):
    - `c5Slit2LegE3`: edge `e3` (`0 → 6`)
    - `c5Slit2LegE1`: edge `e1` (`3 → 9`) — disjoint from `e3`, interleaves (`chordsCross 12 0 6 3 9 = true`), `legCrossCount = 1`
    - `c5Slit2LegE2`: edge `e2` (`1 → 2`) — adjacent to `e3` and `e1`, non-interleaving, `legCrossCount = 0` -/
def c5Slit2LegE3 : CutDiskLeg c5S2Model c5SimpleGraph (slit2BoundaryLen 2 2) :=
  { edge := ⟨3, by decide⟩, p1 := ⟨0, by decide⟩, p2 := ⟨6, by decide⟩, endpoints_ne := by decide, arc := ⟨3, by decide⟩ }

def c5Slit2LegE1 : CutDiskLeg c5S2Model c5SimpleGraph (slit2BoundaryLen 2 2) :=
  { edge := ⟨1, by decide⟩, p1 := ⟨3, by decide⟩, p2 := ⟨9, by decide⟩, endpoints_ne := by decide, arc := ⟨1, by decide⟩ }

def c5Slit2LegE2 : CutDiskLeg c5S2Model c5SimpleGraph (slit2BoundaryLen 2 2) :=
  { edge := ⟨2, by decide⟩, p1 := ⟨1, by decide⟩, p2 := ⟨2, by decide⟩, endpoints_ne := by decide, arc := ⟨2, by decide⟩ }

def c5Slit2Realized (l : CutDiskLeg c5S2Model c5SimpleGraph (slit2BoundaryLen 2 2)) : Prop :=
  l = c5Slit2LegE3 ∨ l = c5Slit2LegE1 ∨ l = c5Slit2LegE2

/-- Explicit constructive `Slit2DiskData` for $C_5$ cut along adjacent edges `e0 ∪ e1` (`L = 12`). -/
def c5Slit2DiskData :
    Slit2DiskData c5S2Model c5SimpleGraph c5PentagramThrackle c5CrossingPattern
      ⟨0, by decide⟩ ⟨1, by decide⟩ where
  edges_adj := by decide
  numCross1 := 2
  numCross2 := 2
  rankOn1 := c5RankOnE0
  rankOn1_mono := by
    intro x y hx hy
    dsimp [c5RankOnE0, c5CrossingPattern]
    revert x y hx hy
    decide
  rankOn2 := c5RankOnE1
  rankOn2_mono := by
    intro x y hx hy
    dsimp [c5RankOnE1, c5CrossingPattern]
    revert x y hx hy
    decide
  realizedLeg := c5Slit2Realized
  realizedLeg_subarc := by
    intro l hl p hp
    rcases hl with rfl | rfl | rfl <;> exact hp
  boundaryPt := fun i => ⟨10 + i.val, by have hi := i.isLt; dsimp [slitBoundaryLen, slit2BoundaryLen] at hi; omega⟩
  legLoop := fun l => (slit2BoundaryLen 2 2, l.p1.val, l.p2.val)
  boundaryPt_off_loop := by
    intro l _ x hx1 hx2 hmem
    dsimp [c5S2Model] at hmem
    rcases hmem with h1 | h2
    · exact hx1 (Fin.ext (by omega))
    · exact hx2 (Fin.ext (by omega))
  legLoop_side_cw := by
    intro l _ x _ _
    dsimp [c5S2Model, c5SideOf]
    have hge : 10 + x.val ≥ 10 := by omega
    simp [hge]
  legCrossCount := fun l2 l1 =>
    if chordsCross (slit2BoundaryLen 2 2) l1.p1.val l1.p2.val l2.p1.val l2.p2.val then 1 else 0
  legCross_pos_witness := by
    intro l1 l2 hl1 hl2 hpos
    rcases hl1 with rfl | rfl | rfl <;> rcases hl2 with rfl | rfl | rfl
    all_goals first
      | (exfalso; revert hpos; decide)
      | exact ⟨⟨7, by decide⟩, by dsimp [c5S2Model, c5PentagramThrackle, c5Slit2LegE1, c5Slit2LegE3]; decide⟩
  legCross_ge2_witness := by
    intro l1 l2 _ _ hge2
    split at hge2 <;> omega
  leg_cross_parity := by
    intro l1 l2 _ _ _ _ _ _
    dsimp [c5S2Model, c5SideOf, chordsCross]
    have hge1 : 10 + l2.p1.val ≥ 10 := by omega
    have hge2 : 10 + l2.p2.val ≥ 10 := by omega
    simp only [hge1, hge2, ↓reduceIte, Nat.add_sub_cancel_left]
    by_cases hcc : (cwStrictBetween (slit2BoundaryLen 2 2) l1.p1.val l2.p1.val l1.p2.val !=
        cwStrictBetween (slit2BoundaryLen 2 2) l1.p1.val l2.p2.val l1.p2.val) = true <;> simp [hcc]

/-- **Non-Vacuity Theorem 3**: `Slit2DiskData` is constructively inhabited on $C_5$ cut along
    adjacent edges `e0 ∪ e1` (`L = 12`) with non-trivial realized legs witnessing both crossing and non-interleaving. -/
theorem slit2DiskData_nonvacuous :
    ∃ (D : Slit2DiskData c5S2Model c5SimpleGraph c5PentagramThrackle c5CrossingPattern
        ⟨0, by decide⟩ ⟨1, by decide⟩),
      D.numCross1 = 2 ∧ D.numCross2 = 2 ∧
      ∃ l1 l2 l3, D.realizedLeg l1 ∧ D.realizedLeg l2 ∧ D.realizedLeg l3 ∧
        D.legCrossCount l2 l1 = 1 ∧ D.legCrossCount l3 l1 = 0 :=
  ⟨c5Slit2DiskData, rfl, rfl, c5Slit2LegE3, c5Slit2LegE1, c5Slit2LegE2,
    Or.inl rfl, Or.inr (Or.inl rfl), Or.inr (Or.inr rfl), by decide, by decide⟩

end Db666

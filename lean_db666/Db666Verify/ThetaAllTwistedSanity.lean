import Db666Verify.AllTwistedBooleanLemmas
import Db666Verify.Theta2610Graph
import Db666Verify.Theta288Graph

/-!
# ThetaAllTwistedSanity: Concrete 4-Rotation & Face-Cycle Certificates for $\Theta(2,6,10)$ and $\Theta(2,8,8)$

Extends the collaborator's `ThetaAllTwistedSanity.lean` (SHA-256 package
`35116faac185bbd697e444a338673a24ff0a700434ca92f5962bb82f98b86cf0`) to cover both
original theta graphs ($\Theta(2,6,10)$ and $\Theta(2,8,8)$, not their planarizations):
- Bipartite twist-clearing (`switchedEdgeTwist ... = fun _ => false`)
- All four explicit pole rotation systems (`isPermArr`, `mapVEF`, `eulerChar`)
- Explicit dart-by-dart successor face-cycle certificates (`followsFaceCycle`, `Nodup`,
  complete 36-dart coverage, exact face lengths `[36]` for `rot0` vs `[8,12,16]` for
  $\Theta(2,6,10)$ `rot1` and `[10,10,16]` for $\Theta(2,8,8)$ `rot1`).

Note: These concrete checks alone do not derive a rotation system from an arbitrary
topological thrackle; see `ThetaLpsParity.lean` for constructive extraction from
`TopologicalS2Thrackle`.
-/

namespace Db666

/-! ## 1. Shared Exact Face-Cycle Successor Checker -/

/-- A finite certificate checks the actual successor of every dart, not merely
membership in a permutation-closed block. -/
def followsFaceCycle (permutation : Array Nat) (cycle : List Nat) : Bool :=
  !cycle.isEmpty &&
    (List.zip cycle (cycle.drop 1 ++ cycle.take 1)).all
      (fun pair => permutation[pair.1]! == pair.2)

/-! ## 2. $\Theta(2,6,10)$ Explicit 4-Rotation & Face-Cycle Certificates -/

theorem theta2610_all_twists_can_be_cleared :
    AllTwistedBoolean.switchedEdgeTwist theta2610SimpleGraph.endpoints
      theta2610BipartiteColor (fun _ => true) = (fun _ => false) :=
  AllTwistedBoolean.bipartite_clears_edge_twists _ _ theta2610_is_bipartite

theorem theta2610_pole_colors :
    theta2610BipartiteColor ⟨0, by decide⟩ = false ∧
    theta2610BipartiteColor ⟨1, by decide⟩ = false := by decide

/-- Darts are `2*edge` at its first endpoint and `2*edge+1` at its second.
The pole cycles are `(0,4,16)` and `(3,15,35)`, independently reversible.
Every degree-two vertex has its unique transposition. -/
def thetaPoleRotation (reverseFirst reverseSecond : Bool) : Array Nat :=
  #[if reverseFirst then 16 else 4, 2, 1,
    if reverseSecond then 35 else 15,
    if reverseFirst then 0 else 16,
    6, 5, 8, 7, 10, 9, 12, 11, 14, 13,
    if reverseSecond then 3 else 35,
    if reverseFirst then 4 else 0,
    18, 17, 20, 19, 22, 21, 24, 23, 26, 25, 28, 27, 30, 29, 32, 31, 34, 33,
    if reverseSecond then 15 else 3]

theorem thetaPoleRotation_valid (reverseFirst reverseSecond : Bool) :
    isPermArr (thetaPoleRotation reverseFirst reverseSecond) = true := by
  cases reverseFirst <;> cases reverseSecond <;> decide

set_option maxRecDepth 32768 in
theorem thetaPoleRotation_counts (reverseFirst reverseSecond : Bool) :
    mapVEF (thetaPoleRotation reverseFirst reverseSecond) =
      (17, 18, if reverseFirst == reverseSecond then 1 else 3) := by
  cases reverseFirst <;> cases reverseSecond <;> decide

theorem thetaPoleRotation_chi (reverseFirst reverseSecond : Bool) :
    eulerChar (thetaPoleRotation reverseFirst reverseSecond) =
      (if reverseFirst == reverseSecond then (0 : Int) else 2) := by
  unfold eulerChar
  rw [thetaPoleRotation_counts]
  cases reverseFirst <;> cases reverseSecond <;> decide

def thetaFaceCycles : Bool → Bool → List (List Nat)
  | false, false => [[0, 2, 15, 13, 11, 9, 7, 5, 16, 18, 20, 22, 24, 26, 28, 30, 32, 34, 3, 1, 4, 6, 8, 10, 12, 14, 35, 33, 31, 29, 27, 25, 23, 21, 19, 17]]
  | false, true => [[0, 2, 35, 33, 31, 29, 27, 25, 23, 21, 19, 17], [1, 4, 6, 8, 10, 12, 14, 3], [5, 16, 18, 20, 22, 24, 26, 28, 30, 32, 34, 15, 13, 11, 9, 7]]
  | true, false => [[0, 2, 15, 13, 11, 9, 7, 5], [1, 16, 18, 20, 22, 24, 26, 28, 30, 32, 34, 3], [4, 6, 8, 10, 12, 14, 35, 33, 31, 29, 27, 25, 23, 21, 19, 17]]
  | true, true => [[0, 2, 35, 33, 31, 29, 27, 25, 23, 21, 19, 17, 4, 6, 8, 10, 12, 14, 3, 1, 16, 18, 20, 22, 24, 26, 28, 30, 32, 34, 15, 13, 11, 9, 7, 5]]

set_option maxRecDepth 32768 in
theorem thetaFaceCycles_valid (reverseFirst reverseSecond : Bool) :
    (thetaFaceCycles reverseFirst reverseSecond).flatten.Nodup ∧
    (∀ dart : Fin 36, dart.val ∈ (thetaFaceCycles reverseFirst reverseSecond).flatten) ∧
    ((thetaFaceCycles reverseFirst reverseSecond).flatten.all (fun dart => dart < 36) = true) ∧
    ((thetaFaceCycles reverseFirst reverseSecond).all
      (followsFaceCycle (facePermOf (thetaPoleRotation reverseFirst reverseSecond))) = true) ∧
    (thetaFaceCycles reverseFirst reverseSecond).map List.length =
      (if reverseFirst == reverseSecond then [36]
       else if reverseFirst then [8, 12, 16] else [12, 8, 16]) := by
  cases reverseFirst <;> cases reverseSecond <;> decide

/-! ## 3. $\Theta(2,8,8)$ Explicit 4-Rotation & Face-Cycle Certificates -/

theorem theta288_all_twists_can_be_cleared :
    AllTwistedBoolean.switchedEdgeTwist theta288SimpleGraph.endpoints
      theta288BipartiteColor (fun _ => true) = (fun _ => false) :=
  AllTwistedBoolean.bipartite_clears_edge_twists _ _ theta288_is_bipartite

theorem theta288_pole_colors :
    theta288BipartiteColor ⟨0, by decide⟩ = false ∧
    theta288BipartiteColor ⟨1, by decide⟩ = false := by decide

/-- Explicit 4 pole rotations of $\Theta(2,8,8)$.
The pole cycles are `(0,4,20)` and `(3,19,35)`, independently reversible.
Every degree-two vertex has its unique transposition. -/
def theta288PoleRotation (reverseFirst reverseSecond : Bool) : Array Nat :=
  #[if reverseFirst then 20 else 4, 2, 1,
    if reverseSecond then 35 else 19,
    if reverseFirst then 0 else 20,
    6, 5, 8, 7, 10, 9, 12, 11, 14, 13, 16, 15, 18, 17,
    if reverseSecond then 3 else 35,
    if reverseFirst then 4 else 0,
    22, 21, 24, 23, 26, 25, 28, 27, 30, 29, 32, 31, 34, 33,
    if reverseSecond then 19 else 3]

theorem theta288PoleRotation_valid (reverseFirst reverseSecond : Bool) :
    isPermArr (theta288PoleRotation reverseFirst reverseSecond) = true := by
  cases reverseFirst <;> cases reverseSecond <;> decide

set_option maxRecDepth 32768 in
theorem theta288PoleRotation_counts (reverseFirst reverseSecond : Bool) :
    mapVEF (theta288PoleRotation reverseFirst reverseSecond) =
      (17, 18, if reverseFirst == reverseSecond then 1 else 3) := by
  cases reverseFirst <;> cases reverseSecond <;> decide

theorem theta288PoleRotation_chi (reverseFirst reverseSecond : Bool) :
    eulerChar (theta288PoleRotation reverseFirst reverseSecond) =
      (if reverseFirst == reverseSecond then (0 : Int) else 2) := by
  unfold eulerChar
  rw [theta288PoleRotation_counts]
  cases reverseFirst <;> cases reverseSecond <;> decide

def theta288FaceCycles : Bool → Bool → List (List Nat)
  | false, false => [[0, 2, 19, 17, 15, 13, 11, 9, 7, 5, 20, 22, 24, 26, 28, 30, 32, 34, 3, 1, 4, 6, 8, 10, 12, 14, 16, 18, 35, 33, 31, 29, 27, 25, 23, 21]]
  | false, true => [[0, 2, 35, 33, 31, 29, 27, 25, 23, 21], [1, 4, 6, 8, 10, 12, 14, 16, 18, 3], [5, 20, 22, 24, 26, 28, 30, 32, 34, 19, 17, 15, 13, 11, 9, 7]]
  | true, false => [[0, 2, 19, 17, 15, 13, 11, 9, 7, 5], [1, 20, 22, 24, 26, 28, 30, 32, 34, 3], [4, 6, 8, 10, 12, 14, 16, 18, 35, 33, 31, 29, 27, 25, 23, 21]]
  | true, true => [[0, 2, 35, 33, 31, 29, 27, 25, 23, 21, 4, 6, 8, 10, 12, 14, 16, 18, 3, 1, 20, 22, 24, 26, 28, 30, 32, 34, 19, 17, 15, 13, 11, 9, 7, 5]]

set_option maxRecDepth 32768 in
theorem theta288FaceCycles_valid (reverseFirst reverseSecond : Bool) :
    (theta288FaceCycles reverseFirst reverseSecond).flatten.Nodup ∧
    (∀ dart : Fin 36, dart.val ∈ (theta288FaceCycles reverseFirst reverseSecond).flatten) ∧
    ((theta288FaceCycles reverseFirst reverseSecond).flatten.all (fun dart => dart < 36) = true) ∧
    ((theta288FaceCycles reverseFirst reverseSecond).all
      (followsFaceCycle (facePermOf (theta288PoleRotation reverseFirst reverseSecond))) = true) ∧
    (theta288FaceCycles reverseFirst reverseSecond).map List.length =
      (if reverseFirst == reverseSecond then [36] else [10, 10, 16]) := by
  cases reverseFirst <;> cases reverseSecond <;> decide

end Db666

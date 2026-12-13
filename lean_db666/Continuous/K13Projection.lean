import K13Ports
import K13Chords
import Db666Verify.D2Boundary

/-!
# Reading the nine-stretch order in the two-arm disk

The cut follows the first arm towards the hub, then the second arm away
from it. Thus the first rank and bank both reverse. Collapse the omitted
arm to its germ in the hub rotation. This map need not be injective, but
preserves all the open-arc queries whose endpoints lie on the two arms.
-/

namespace Db666.K13

open Theta2610Encoder KSignedSum D2Incidence D2Corners

theorem spoke_ends (p : Bool) (i : Arm) :
    Ends theta2610SimpleGraph (spoke p i) (hub p) (tip p i) := by
  have eq := spoke_directed p i
  by_cases hp : outward p = true
  · simp only [D2Orientation.directed, hp, ↓reduceIte] at eq
    exact .inl eq
  · simp only [D2Orientation.directed, Bool.eq_false_iff.mpr hp, Bool.false_eq_true, ↓reduceIte] at eq
    exact .inr (congrArg Prod.swap eq)

theorem spoke_inj (p : Bool) : Function.Injective (spoke p) := by
  intro i j
  revert p i j
  decide

def twoCut (p : Bool) (i j : Arm) (ij : i < j) : Cut theta2610SimpleGraph where
  e1 := spoke p i
  e2 := spoke p j
  u := hub p
  v1 := tip p i
  v2 := tip p j
  distinct := fun eq => ij.ne (spoke_inj p eq)
  ends1 := spoke_ends p i
  ends2 := spoke_ends p j

/-- The tip germ agrees with the corner list for either orientation. -/
theorem tip_corner (p m : Bool) (i : Arm) :
    cornerListCW (D2ThetaRotation.rotation m (tip p i)) (spoke p i) = corner p i := by
  revert p m i
  decide

/-- The third arm is the entire upper or lower sector in the rotation
of the pole. This checks which sector it occupies in both claws. -/
theorem spoke_sectors (p : Bool) (i j k : Arm) (ij : i < j) (ki : k ≠ i) (kj : k ≠ j) :
    splitCornerU (D2ThetaRotation.rotation false (hub p)) (spoke p i) (spoke p j) =
      if i < k ∧ k < j then ([spoke p k],[]) else ([],[spoke p k]) := by
  revert p i j k
  decide

theorem spoke_top (p : Bool) (i j k : Arm) (ij : i < j) (ki : k ≠ i) (kj : k ≠ j) :
    spoke p k ∈ (splitCornerU (D2ThetaRotation.rotation false (hub p))
      (spoke p i) (spoke p j)).1 ↔ i < k ∧ k < j := by
  rw [spoke_sectors p i j k ij ki kj]
  split <;> simp_all

def Mark.first : Mark → D2Intervals.Port 18
  | .bank n b => ⟨some (!b), n.rev.castLE (by decide)⟩
  | .corner => ⟨none, 0⟩

def Mark.second : Mark → D2Intervals.Port 18
  | .bank n b => ⟨some b, n.castLE (by decide)⟩
  | .corner => ⟨none, 0⟩

theorem Mark.first_order (a b : Mark) :
    (D2Intervals.position .e1 a.first).val < (D2Intervals.position .e1 b.first).val ↔
      a.index.val < b.index.val := by
  rcases a with ⟨i,_ | _⟩ | _ <;> rcases b with ⟨j,_ | _⟩ | _ <;>
    simp only [first,index,D2Intervals.position,Fin.val_castLE,Fin.val_rev,Bool.not_false,
      Bool.not_true,Fin.val_zero] <;> omega

theorem Mark.second_order (a b : Mark) :
    (D2Intervals.position .e2 a.second).val < (D2Intervals.position .e2 b.second).val ↔
      a.index.val < b.index.val := by
  rcases a with ⟨i,_ | _⟩ | _ <;> rcases b with ⟨j,_ | _⟩ | _ <;>
    simp only [second,index,D2Intervals.position,Fin.val_castLE,Fin.val_zero] <;> omega

def hubPosition (i j k : Arm) : Fin 144 := if i < k ∧ k < j then ⟨54, by decide⟩ else ⟨126, by decide⟩

def project (i j : Arm) (q : Spot) : Fin 144 :=
  if q.k = i then D2Intervals.position .e1 q.mark.first
  else if q.k = j then D2Intervals.position .e2 q.mark.second
  else hubPosition i j q.k

variable {x y q : Spot}

theorem inArc_first (lt : x.k < y.k) (arm : q.k = x.k) :
    inArc x y q = D2Intervals.inArc x.mark.first y.mark.second .e1 q.mark.first := by
  rw [inArc_eq _ _ _ lt, D2Intervals.inArc_eq_ordered]
  apply decide_eq_decide.mpr
  rw [and_iff_left (Spot.arm_lt (s := q) (t := y) (arm.symm ▸ lt)), Spot.same_arm arm.symm]
  exact (Mark.first_order _ _).symm

theorem inArc_second (lt : x.k < y.k) (arm : q.k = y.k) :
    inArc x y q = D2Intervals.inArc x.mark.first y.mark.second .e2 q.mark.second := by
  rw [inArc_eq _ _ _ lt, D2Intervals.inArc_eq_ordered]
  apply decide_eq_decide.mpr
  rw [and_iff_right (Spot.arm_lt (s := x) (t := q) (arm.symm ▸ lt)), Spot.same_arm arm]
  exact (Mark.second_order _ _).symm

theorem inArc_third (lt : x.k < y.k) (left : q.k ≠ x.k) (right : q.k ≠ y.k) :
    inArc x y q = decide (x.k < q.k ∧ q.k < y.k) := by
  rw [inArc_eq _ _ _ lt]
  apply decide_eq_decide.mpr
  exact ⟨fun h => ⟨(Fin.lt_or_lt_of_ne left).resolve_left
    (fun a => (Spot.arm_lt (s := q) (t := x) a).not_ge h.1.le),
    (Fin.lt_or_lt_of_ne right).resolve_right
      (fun a => (Spot.arm_lt (s := y) (t := q) a).not_ge h.2.le)⟩,
    fun h => ⟨Spot.arm_lt h.1,Spot.arm_lt h.2⟩⟩

theorem inArc_hub (a b : D2Intervals.Port 18) (i j k : Arm) :
    cwStrictBetween 144 (D2Intervals.position .e1 a).val (hubPosition i j k).val
      (D2Intervals.position .e2 b).val = decide (i < k ∧ k < j) := by
  rw [KPortOrder.cwStrictBetween_of_lt _ _ _ (D2Intervals.first_before_second a b)]
  apply decide_eq_decide.mpr
  by_cases inside : i < k ∧ k < j <;>
    rcases a with ⟨_|(_|_),u⟩ <;> rcases b with ⟨_|(_|_),v⟩ <;>
    simp only [D2Intervals.position, hubPosition, inside, and_self, ↓reduceIte, iff_true, iff_false] <;> omega

theorem inArc_project (x y q : Spot) (lt : x.k < y.k) :
    inArc x y q =
    cwStrictBetween 144 (project x.k y.k x).val (project x.k y.k q).val
      (project x.k y.k y).val := by
  have start : project x.k y.k x = D2Intervals.position .e1 x.mark.first := by simp [project]
  have stop : project x.k y.k y = D2Intervals.position .e2 y.mark.second := by
    simp [project,lt.ne']
  rw [start,stop,project]
  split
  · exact inArc_first lt (by assumption)
  · split
    · exact inArc_second lt (by assumption)
    · rw [inArc_hub]
      exact inArc_third lt (by assumption) (by assumption)

theorem arc_project {p : Bool} {c : Chord} {z : Port} {a : Assign} {pat : Pattern} {s : Sides}
    (keep : Agrees 1939 (primaryAssign pat) a) (lt : c.x.k < c.y.k)
    (hx : c.x.Valid p) (hy : c.y.Valid p) (hz : z.Valid p)
    (xz : c.x.spot p pat a s ≠ z.spot p pat a s) (zy : z.spot p pat a s ≠ c.y.spot p pat a s) :
    let atPort := fun w : Port => (project c.x.k c.y.k (w.spot p pat a s)).val
    (arc p c z).eval a s = cwStrictBetween 144 (atPort c.x) (atPort z) (atPort c.y) :=
  (arc_eval keep lt hx hy hz xz zy).trans (inArc_project _ _ _ lt)

end Db666.K13

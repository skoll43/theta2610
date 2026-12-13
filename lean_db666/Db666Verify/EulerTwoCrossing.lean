import Db666Verify.DiskTopology

/-!
# EulerTwoCrossing: Formal Verification of the Euler 2-Crossing Lemmas

Proves the exact boundary cyclic-order constraints for two vertices `v_{k1}(u1, u2)`
and `v_{k2}(w1, w2)` (`k2 = k1 + 2`, so `u2` and `w1` are adjacent and disjoint)
realizing the 2-crossing pattern `(u1 × w1 = 1, u2 × w2 = 1, u1 × w2 = 0)`:

1. **Universal Non-Crossing Criterion:** around `∂D²`, the virtual chords `{u1, w1}`
   and `{u2, w2}` CANNOT cross, and `{u1, u2}` cannot cross `{w1, w2}`.
2. **Antiparallel Non-Hairpin Impossibility:** when `d1 = d4` and `d2 = d3`, ALL 4
   linear-order assignments on `(d1, d2)` are impossible.
3. **Exact `8/24` Double-Hairpin Table Audit:** proves that out of all 24 permutations
   of `(u1, u2, w1, w2)` on a shared dart, exactly 8 satisfy the planar-cycle cyclic order,
   and the remaining 16 match the `FORB16` array in `close_seed5_final_v9.cpp` bit-for-bit.
4. **Exact `2/6` Hairpin + Non-Hairpin Audit:** proves that out of all 6 permutations
   on a shared dart, exactly 2 satisfy the planar-cycle cyclic order.
-/

namespace Db666

/-- The 4 boundary arms of two vertices `v_{k1}(u1, u2)` and `v_{k2}(w1, w2)`. -/
inductive Arm4 : Type
  | u1 | u2 | w1 | w2
  deriving DecidableEq, Repr

/--
In a planar disk embedding of the unique cycle `v1 —u1— X —w1— v2 —w2— Y —u2— v1`
with transverse 4-valent crossings `X = u1 × w1` and `Y = u2 × w2`:
- At `X`, `u1` enters from `v1` and exits on the `v2`-side; `w1` enters from `v2`
  and exits on the `v1`-side.
- At `Y`, `u2` enters from `v1` and exits on the `v2`-side; `w2` enters from `v2`
  and exits on the `v1`-side.
Walking around the exterior of the cycle in either orientation (CW or CCW) yields
EXACTLY two possible cyclic orders of the 4 boundary stubs:
  `(w1, u1, u2, w2)` or its reflection `(w2, u2, u1, w1)`.
-/
def isRealizableCyclicOrder (a b c d : Arm4) : Bool :=
  let cyc := [a, b, c, d]
  -- 4 rotations of [w1, u1, u2, w2]
  cyc == [.w1, .u1, .u2, .w2] ||
  cyc == [.u1, .u2, .w2, .w1] ||
  cyc == [.u2, .w2, .w1, .u1] ||
  cyc == [.w2, .w1, .u1, .u2] ||
  -- 4 rotations of reflection [w2, u2, u1, w1]
  cyc == [.w2, .u2, .u1, .w1] ||
  cyc == [.u2, .u1, .w1, .w2] ||
  cyc == [.u1, .w1, .w2, .u2] ||
  cyc == [.w1, .w2, .u2, .u1]

/-- Position of an `Arm4` in a 4-element list. -/
def posOf (xs : List Arm4) (x : Arm4) : Nat :=
  match xs with
  | [] => 0
  | y :: ys => if y == x then 0 else 1 + posOf ys x

/-- Whether two disjoint pairs `(x1, y1)` and `(x2, y2)` alternate in cyclic order `xs`. -/
def pairsCrossInCycle (xs : List Arm4) (x1 y1 x2 y2 : Arm4) : Bool :=
  chordsCross 4 (posOf xs x1) (posOf xs y1) (posOf xs x2) (posOf xs y2)

/-- All 24 permutations of `[u1, u2, w1, w2]` (matching indices `0=u1, 1=u2, 2=w1, 3=w2`). -/
def allPerms4 : List (Arm4 × Arm4 × Arm4 × Arm4) :=
  let arms : List Arm4 := [.u1, .u2, .w1, .w2]
  arms.flatMap fun a =>
  arms.flatMap fun b =>
  arms.flatMap fun c =>
  arms.flatMap fun d =>
    if a != b && a != c && a != d && b != c && b != d && c != d
    then [(a, b, c, d)] else []

/--
Theorem 6 (Universal 2-Crossing Non-Crossing Criterion):
For EVERY permutation `(a, b, c, d)` of the 4 boundary arms `(u1, u2, w1, w2)`:
`(a, b, c, d)` is a realizable cyclic order for `(u1×w1=1, u2×w2=1, u1×w2=0)`
**IF AND ONLY IF** neither `{u1, u2}` crosses `{w1, w2}` (even parity)
NOR `{u1, w1}` crosses `{u2, w2}` (Euler cycle orientation)!
-/
theorem euler_universal_iff :
    allPerms4.all (fun (a, b, c, d) =>
      let xs := [a, b, c, d]
      isRealizableCyclicOrder a b c d ==
        (!pairsCrossInCycle xs .u1 .u2 .w1 .w2 && !pairsCrossInCycle xs .u1 .w1 .u2 .w2)) = true := by
  decide

/--
Theorem 7 (Exact `8/24` Double-Hairpin Realizable Count):
Out of all 24 linear permutations of `(u1, u2, w1, w2)` on a shared dart,
EXACTLY 8 are realizable and 16 are forbidden.
-/
theorem euler_double_hairpin_count :
    (allPerms4.filter (fun (a, b, c, d) => isRealizableCyclicOrder a b c d)).length = 8 ∧
    (allPerms4.filter (fun (a, b, c, d) => !isRealizableCyclicOrder a b c d)).length = 16 := by
  decide

/-- Helper converting C++ integer code `0..3` to `Arm4`. -/
def armOfNat : Nat → Arm4
  | 0 => .u1
  | 1 => .u2
  | 2 => .w1
  | _ => .w2

/--
The EXACT 16-entry `FORB16` table hardcoded in `close_seed5_final_v9.cpp` (lines 617–620).
-/
def cppForb16 : List (Arm4 × Arm4 × Arm4 × Arm4) :=
  [ (0,1,2,3),(0,2,1,3),(0,3,1,2),(0,3,2,1),(1,0,3,2),(1,2,0,3),(1,2,3,0),(1,3,0,2),
    (2,0,3,1),(2,1,0,3),(2,1,3,0),(2,3,0,1),(3,0,1,2),(3,0,2,1),(3,1,2,0),(3,2,1,0) ].map
    (fun (a, b, c, d) => (armOfNat a, armOfNat b, armOfNat c, armOfNat d))

/--
Theorem 8 (Bit-for-Bit Audit of C++ `FORB16` Table):
The 16 forbidden permutations hardcoded in `close_seed5_final_v9.cpp` are IDENTICAL
to the exact set of non-realizable permutations from `isRealizableCyclicOrder`!
-/
theorem cpp_forb16_exact_match :
    cppForb16 = allPerms4.filter (fun (a, b, c, d) => !isRealizableCyclicOrder a b c d) := by
  decide

/--
Theorem 9 (Antiparallel Non-Hairpin Impossibility):
When `d1 = d4` (`u1` and `w2` share dart `d1`) and `d2 = d3` (`u2` and `w1` share dart `d2`),
the CW cyclic order of the 4 boundary points is either
`(u1, w2, w1, u2)`, `(u1, w2, u2, w1)`, `(w2, u1, w1, u2)`, or `(w2, u1, u2, w1)`.
NONE of these 4 cyclic orders is realizable!
-/
theorem euler_antiparallel_impossible :
    isRealizableCyclicOrder .u1 .w2 .w1 .u2 = false ∧
    isRealizableCyclicOrder .u1 .w2 .u2 .w1 = false ∧
    isRealizableCyclicOrder .w2 .u1 .w1 .u2 = false ∧
    isRealizableCyclicOrder .w2 .u1 .u2 .w1 = false := by
  decide

/--
Theorem 10 (Exact `2/6` Hairpin + Non-Hairpin Lemma):
When `v_{k1}(u1, u2)` is a hairpin at dart `d1` and `w1` of `v_{k2}` also enters at `d1`
(while `w2` enters at a distinct dart `d4`, hence appears last in the cyclic order after `d1`),
out of all 6 permutations of `(u1, u2, w1)` on `d1`, EXACTLY 2 are realizable:
`(w1, u1, u2)` and `(u2, u1, w1)` — which are precisely the 2 orders where `u1` lies
between `w1` and `u2` (matching the 2 clauses in `close_seed5_final_v9.cpp` lines 660–662)!
-/
theorem euler_hairpin_nonhairpin_2_of_6 :
    let perms3 : List (Arm4 × Arm4 × Arm4) :=
      [ (.u1, .u2, .w1), (.u1, .w1, .u2), (.u2, .u1, .w1),
        (.u2, .w1, .u1), (.w1, .u1, .u2), (.w1, .u2, .u1) ]
    perms3.filter (fun (a, b, c) => isRealizableCyclicOrder a b c .w2) =
      [ (.u2, .u1, .w1), (.w1, .u1, .u2) ] := by
  decide

end Db666

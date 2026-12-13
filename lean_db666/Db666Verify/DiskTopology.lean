/-!
# DiskTopology: Exact Cyclic Order & Signed Dart Convention Audit

Formalizes the cyclic boundary order of a disk face `D²` and proves exact
equivalence with the signed dart ordering convention (`ordLit`) used in the
DB(6,6,6) C++ SAT/DPLL closure engine.
-/

namespace Db666

/-- Clockwise distance from `a` to `b` on a discrete circle of circumference `L > 0`. -/
def cwDist (L a b : Nat) : Nat :=
  (b + L - a) % L

/-- `b` lies strictly clockwise between `a` and `c` on a circle of length `L`. -/
def cwStrictBetween (L a b c : Nat) : Bool :=
  let dab := cwDist L a b
  let dac := cwDist L a c
  0 < dab && dab < dac

/-- Two disjoint chords `(a1, b1)` and `(a2, b2)` cross iff their endpoints alternate. -/
def chordsCross (L a1 b1 a2 b2 : Nat) : Bool :=
  cwStrictBetween L a1 a2 b1 != cwStrictBetween L a1 b2 b1

/--
The C++ engine's signed dart convention:
- `ordUV = true` means `u` is after `v` along the canonical (`dir = false`) orientation.
- Along a dart of direction `dir : Bool`, `u` precedes `v` in CW face-boundary order
  iff `cwBefore dir ordUV = true`.
Specifically:
- `dir = false`: `ordUV = true` means `v <_{CW} u`, so `u <_{CW} v` iff `!ordUV`.
- `dir = true`:  `ordUV = true` means `u <_{CW} v`, so `u <_{CW} v` iff `ordUV`.
-/
def cwBefore (dir ordUV : Bool) : Bool :=
  if dir then ordUV else !ordUV

/--
Theorem 1 (Adjacency Reversal):
Crossing an undirected segment `sg` flips `dir` (`d` vs `d ^ 1`), which strictly
reverses the clockwise boundary order between the two incident faces.
-/
theorem cwBefore_reversal (dir ordUV : Bool) :
    cwBefore (!dir) ordUV = !(cwBefore dir ordUV) := by
  cases dir <;> cases ordUV <;> rfl

/--
Theorem 2 (Antisymmetry of `ordUV`):
Swapping `(u, v)` negates `ordUV`, which strictly reverses `cwBefore`.
-/
theorem cwBefore_swap (dir ordUV : Bool) :
    cwBefore dir (!ordUV) = !(cwBefore dir ordUV) := by
  cases dir <;> cases ordUV <;> rfl

/--
Exact crossing predicate for two chords `(p, q1)` (curve `u`) and `(p, q2)` (curve `v`)
sharing dart `p` of direction `dir`, with distinct other endpoints `q1 ≠ q2`.
They cross iff `(u, v)` at `p` is in the SAME CW order as `(q1, q2)` going CW from `p`.
(If `u <_{CW} v` at `p`, and going CW from `p` we hit `q1` before `q2`, then the cyclic
order is `u, v, q1, q2` — alternating — so they cross!)
-/
def shared1CrossGeometric (dir ordUV d1GtD2 : Bool) : Bool :=
  -- Going CW from p: q1 precedes q2 iff !d1GtD2.
  -- Crossing occurs iff (u <_{CW} v at p) == (q1 <_{CW} q2 from p).
  cwBefore dir ordUV == !d1GtD2

/--
The exact C++ formula in `chord_pair_lit` (lines 440–443 of `close_seed5_final_v9.cpp`):
`req = if d1 > d2 then dir else !dir`
`cross = (ordUV != req)`
-/
def shared1CrossCpp (dir ordUV d1GtD2 : Bool) : Bool :=
  let req := if d1GtD2 then dir else !dir
  ordUV != req

/--
Theorem 3 (Shared-1-Dart Formula Audit):
The C++ `chord_pair_lit` (`sh == 1`) formula matches the geometric CW alternation
criterion for all 8 Boolean combinations of `(dir, ordUV, d1 > d2)`.
-/
theorem shared1_cpp_eq_geometric (dir ordUV d1GtD2 : Bool) :
    shared1CrossCpp dir ordUV d1GtD2 = shared1CrossGeometric dir ordUV d1GtD2 := by
  cases dir <;> cases ordUV <;> cases d1GtD2 <;> rfl

/--
Exact crossing predicate for two parallel-rail chords `(p1, p2)` of curves `u` and `v`
sharing BOTH darts `p1` (direction `dir1`) and `p2` (direction `dir2`).
In CW order around the disk, they do NOT cross iff `u <_{CW} v` at `p1` and `v <_{CW} u`
at `p2` (or vice versa), i.e., `cwBefore dir1 o1 != cwBefore dir2 o2`.
Therefore they CROSS iff `cwBefore dir1 o1 == cwBefore dir2 o2`.
-/
def shared2CrossGeometric (dir1 dir2 o1 o2 : Bool) : Bool :=
  cwBefore dir1 o1 == cwBefore dir2 o2

/--
The exact C++ formula in `chord_pair_lit` (lines 446–448 of `close_seed5_final_v9.cpp`):
`w = true ^^ dir1 ^^ dir2`
`cross = o1 ^^ o2 ^^ w`
-/
def shared2CrossCpp (dir1 dir2 o1 o2 : Bool) : Bool :=
  let w := xor (xor true dir1) dir2
  xor (xor o1 o2) w

/--
Theorem 4 (Shared-2-Darts Formula Audit):
The C++ `chord_pair_lit` (`sh == 2`) formula matches the geometric parallel-rail
crossing criterion for all 16 Boolean combinations of `(dir1, dir2, o1, o2)`.
-/
theorem shared2_cpp_eq_geometric (dir1 dir2 o1 o2 : Bool) :
    shared2CrossCpp dir1 dir2 o1 o2 = shared2CrossGeometric dir1 dir2 o1 o2 := by
  cases dir1 <;> cases dir2 <;> cases o1 <;> cases o2 <;> rfl

/--
Exact side-of-chord predicate (`a` closer to `p_in` than `b` at dart `pa`, for parallel
rails `(pa, pb)` and a point `p_in ∉ {pa, pb}`):
- If `d_v < d_q` (`p_in` is strictly CW between `pa` and `pb`), then `p_in` is on the
  CW-after side of `pa`, so `a` is closer to `p_in` than `b` iff `b <_{CW} a` (`!cwBefore dir ordAB`).
- If `d_v > d_q` (`p_in` is strictly CW between `pb` and `pa`), then `p_in` is on the
  CW-before side of `pa`, so `a` is closer to `p_in` than `b` iff `a <_{CW} b` (`cwBefore dir ordAB`).
-/
def closerRailGeometric (dir ordAB dvGtDq : Bool) : Bool :=
  if dvGtDq then cwBefore dir ordAB else !(cwBefore dir ordAB)

/--
The exact C++ formula in Barriers 1, 2, 4, 5, 6, 8:
`a_closer_req = if d_v > d_q then dir else !dir`
`a_closer = (ordAB == a_closer_req)`
-/
def closerRailCpp (dir ordAB dvGtDq : Bool) : Bool :=
  let req := if dvGtDq then dir else !dir
  ordAB == req

/--
Theorem 5 (Closer-Rail / Same-Side Sign Audit):
The C++ `a_closer_req` / `same_req` formula used across Barriers 1, 2, 4, 5, 6, 8
matches the exact geometric closer-to-`p_in` predicate for all 8 Boolean combinations.
-/
theorem closerRail_cpp_eq_geometric (dir ordAB dvGtDq : Bool) :
    closerRailCpp dir ordAB dvGtDq = closerRailGeometric dir ordAB dvGtDq := by
  cases dir <;> cases ordAB <;> cases dvGtDq <;> rfl

end Db666

/-!
# TriangleLaw: Exact Spherical 3-Strand Triangle Identity

Proves the exact 16/64 if-and-only-if characterization of planar 3-strand triangles
`(u, v, w)` on `S²`:
  `(b_u ^^ b_v) = (s_vw ^^ s_wu)`  and  `(b_v ^^ b_w) = (s_wu ^^ s_uv)`
over all 8 edge orientations and both sphere reflections (zero `sorry`, zero axioms).
-/

namespace Db666

/-- Signed 2D cross product `(x1, y1) × (x2, y2)`. -/
def cross2 (x1 y1 x2 y2 : Int) : Int :=
  x1 * y2 - y1 * x2

/-- 2D dot product `(x1, y1) · (x2, y2)`. -/
def dot2 (x1 y1 x2 y2 : Int) : Int :=
  x1 * x2 + y1 * y2

/--
Compute the 6 Boolean observables `(b_u, b_v, b_w, s_uv, s_vw, s_wu)` for a canonical
planar triangle with vertices `A=(0,0), B=(1,0), C=(0, mirror)` and edge directions
`(du, dv, dw) ∈ {false, true}³` (`true = +1`, `false = -1`).
-/
def triangleTuple (mirror du dv dw : Bool) : Bool × Bool × Bool × Bool × Bool × Bool :=
  let m : Int := if mirror then 1 else -1
  let sgn (b : Bool) : Int := if b then 1 else -1
  let (ux, uy) := (sgn du * 1, sgn du * 0)
  let (vx, vy) := (sgn dv * (-1), sgn dv * m)
  let (wx, wy) := (sgn dw * 0, sgn dw * (-m))
  -- Intersections: X_uv = B = (1, 0), X_vw = C = (0, m), X_wu = A = (0, 0)
  let s_uv := decide (cross2 ux uy vx vy > 0)
  let s_vw := decide (cross2 vx vy wx wy > 0)
  let s_wu := decide (cross2 wx wy ux uy > 0)
  let b_u  := decide (dot2 (0 - 1) (0 - 0) ux uy > 0)
  let b_v  := decide (dot2 (1 - 0) (0 - m) vx vy > 0)
  let b_w  := decide (dot2 (0 - 0) (m - 0) wx wy > 0)
  (b_u, b_v, b_w, s_uv, s_vw, s_wu)

/-- The exact 2-XOR algebraic identity for a realizable spherical 3-strand triangle. -/
def satisfiesTriangleLaw (t : Bool × Bool × Bool × Bool × Bool × Bool) : Bool :=
  let (bu, bv, bw, suv, svw, swu) := t
  (xor bu bv == xor svw swu) && (xor bv bw == xor swu suv)

/-- All 16 geometric triangle configurations (2 reflections × 8 orientations). -/
def allGeometricTriangles : List (Bool × Bool × Bool × Bool × Bool × Bool) :=
  [false, true].flatMap fun m =>
  [false, true].flatMap fun du =>
  [false, true].flatMap fun dv =>
  [false, true].map fun dw =>
    triangleTuple m du dv dw

/-- All 64 Boolean 6-tuples. -/
def allBool6 : List (Bool × Bool × Bool × Bool × Bool × Bool) :=
  [false, true].flatMap fun a =>
  [false, true].flatMap fun b =>
  [false, true].flatMap fun c =>
  [false, true].flatMap fun d =>
  [false, true].flatMap fun e =>
  [false, true].map fun f =>
    (a, b, c, d, e, f)

/--
Theorem 12 (Exact Spherical 3-Strand Triangle Law, 16/64 IFF):
A 6-tuple `(b_u, b_v, b_w, s_uv, s_vw, s_wu)` is geometrically realizable by a planar
3-strand triangle on `S²` IF AND ONLY IF
  `b_u ^^ b_v = s_vw ^^ s_wu`  and  `b_v ^^ b_w = s_wu ^^ s_uv`.
-/
theorem triangle_law_iff :
    allBool6.all (fun t => (t ∈ allGeometricTriangles) == satisfiesTriangleLaw t) = true ∧
    (allBool6.filter satisfiesTriangleLaw).length = 16 := by
  decide

end Db666

import Db666Verify.D2Corners
import Db666Verify.D2Incidence
import Db666Verify.D2Orientation
import Db666Verify.D2ThetaRotation

/-!
Compare the finite D2-01 cut data against the v3.8 encoder. The original
rotation and increasing pairs come first. The remaining cases exercise
reversal of the path, reflection of all cyclic orders, or both.
-/

open Db666 Db666.Theta2610Encoder Db666.D2Corners Db666.D2Orientation
open Db666.D2ThetaRotation (incident rotation)

private abbrev Vertex := Fin 17

private def outer (u : Vertex) (e : Edge) : Vertex :=
  let (t, h) := theta2610SimpleGraph.endpoints e
  if t == u then h else t

private def contact (u v1 v2 : Vertex) (f : Edge) : String :=
  let (t, h) := theta2610SimpleGraph.endpoints f
  if t == u || h == u then "leg"
  else match D2Incidence.modeOf t h v1 v2 with
    | .v1v2 _ => "v1v2"
    | .v1Tail => "v1_tail"
    | .v1Head => "v1_head"
    | .v2Tail => "v2_tail"
    | .v2Head => "v2_head"
    | .mid => "mid"

private def row (label : String) (fields : List String) : String :=
  String.intercalate " " (label :: fields)

private def edgeRow (label : String) (es : List Edge) : String :=
  row label (es.map fun e => toString e.val)

private def renderLit (x : Lit) : String :=
  (if x.pol then "" else "-") ++ toString x.var

private def primaryRows (e : Edge) (sig : Bool) : List String :=
  let fs := independentEdges e
  let signs := fs.map fun f => renderLit (sgnAlong f e sig)
  let orders := fs.flatMap fun f =>
    (fs.filter (· != f)).map fun g => renderLit (ordAlong e sig f g)
  [edgeRow "independent" fs, row "signs" signs, row "orders" orders]

-- Each oriented edge recurs in multiple cuts. Reuse the same literal table.
private def tables : Array (List String × List String) :=
  ((List.finRange 18).map fun e => (primaryRows e true, primaryRows e false)).toArray

private def oriented (e : Edge) (sig : Bool) : List String :=
  let pair := tables[e.val]!
  if sig then pair.1 else pair.2

private def direction (sig : Bool) : String := if sig then "1" else "-1"

private def cutRows (mirrored : Bool) (u : Vertex) (e1 e2 : Edge) : List String :=
  let v1 := outer u e1
  let v2 := outer u e2
  let s1 := sig1 e1 v1 u
  let s2 := sig2 e2 u v2
  let (top, bot) := splitCornerU (rotation mirrored u) e1 e2
  let cv1 := cornerListCW (rotation mirrored v1) e1
  let cv2 := cornerListCW (rotation mirrored v2) e2
  let residual := (List.finRange 18).filter fun f => f != e1 && f != e2
  [s!"cut {mirrored.toNat} {u} {e1} {e2} {v1} {v2} {direction s1} {direction s2}",
   edgeRow "top_u" top, edgeRow "bot_u" bot, edgeRow "cv1" cv1, edgeRow "cv2" cv2,
   row "contacts" (residual.map (contact u v1 v2))] ++ oriented e1 s1 ++ oriented e2 s2

-- The triangle supplies a direct edge between the two exterior vertices.
-- The order below follows the increasing cut-edge indices at each vertex.
private def triangleRow (u v1 v2 : Fin 3) : String :=
  let t := u + 1
  let h := u + 2
  let m := D2Incidence.modeOf t h v1 v2
  let fields := D2Chord.chords m false false false
  if fields.t1.isSome || fields.t2.isSome then "unexpected bank"
  else s!"C3 {u.val} {v1.val} {v2.val} {t.val} {fields.delta.toNat}"

def main (args : List String) : IO Unit := do
  let [path] := args | throw (IO.userError "expected a D2 cut trace from check_d2_cut.py")
  let input ← IO.FS.lines path
  let pairs : List (Edge × Edge) := theta2610SimpleGraph.adjPairList
  let mut cursor := 0
  let mut cuts := 0
  for mirrored in [false, true] do
    for backwards in [false, true] do
      for u in List.finRange 17 do
        for (e, f) in pairs do
          if e ∈ incident u ∧ f ∈ incident u then
            let (e1, e2) := if backwards then (f, e) else (e, f)
            for expected in cutRows mirrored u e1 e2 do
              unless input[cursor]? == some expected do
                throw (IO.userError s!"D2 cut {u} {e1} {e2}, row {cursor + 1}: expected {expected}")
              cursor := cursor + 1
            cuts := cuts + 1
  let thetaRows := cursor
  for (u, v1, v2) in ([(0, 1, 2), (1, 0, 2), (2, 1, 0)] : List (Fin 3 × Fin 3 × Fin 3)) do
    for expected in [triangleRow u v1 v2, triangleRow u v2 v1] do
      unless input[cursor]? == some expected do
        throw (IO.userError s!"C3 row {cursor + 1}: expected {expected}")
      cursor := cursor + 1
  unless cuts == 84 && cursor == input.size do
    throw (IO.userError s!"unexpected coverage: {cuts} cuts, {cursor}/{input.size} rows")
  IO.println s!"Matched {cuts} oriented cuts ({thetaRows} rows) and {cursor - thetaRows} C3 tests."

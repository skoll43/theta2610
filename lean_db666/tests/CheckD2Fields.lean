import Db666Verify.D2ThetaRotation
import Db666Verify.D2Orientation

/-!
Run with `lake env lean --run tests/CheckD2Fields.lean /tmp/d2-fields.txt`
after running check_d2_fields.py. Reconstruct only the chord-building
phase. In particular each middle chord has two independent fresh bits.
For every local assignment, check that the emitted clauses hold iff the
actual fields agree with D2Chord.chords, including the negated output.
-/

open Db666 Db666.Theta2610Encoder Db666.D2Orientation Db666.D2Chord
open Db666.D2ThetaRotation (incident rotation)

private def modeName : Mode → String
  | .v1v2 _ => "v1v2"
  | .v1Tail => "v1_tail"
  | .v1Head => "v1_head"
  | .v2Tail => "v2_tail"
  | .v2Head => "v2_head"
  | .mid => "mid"

private def render (l : Lit) : String :=
  (if l.pol then "" else "-") ++ toString l.var

private def optionalLiteral (s : String) : Except String (Option Lit) := do
  if s == "-" then return none
  let some n := s.toInt? | throw s!"invalid literal {s}"
  if n == 0 then throw "zero literal"
  return some ⟨n.natAbs, n > 0⟩

private structure Chord where
  edge : Nat
  mode : Mode
  s1 : Option Lit
  s2 : Option Lit
  ord : Option Lit

private def Chord.check (c : Chord) (first : Nat) (row : List String) :
    Except String Nat := do
  let "chord" :: f :: m :: k1 :: k2 :: t1 :: t2 :: delta :: a :: b :: o :: gates := row
    | throw "missing chord fields"
  unless f == toString c.edge && m == modeName c.mode do
    throw s!"expected edge {c.edge} in mode {modeName c.mode}"
  let shape := chords c.mode false false false
  unless k1 == (if shape.t1.isSome then "e1" else "v1") &&
      k2 == (if shape.t2.isSome then "e2" else "v2") do throw "wrong endpoint kinds"
  let args := [c.s1, c.s2, c.ord]
  unless [a,b,o] == args.map (fun l => (l.map render).getD "-") do
    throw "wrong sign or order calls"
  let x ← optionalLiteral t1
  let y ← optionalLiteral t2
  let mid := decide (c.mode = .mid)
  let z1 : Lit := ⟨first, true⟩
  let z2 : Lit := ⟨first + 1, true⟩
  -- Check variable identity separately. Test polarities semantically below.
  unless x.map Lit.var == (if mid then some first else c.s1.map Lit.var) &&
      y.map Lit.var == (if mid then some (first + 1) else c.s2.map Lit.var) do
    throw "wrong bank variables or missing corner"
  let direction : KSignedSum.Bit ← match c.ord, delta with
    | none, "F" => pure (.const false)
    | none, "T" => pure (.const true)
    | some l, s => do
      unless s == render l do throw "wrong delta literal"
      pure (.lit l)
    | _, _ => throw "expected a constant delta"
  let mut cnf : CNF := []
  let mut ids := (args.filterMap id).map Lit.var
  if mid then
    let (some s1, some s2, some ord) := (c.s1, c.s2, c.ord)
      | throw "missing primary inputs"
    let g1 := tseitinXor2 ord s1 z1
    let g2 := tseitinXor2 ord s2 z2
    let expected := [ord,s1,z1] ++ g1.flatten ++ [ord,s2,z2] ++ g2.flatten
    unless gates == expected.map render do throw "wrong XOR operands, outputs or clauses"
    cnf := g1 ++ g2
    ids := ids ++ [first, first + 1]
  else
    unless gates.isEmpty do throw "spurious XOR"
  unless ids.eraseDups == ids do throw "aliased variables"
  let count := 2 ^ ids.length
  for bits in [:count] do
    let fn : Assign := fun v => bits.testBit (ids.findIdx (· == v))
    let read := fun l : Option Lit => (l.map (Lit.eval fn)).getD false
    let expected := chords c.mode (read c.s1) (read c.s2) (read c.ord)
    let actual := Fields.mk (x.map (Lit.eval fn)) (y.map (Lit.eval fn)) (direction.eval fn)
    unless cnf.eval fn == decide (actual = expected) do
      throw s!"truth table mismatch for assignment {bits} on {ids}"
  return count

private inductive Contact where
  | leg (f : Edge) (bank : String)
  | chord (c : Chord)

private def outer (u : Fin 17) (e : Edge) : Fin 17 :=
  let (t, h) := theta2610SimpleGraph.endpoints e
  if t == u then h else t

private def theta (mirrored : Bool) (u : Fin 17) (e1 e2 : Edge) : String × List Contact :=
  let v1 := outer u e1
  let v2 := outer u e2
  let (top, _) : List Edge × List Edge := D2Corners.splitCornerU (rotation mirrored u) e1 e2
  let residual : List Edge := (List.finRange 18).filter fun f => f != e1 && f != e2
  let contacts := residual.map fun f =>
    let (t, h) := theta2610SimpleGraph.endpoints f
    if t == u || h == u then Contact.leg f (if top.contains f then "top" else "bot")
    else
      let s1 := if theta2610SimpleGraph.mustCross f e1 then
        some (sgnAlong f e1 (sig1 e1 v1 u)) else none
      let s2 := if theta2610SimpleGraph.mustCross f e2 then
        some (sgnAlong f e2 (sig2 e2 u v2)) else none
      let o := if s1.isSome && s2.isSome then some (orderLiteral f e1 e2) else none
      Contact.chord ⟨f.val, D2Incidence.modeOf t h v1 v2, s1, s2, o⟩
  (s!"cut theta {mirrored.toNat} {u} {e1} {e2} {v1} {v2}", contacts)

private def cuts : List (String × List Contact) := Id.run do
  let mut rows := []
  for mirrored in [false, true] do
    for backwards in [false, true] do
      for u in List.finRange 17 do
        for (e, f) in (theta2610SimpleGraph.adjPairList : List (Edge × Edge)) do
          if (incident u).contains e && (incident u).contains f then
            let (e1, e2) := if backwards then (f, e) else (e, f)
            rows := theta mirrored u e1 e2 :: rows
  -- In C3 the stored edge i goes from i to i+1 modulo three.
  for backwards in [false, true] do
    for u in List.finRange 3 do
      let (e, f) := (min u (u + 2), max u (u + 2))
      let (e1, e2) := if backwards then (f, e) else (e, f)
      let v1 := if u == e1 then u + 1 else e1
      let v2 := if u == e2 then u + 1 else e2
      let c : Chord := ⟨(u + 1).val, D2Incidence.modeOf (u+1) (u+2) v1 v2, none, none, none⟩
      rows := (s!"cut C3 0 {u} {e1} {e2} {v1} {v2}", [.chord c]) :: rows
  return rows.reverse

-- Negative controls on one accepted middle row, changing just the indicated fields.
private def negativeControls (c : Chord) (z : Nat) (r : List String) : IO Unit := do
  let swap := (r.set 5 r[6]!).set 6 r[5]!
  for (label, bad) in [("kind", r.set 3 "v1"), ("swap", swap), ("t2 sign", r.set 6 (toString (z+1))),
      ("missing sign", r.set 9 "-"), ("XOR argument", r.set 12 r[11]!),
      ("XOR clause", r.set 14 r[11]!), ("delta", r.set 7 "T")] do
    if (c.check z bad).isOk then throw (IO.userError s!"mutation accepted: {label}")

def main (args : List String) : IO Unit := do
  let [path] := args | throw (IO.userError "expected a trace from check_d2_fields.py")
  let input ← IO.FS.lines path
  let mut cursor := 0
  let mut tests := 0
  let mut mid := 0
  let mut count := 0
  for (header, contacts) in cuts do
    let row := (input[cursor]?.getD "").splitOn " "
    let some first := row.getLast?.bind String.toNat?
      | throw (IO.userError s!"row {cursor+1}: missing first ID")
    unless row.dropLast == header.splitOn " " &&
        (if count < 84 then first > 1938 else first == 1) do
      throw (IO.userError s!"row {cursor+1}: expected {header} and fresh ID")
    cursor := cursor + 1
    count := count + 1
    let mut z := first
    for contact in contacts do
      let line := input[cursor]?.getD ""
      cursor := cursor + 1
      match contact with
      | .leg f side =>
        unless line == s!"leg {f} {side}" do
          throw (IO.userError s!"row {cursor}: expected hub leg {f} on {side}")
      | .chord c =>
        let fields := line.splitOn " "
        match c.check z fields with
        | .error msg => throw (IO.userError s!"row {cursor} ({header}): {msg}")
        | .ok n => tests := tests + n
        if c.mode = .mid then
          if mid == 0 then negativeControls c z fields
          mid := mid + 1
          z := z + 2
  unless count == 90 && cursor == input.size && mid == 1128 && tests == 36486 do
    throw (IO.userError s!"coverage mismatch: {count} cuts, {cursor}/{input.size} rows, {tests} assignments")
  IO.println s!"Matched {count} cuts, {mid * 2} XORs and {tests} assignments. Rejected 7 mutations."

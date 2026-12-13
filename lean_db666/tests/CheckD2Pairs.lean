import D2PairFamily

/-!
Replay check_d2_pairs.py in emission order, including all chord definitions,
each pair's inputs and returned literals, and its exact DIMACS clauses.
The second pass exercises reflected rotations and reversed cuts separately.
-/

open Db666 Db666.D2Geometry

private def render (l : Lit) : String :=
  (if l.pol then "" else "-") ++ toString l.var

private def token : KSignedSum.Bit → String
  | .const b => if b then "T" else "F"
  | .lit l => render l

private def factor (x : Option Lit) : String := (x.map render).getD "T"

private def signals (out : PairOutput) : List String :=
  let ports := [token out.pair.port, token out.other]
  match out.pair.crossing with
  | none => ports
  | some c =>
    ports ++ [factor c.onChord, factor c.onOther, token c.factors.delta,
      token c.factors.orientation, render c.factors.crossing, factor c.term.act, render c.term.pos]

private def checkChunk (input : Array String) (cursor : Nat) (header : String)
    (cnf : CNF) : Except String Unit := do
  unless input[cursor]? == some header do throw s!"row {cursor+1}: expected {header}"
  let mut i := cursor + 1
  for clause in cnf do
    let line := String.intercalate " " (clause.map render ++ ["0"])
    unless input[i]? == some line do
      throw s!"row {i+1} under {header}: expected clause {line}"
    i := i + 1

private def flipToken (s : String) : String :=
  if s == "T" then "F" else if s == "F" then "T"
  else if s.startsWith "-" then (s.drop 1).toString else "-" ++ s

-- Change one input or one gate clause at a time in a small copy of an
-- accepted record. The final clause belongs to the signed sum.
private def controls (input : Array String) (cursor : Nat) (header : String)
    (out : PairOutput) : IO Nat := do
  let n := out.cnf.length
  let record := input.extract cursor (cursor + n + 1)
  let mut changes := [(n,0)]
  if out.pair.crossing.isSome then
    let sum := (out.pair.emit [] out.other).length
    let andRow := n - sum - 8 - 3 + 1  -- two four-clause XORs follow this AND
    changes := [(andRow,0), (andRow+3,0), (andRow+7,0)] ++ changes
    for col in [1,3,4,5,6,7,8,9,10,11,12,13,14,15] do
      changes := (0,col) :: changes
  for (i,j) in changes do
    let words := record[i]!.splitOn " "
    let changed := if i == 0 && j < 7 then toString (words[j]!.toNat! + 1) else flipToken words[j]!
    let bad := String.intercalate " " (words.set j changed)
    if (checkChunk (record.set! i bad) 0 header out.cnf).isOk then
      throw (IO.userError s!"accepted mutation at row {cursor+i+1}, column {j+1}")
  return changes.length

private def replay (input : Array String) (start : Nat) (mirror : Bool) : IO Nat := do
  let label := if mirror then "reverse" else "archived"
  let cuts := PairFamily.archivedCuts mirror
  let output := PairFamily.run mirror cuts 49771
  unless output.runs.length == cuts.length && output.cnf == output.runs.flatMap (·.cnf) do
    throw (IO.userError s!"{label}: inconsistent cut loop")
  let mut cursor := start
  let mut first := 49771
  let mut offset := 249455
  let mut fields := 0
  let mut dependent := 0
  let mut independent := 0
  let mut twoGates := 0
  let mut mutations := 0
  for cut in cuts, run in output.runs do
    let qs := ChordInput.forCut cut
    let next := first + ChordInput.usage qs
    let cnf := ChordInput.batchCNF qs first
    let header := s!"cut {label} {cut.u} {cut.e1} {cut.e2} {cut.v1} {cut.v2} {first} {offset} {next} {cnf.length}"
    if let .error msg := checkChunk input cursor header cnf then throw (IO.userError msg)
    fields := fields + cnf.length
    cursor := cursor + 1 + cnf.length
    offset := offset + cnf.length
    let jobs := PairCut.pairs cut first
    unless run.rows.length == jobs.length && run.cnf == cnf ++ run.rows.flatMap (·.cnf) do
      throw (IO.userError s!"cut starting at ID {first}: inconsistent pair loop")
    let mut current := next
    for j in jobs, out in run.rows do
      let size := out.cnf.length
      let marker := s!"pair {j.q.f} {j.d.f} {current} {offset} {out.state.next} {size}"
      let header := String.intercalate " " (marker :: signals out)
      if let .error msg := checkChunk input cursor header out.cnf then throw (IO.userError msg)
      match out.pair.crossing with
      | none =>
        if !mirror && dependent == 0 then
          mutations := mutations + (← controls input cursor header out)
        dependent := dependent + 1
      | some c =>
        if c.factors.gates.length == 2 then
          if !mirror && twoGates == 0 then
            mutations := mutations + (← controls input cursor header out)
          twoGates := twoGates + 1
        independent := independent + 1
      current := out.state.next
      offset := offset + size
      cursor := cursor + 1 + size
    unless current == run.state.next do throw (IO.userError "wrong final cursor")
    first := run.state.next
  unless cuts.length == 21 && output.next == first && first == 63593 &&
      output.cnf.length == 74686 && offset == 324141 && fields == 2256 &&
      dependent == 354 && independent == 2076 && twoGates == 1464 do
    throw (IO.userError s!"unexpected {label} coverage: {cuts.length} cuts, ID {first}, offset {offset}")
  IO.println s!"{label}: {cuts.length} cuts, {dependent} dependent and {independent} independent pairs."
  IO.println s!"Matched {offset-249455} clauses in order (including {fields} chord-definition clauses) and {first-49771} new IDs."
  if !mirror then
    unless mutations == 19 do throw (IO.userError "missing mutation controls")
    IO.println s!"Rejected {mutations} mutations."
  return cursor

def main (args : List String) : IO Unit := do
  let [path] := args | throw (IO.userError "expected a trace from check_d2_pairs.py")
  let input ← IO.FS.lines path
  let cursor ← replay input 0 false
  let stop ← replay input cursor true
  unless stop == input.size do throw (IO.userError "unexpected trailing rows")

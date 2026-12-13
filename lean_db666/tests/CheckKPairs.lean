import KFamily

/-!
Replay the K family on Θ(2,6,10), including both in_arc calls and the
per-cut K1 prefix. Inspect each signed term independently of its consumers.
Only the first orientation belongs to the archived DIMACS file.
-/

open Db666 Db666.KCompare Db666.KIntersection Db666.KSignedSum
open Db666.D2Pair (Crossing)

private def render (l : Lit) : String :=
  (if l.pol then "" else "-") ++ toString l.var

private def token : Bit → String
  | .const b => if b then "T" else "F"
  | .lit l => render l

private def eps : Bit → String
  | .const b => if b then "1" else "-1"
  | .lit _ => "unexpected variable orientation"

private def factor (m : Option Lit) : String := (m.map render).getD "T"

private def termRow (p : PairInput) (s : Slot) (c : Crossing) : String :=
  let left := (p.left s.1).1
  let right := (p.right s.2).1
  let f := c.factors
  let tag := s!"term {left} {right} {s.1.toNat} {s.2.toNat} {eps f.delta} {eps f.orientation}"
  let calls := s!"{factor c.onChord} {factor c.onOther} {render f.crossing}"
  let pair := s!"{factor c.term.act} {render c.term.pos}"
  let guards := (choices c.term).map fun (g,v) => s!"{v}:" ++ String.intercalate "," (g.map render)
  String.intercalate " " (tag :: calls :: pair :: guards)

private def dimacs (cl : Clause) : String :=
  String.intercalate " " (cl.map render ++ ["0"])

private def check (input : Array String) (cursor : Nat) (headers : List String)
    (cnf : CNF) : Except String Nat := do
  let mut i := cursor
  for line in headers do
    unless input[i]? == some line do throw s!"row {i+1}: expected {line}"
    i := i + 1
  for cl in cnf do
    unless input[i]? == some (dimacs cl) do throw s!"row {i+1}: expected clause {dimacs cl}"
    i := i + 1
  return i

-- Change the first job's labels, ID cursors, arc bits, orientation,
-- directed membership, activation, sign and guards. In this job row 5
-- starts the arc definitions, 19 the AND gate and 22 the grouped sum.
private def negatives (input : Array String) (cursor : Nat) (headers : List String)
    (cnf : CNF) : IO Unit := do
  let record := input.extract cursor (cursor + headers.length + cnf.length)
  let edits := [(0,1,"0"), (0,3,"7"), (0,7,"1941"), (0,8,"15299"), (0,9,"1944"),
                (0,10,"1943"), (0,11,"1955"), (0,12,"69"), (0,13,"-5"), (0,14,"-1942"),
                (0,15,"3"), (1,10,"1"), (2,8,"406"), (3,5,"1"), (3,11,"-32"),
                (4,3,"1"), (4,7,"-827"), (4,9,"44"), (4,10,"-1943"), (4,13,"0:-1943"),
                (5,0,"-1"), (19,0,"1943"), (22,0,"-15"), (record.size - 1,0,"-1")]
  for (i,j,word) in edits do
    let words := record[i]!.splitOn " "
    if words[j]! == word then throw (IO.userError "ineffective mutation")
    let row := String.intercalate " " (words.set j word)
    if (check (record.set! i row) 0 headers cnf).isOk then
      throw (IO.userError s!"accepted mutation in row {i+1}, column {j+1}")
  IO.println s!"Rejected {edits.length} mutations."

private def replay (input : Array String) (start : Nat) (mirror : Bool) : IO Nat := do
  let result := family mirror
  unless result.cuts.length == 18 && result.cnf == result.cuts.flatMap (·.cnf) do
    throw (IO.userError "K family differs from concatenated cuts")
  let mut cursor := start
  let mut first := 1939
  let mut offset := 15288
  let mut count := 0
  let mut terms := 0
  let mut gates := 0
  let mut indicators := 0
  for r in List.finRange 18, run in result.cuts do
    let tasks := jobs r
    let stars := starCut mirror r (starIdFrom mirror r first)
    let init := PortState.initial mirror r first
    unless tasks.length == run.rows.length && run.cnf == stars ++ run.rows.flatMap (·.cnf) do
      throw (IO.userError s!"inconsistent cut {r}")
    let cut := s!"cut {mirror.toNat} {r} {tail r} {head r} {first} {offset} {init.next} {stars.length}"
    cursor ← IO.ofExcept (check input cursor [cut] stars)
    first := init.next
    offset := offset + stars.length
    for p in tasks, row in run.rows do
      let mut lines := []
      let mut ands := 0
      for s in slots do
        for c in p.atSlot row.first s do
          lines := termRow p s c :: lines
          ands := ands + c.andGates.length
      let grouped := row.first + ands
      let names := s!"pair {p.p1.2} {p.q1.2} {p.p1.1} {p.p2.1} {p.q1.1} {p.q2.1}"
      let ids := s!"{first} {offset} {row.first} {grouped} {row.state.next} {row.cnf.length}"
      let header := s!"{names} {ids} {token row.b1} {token row.b2} {lines.length}"
      let block := header :: lines.reverse
      let stop ← IO.ofExcept (check input cursor block row.cnf)
      if !mirror && count == 0 then negatives input cursor block row.cnf
      count := count + 1
      terms := terms + lines.length
      gates := gates + ands
      indicators := indicators + (row.state.next - grouped)
      first := row.state.next
      offset := offset + row.cnf.length
      cursor := stop
    unless first == run.state.next do throw (IO.userError s!"wrong cursor after cut {r}")
  unless first == result.next && first == 49771 && offset == 249455 &&
      result.cnf.length == 234167 && count == 2778 && terms == 9524 &&
      gates == 8036 && indicators == 22708 do throw (IO.userError "unexpected K coverage")
  IO.println s!"mirror={mirror}: 18 cuts, {count} K2 pairs, {terms} signed terms."
  IO.println s!"Matched {gates} ANDs, {indicators} indicators and all {result.cnf.length} K clauses in order."
  IO.println s!"Next ID {first}, next clause offset {offset}."
  return cursor

def main (args : List String) : IO Unit := do
  let [path] := args | throw (IO.userError "expected a trace from check_k_pairs.py")
  let input ← IO.FS.lines path
  let cursor ← replay input 0 false
  let stop ← replay input cursor true
  unless stop == input.size do throw (IO.userError "unexpected trailing rows")

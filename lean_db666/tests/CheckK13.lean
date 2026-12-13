import K13Prefix

/-!
Compare the generated order, K, D2 and both K13 poles to the archived
Θ(2,6,10) clauses. Check that the remaining R3 and symmetry clauses share
only primaries with this prefix. DIMACS clauses are numbered from one.
-/

open Db666 Db666.D2Geometry Db666.K13

private def render (c : Clause) : String :=
  String.intercalate " " ((c.map fun l =>
    (if l.pol then "" else "-") ++ toString l.var) ++ ["0"])

private def region (i : Nat) : String :=
  if i ≤ 15288 then "order" else if i ≤ 249455 then "K" else if i ≤ 324141 then "D2"
  else
    let pole := (i - 324142) / 60704
    let j := (i - 324142) % 60704
    let part := if j < 456 then "fields" else if j < 20822 then "chord-chord" else "chord-leg"
    s!"K13 pole {pole}, {part}, local clause {j+1}"

private def checkSuffix (src : Array String) : IO Unit := do
  let mut used := Array.replicate 103140 false
  for i in [445550:src.size] do
    let fields := src[i]!.splitOn " "
    unless fields.getLast? == some "0" do throw (IO.userError s!"unterminated clause {i}")
    for field in fields.dropLast do
      let some n := field.toInt? | throw (IO.userError s!"invalid literal {field} at clause {i}")
      let v := n.natAbs
      unless 0 < v && v ≤ 103139 do throw (IO.userError s!"invalid ID {v} at clause {i}")
      if 1939 ≤ v && v < 83783 then
        throw (IO.userError s!"suffix clause {i} reuses prefix auxiliary {v}")
      used := used.set! v true
  let mut shared := 0
  for v in [1:1939] do
    if used[v]! then shared := shared + 1
  unless shared == 1826 do throw (IO.userError s!"unexpected shared primary count {shared}")
  for v in [83783:103140] do
    unless used[v]! do throw (IO.userError s!"missing suffix ID {v}")
  IO.println s!"Suffix: 39232 clauses, {shared} shared primaries, no shared auxiliary IDs."

private def checkPoles : IO Unit := do
  let mut first := 63593
  for p in [false,true] do
    let b := block p first
    let last := b.pool.next
    unless last == first + 10095 && b.cnf.length == 60704 do
      throw (IO.userError s!"K13 pole {p.toNat}: {b.cnf.length} clauses, IDs [{first},{last})")
    IO.println s!"K13 pole {p.toNat}: {b.cnf.length} clauses, IDs [{first},{last})."
    first := last
  unless first == afterK13 && first == 83783 do
    throw (IO.userError s!"inconsistent K13 cursor, blocks {first}, afterK13 {afterK13}")

private def checkPrefix (src : Array String) (clauses : CNF) : IO Unit := do
  let mut used := Array.replicate 83783 false
  let mut i := 1
  for c in clauses do
    let line := render c
    unless src[i]? == some line do
      let actual := src[i]?.getD "<end of file>"
      throw (IO.userError s!"clause {i} ({region i})\narchive: {actual}\nLean:    {line}")
    for l in c do
      let v := l.var
      unless 0 < v && v < 83783 do throw (IO.userError s!"invalid ID {v} at clause {i}")
      if i > 324141 && v ≥ 1939 then
        let first := if i ≤ 384845 then 63593 else 73688
        unless first ≤ v && v < first + 10095 do
          throw (IO.userError s!"foreign auxiliary {v} at clause {i} ({region i})")
      used := used.set! v true
    i := i + 1
  unless i == 445550 do throw (IO.userError s!"expected 445549 clauses, got {i-1}")
  for v in [1:83783] do
    unless used[v]! do throw (IO.userError s!"missing prefix ID {v}")
  IO.println "Matched 445549 consecutive clauses and every variable from 1 through 83782."

def main (args : List String) : IO Unit := do
  let cnf :: output := args | throw (IO.userError "expected original.cnf [prefix.cnf]")
  unless output.length ≤ 1 do throw (IO.userError "expected at most one output path")
  let src ← IO.FS.lines cnf
  unless src[0]? == some "p cnf 103139 484781" && src.size == 484782 do
    throw (IO.userError "unexpected Θ(2,6,10) DIMACS header or length")
  checkSuffix src
  let clauses := fullPrefix
  checkPrefix src clauses
  checkPoles
  if let [dest] := output then
    IO.FS.withFile dest .write fun h => do
      h.putStrLn s!"p cnf {afterK13-1} {clauses.length}"
      for c in clauses do h.putStrLn (render c)

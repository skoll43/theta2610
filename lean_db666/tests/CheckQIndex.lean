import QFrontier

/-! Compare every ID and every signed cube with the current CSV. -/

open Db666 Db666.ThetaT.LBatch

def main (args : List String) : IO Unit := do
  let [csv] := args | throw (IO.userError "expected the list of pending leaves")
  let rows ← IO.FS.lines csv
  let expected := Q.remaining.map fun p =>
    let lits := p.2.map fun l => (if l.pol then "" else "-") ++ toString l.var
    toString p.1 ++ "," ++ toString p.2.length ++ "," ++ String.intercalate " " lits
  let actual := (rows.toList.drop 1).map fun row => String.intercalate "," ((row.splitOn ",").take 3)
  unless (expected.mergeSort == actual.mergeSort) do
    throw (IO.userError "mismatched pending leaves or cubes")
  IO.println s!"Matched {actual.length} remaining leaves by index, depth and ordered units."


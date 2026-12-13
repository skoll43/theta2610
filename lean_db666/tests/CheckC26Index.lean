import C26Database

/-! Match both pending lists in their original numbering. -/

open Db666 Db666.ThetaT.LBatch

private def signed (c : Clause) : String :=
  String.intercalate " " (c.map fun l => (if l.pol then "" else "-") ++ toString l.var)

def main (args : List String) : IO Unit := do
  let [leaves,blocks] := args | throw (IO.userError "expected two CSV files")
  let leafRows ← IO.FS.lines leaves
  let blockRows ← IO.FS.lines blocks
  let expected := C26.remaining.map fun p =>
    toString p.1 ++ "," ++ toString p.2.length ++ "," ++ signed p.2
  let actual := (leafRows.toList.drop 1).map fun row => String.intercalate "," ((row.splitOn ",").take 3)
  unless expected.mergeSort == actual.mergeSort do
    throw (IO.userError "wrong indices or units in pending leaves")
  let wanted := C26.blocks.map fun c => toString (C26.blockId c) ++ "," ++ signed c
  let observed := (blockRows.toList.drop 1).map fun row => String.intercalate "," ((row.splitOn ",").take 2)
  unless wanted == observed do throw (IO.userError "wrong IDs or units in pending blocks")
  IO.println s!"Matched {actual.length} pending leaves and {observed.length} numbered blocks."
  IO.println s!"Derived clause {signed C26.cut} 0"

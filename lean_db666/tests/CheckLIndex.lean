import LBatch

/-! Cross-check the exact input tables and surviving indices against the public files. -/

namespace Db666.CheckLIndex

open ThetaT.LBatch

private def pendingIds (path : System.FilePath) : IO (List Nat) := do
  let rows ← IO.FS.lines path
  (rows.toList.drop 1).mapM fun row => do
    let some n := ((row.splitOn ",").headD "").toNat?
      | throw (IO.userError "invalid pending index")
    return n

def verify (path csv : System.FilePath) : IO Unit := do
  let (db,n,m) ← IO.ofExcept (parseDimacsCnfFast (← IO.FS.readBinFile path))
  unless n == theta2610BaseCnfVars && m == theta2610BaseCnfClauses do
    throw (IO.userError "unexpected CNF dimensions")
  unless present certificates db do throw (IO.userError "mismatch in certificate inputs")
  unless inputsOK do throw (IO.userError "mismatch in sparse inputs")
  IO.println "Verified LBatch.inputsOK against the generated base plus six cuts."
  let mut seen : Std.HashSet Nat := {}
  for c in certificates do
    for entry in c.table do seen := seen.insert entry.1
  let cuts := seen.toList.filter (· > 484781)
  IO.println s!"Matched {seen.size} unique clause IDs, including {cuts.length} T cuts."
  unless cuts.mergeSort == selected.map Prod.fst do throw (IO.userError "wrong T subset")
  IO.println s!"T clause IDs {cuts.mergeSort}"
  let some cert := certificates.head? | throw (IO.userError "empty batch")
  let some entry := cert.table.head? | throw (IO.userError "empty first table")
  let bad := db.set! entry.1 none
  if present certificates bad then throw (IO.userError "missing source clause accepted")
  IO.println s!"Rejected removal of original clause {entry.1}."
  let ids ← pendingIds csv
  unless ids.mergeSort == (pending.map Prod.fst).mergeSort do
    throw (IO.userError "pending leaf mismatch")
  IO.println s!"Original tree {theta2610IndexedLeaves293.length}, after K and D2 {liveTree.length}."
  IO.println s!"Matched {certificates.length} local proofs. Remaining {pending.length}."
  IO.println s!"Pending indices in tree order {pending.map Prod.fst}"

end Db666.CheckLIndex

def main (args : List String) : IO Unit := do
  let [path,csv] := args | throw (IO.userError "usage: CheckLIndex COMBINED.cnf PENDING.csv")
  Db666.CheckLIndex.verify path csv

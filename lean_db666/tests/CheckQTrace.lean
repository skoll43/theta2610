import Std.Data.HashSet
import LRup
import Db666Verify.LratCli

/-!
Executable preflight in the original DIMACS numbering. This uses LRup.segment
itself, with the exact input literals (even repeated ones) and the original
cube from the Lean tree. It does not produce a proof of a geometric exclusion.
-/

open Db666 Db666.ThetaT

private def preflight (db : FastClauseDB) (idx : Nat) (file : String) : IO Unit := do
  let some (_,cube) := theta2610IndexedLeaves293.find? (·.1 == idx)
    | throw (IO.userError "unknown leaf")
  let leaf := appendCubeUnitsFast db cube
  let steps ← IO.ofExcept (parseLrat (← IO.FS.readFile file))
  let mut used : Std.HashSet Nat := {}
  let mut next := leaf.size
  let mut done := false
  for s in steps do
    let .addRup id c hints := s | throw (IO.userError "expected positive RUP hints")
    unless id == next && !done do throw (IO.userError s!"unexpected addition {id}")
    for h in hints do
      unless 0 < h && h < id do throw (IO.userError s!"bad reference {h}")
      if h < leaf.size then used := used.insert h
    next := next + 1
    done := c.isEmpty
  unless done do throw (IO.userError "missing final conflict")
  let rows ← used.toList.mapM fun i => do
    let some (some c) := leaf[i]? | throw (IO.userError s!"missing clause {i}")
    return (i,c)
  unless LRup.segment rows steps do throw (IO.userError s!"LRup.segment rejected leaf {idx}")
  let orig := (used.toList.filter (· < db.size)).length
  IO.println s!"LRup.segment accepted leaf {idx} with {orig} input rows, {used.size - orig} cited cube units and {steps.length} additions."

#eval show IO Unit from do
  let some path ← IO.getEnv "Q_CNF" | throw (IO.userError "set Q_CNF to rot1-with-cuts.cnf")
  let (db,n,m) ← IO.ofExcept (parseDimacsCnfFast (← IO.FS.readBinFile path))
  unless n == theta2610BaseCnfVars && m == theta2610BaseCnfClauses && db.size == m+1 do
    throw (IO.userError "unexpected CNF dimensions")
  match ← IO.getEnv "Q_LEAF", ← IO.getEnv "Q_LRAT" with
  | some key, some file =>
    let some idx := key.toNat? | throw (IO.userError "expected a numeric index")
    preflight db idx file
  | none, none =>
    preflight db 277 "tests/rot1-277/leaf_277.lrat"
    preflight db 23 "tests/piloto-23/leaf_23.lrat"
  | _, _ => throw (IO.userError "set both Q_LEAF and Q_LRAT for a custom test")

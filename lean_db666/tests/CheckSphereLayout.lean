import SphereLayout

/-!
Check the actual array produced by the LRAT DIMACS reader, including its
leading empty slot. The suffix here is the suffix of the base CNF only.
-/

open Db666 Db666.D2Geometry Db666.D2Geometry.SphereReduction

private def examples : Bool :=
  let x : Lit := ⟨1938,true⟩
  let y : Lit := ⟨1939,false⟩
  let z : Lit := ⟨63593,true⟩
  let pre := [[x,y]]
  let rest := [[z,x]]
  let db : FastClauseDB := #[none, some [x,y], some [z,x]]
  layout pre rest 63593 db &&
    !(layout [[y,x]] rest 63593 db) &&
    !(layout pre rest 63593 #[some [x,y], some [z,x]]) &&
    !(layout pre [[y,x]] 63593 #[none,some [x,y],some [y,x]]) &&
    !(layout pre rest 63594 db)

def main (args : List String) : IO Unit := do
  let [path] := args | throw (IO.userError "expected original.cnf")
  unless examples do throw (IO.userError "layout regression cases failed")
  let (db, maxVar, count) ← IO.ofExcept (parseDimacsCnfFast (← IO.FS.readBinFile path))
  unless db.size == 484782 && maxVar == 103139 && count == 484781 do
    throw (IO.userError "unexpected database dimensions")
  let rest := (db.toList.drop 324142).filterMap id
  unless rest.length == 160640 && check db rest do
    throw (IO.userError "prefix mismatch or shared auxiliary variable")
  IO.println "Verified FastClauseDB layout with 324141 prefix clauses and 160640 remaining clauses."
  IO.println "No shared auxiliary variables in the base DIMACS. Rejected 4 layout mutations."

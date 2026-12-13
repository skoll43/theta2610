import K13Extend

/-!
Check the database used by the LRAT reader against the generated prefix
through both K13 poles. The tail is taken solely from the base DIMACS.
Every negative control uses the same K13 checker on this database.
-/

open Db666

private def reject (label : String) (db : FastClauseDB) (rest : CNF) : IO Unit := do
  if K13.layout db rest then
    throw (IO.userError s!"K13.layout accepted {label}")
  IO.println s!"Rejected {label}."

def main (args : List String) : IO Unit := do
  let [path] := args | throw (IO.userError "expected original.cnf")
  let (db, maxVar, count) ← IO.ofExcept (parseDimacsCnfFast (← IO.FS.readBinFile path))
  unless db.size == 484782 && maxVar == 103139 && count == 484781 do
    throw (IO.userError "unexpected database dimensions")
  let first := 445550
  let rest := (db.toList.drop first).filterMap id
  unless rest.length == 39232 && K13.afterK13 == 83783 && K13.fullPrefix.length == first - 1 do
    throw (IO.userError "unexpected prefix size, suffix size or first free variable")
  unless K13.layout db rest do
    throw (IO.userError "K13 prefix mismatch, invalid database slots or shared auxiliary variable")
  IO.println "K13.layout verified 445549 prefix clauses and 39232 suffix clauses in FastClauseDB."
  IO.println "No suffix literal uses an auxiliary ID from 1939 through 83782."
  reject "a nonempty leading slot" (db.set! 0 (some [])) rest
  for i in [324142, 384846, 445549] do
    let some (l :: ls) := db[i]! | throw (IO.userError s!"expected a literal in clause {i}")
    let changed := { l with pol := !l.pol } :: ls
    reject s!"a flipped sign in clause {i}" (db.set! i (some changed)) rest
  let head :: tail := rest | throw (IO.userError "missing suffix")
  reject "a missing suffix clause" db tail
  -- Mutate both copies so only the auxiliary-separation check can reject them.
  for v in [1939, 83782] do
    let changed : Clause := ⟨v,false⟩ :: head
    reject s!"shared auxiliary ID {v}" (db.set! first (some changed)) (changed :: tail)

import R3Prefix

/-!
Check the generated prefix through the oriented R-III sinks against the
base database read by the LRAT parser. The optional DIMACS output comes
from the Lean generator, including its own header, without the symmetry tail.
-/

open Db666

private def render (c : Clause) : String :=
  String.intercalate " " ((c.map fun l =>
    (if l.pol then "" else "-") ++ toString l.var) ++ ["0"])

/-- Check the two implications per blocker, their order in each closing
clause, and that all other literals are primary order comparisons. -/
private def checkAdded : IO Unit := do
  let mut fresh := K13.afterK13
  let mut base := fresh
  let mut pending : Option (Lit × Lit) := none
  let mut triples := 0
  let order := fun l : Lit => 133 ≤ l.var && l.var < 1939
  for c in R3.added do
    match c with
    | [z,x,y] =>
      unless !z.pol && z.var == fresh && order x && order y do
        throw (IO.userError s!"invalid R-III implication at variable {fresh}")
      match pending with
      | none => pending := some (x,y)
      | some (a,b) =>
        unless x.var == a.var && x.pol != a.pol && y.var == b.var && y.pol != b.pol do
          throw (IO.userError s!"mismatched comparisons at blocker {fresh}")
        pending := none
        fresh := fresh + 1
    | _ =>
      let some goal := c.getLast? | throw (IO.userError "empty sink clause")
      let expected : Clause := (List.range' base (fresh - base)).map fun i => ⟨i,true⟩
      unless pending.isNone && goal.pol && order goal && c.dropLast == expected do
        throw (IO.userError s!"invalid sink clause for blockers [{base},{fresh})")
      triples := triples + 1
      base := fresh
  unless pending.isNone && base == fresh && fresh == R3.afterR3 && K13.afterK13 == 83783 &&
      fresh == 103131 && triples == 508 && R3.added.length == 39204 do
    throw (IO.userError "unexpected R-III counts or variable range")
  IO.println "Verified 19348 consecutive blockers and 508 sinks in 39204 R-III clauses."

private def reject (label : String) (db : FastClauseDB) (rest : CNF) : IO Unit := do
  if R3.layout db rest then throw (IO.userError s!"R3.layout accepted {label}")
  IO.println s!"Rejected {label}."

def main (args : List String) : IO Unit := do
  let path :: output := args | throw (IO.userError "expected original.cnf [prefix.cnf]")
  unless output.length ≤ 1 do throw (IO.userError "expected at most one output path")
  let (db, maxVar, count) ← IO.ofExcept (parseDimacsCnfFast (← IO.FS.readBinFile path))
  unless db.size == 484782 && maxVar == 103139 && count == 484781 do
    throw (IO.userError "unexpected database dimensions")
  checkAdded
  let clauses := R3.fullPrefix
  let first := clauses.length + 1
  let rest := (db.toList.drop first).filterMap id
  unless first == 484754 && rest.length == 28 do
    throw (IO.userError "unexpected prefix or suffix length")
  unless R3.layout db rest do
    for c in clauses, i in [1:first] do
      unless db[i]! == some c do
        throw (IO.userError s!"prefix mismatch at clause {i}, expected {render c}")
    throw (IO.userError "invalid database slots or shared auxiliary variable")
  IO.println "R3.layout verified 484753 prefix clauses and 28 symmetry clauses in FastClauseDB."
  IO.println "No suffix literal uses an auxiliary ID from 1939 through 103130."
  reject "a nonempty leading slot" (db.set! 0 (some [])) rest
  let branch := first - R3.added.length
  reject "reversed implications" ((db.set! branch db[branch+1]!).set! (branch+1) db[branch]!) rest
  for i in [branch, first-1] do
    let some c := db[i]! | throw (IO.userError s!"missing clause {i}")
    let some l := c.getLast? | throw (IO.userError s!"empty clause {i}")
    let changed := c.dropLast ++ [{ l with pol := !l.pol }]
    reject s!"a flipped final literal in clause {i}" (db.set! i (some changed)) rest
  let head :: tail := rest | throw (IO.userError "missing suffix")
  reject "a missing suffix clause" db tail
  -- Keep the two copies identical so only auxiliary separation rejects these cases.
  for v in [1939, 83782, 83783, 103130] do
    let changed : Clause := ⟨v,false⟩ :: head
    reject s!"shared auxiliary ID {v}" (db.set! first (some changed)) (changed :: tail)
  if let [dest] := output then
    IO.FS.withFile dest .write fun h => do
      h.putStrLn s!"p cnf {R3.afterR3-1} {clauses.length}"
      for c in clauses do h.putStrLn (render c)
    IO.println s!"Wrote {dest}."

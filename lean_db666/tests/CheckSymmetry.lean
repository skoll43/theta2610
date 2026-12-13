import SymPrefix

/-!
Compare the entire generated Θ(2,6,10) CNF with the one-based LRAT
database. Check the ten signed lexicographic comparisons independently
of the generator and exercise both sides of the R-III/symmetry boundary.
-/

open Db666

private def render (c : Clause) : String :=
  String.intercalate " " ((c.map fun l =>
    (if l.pol then "" else "-") ++ toString l.var) ++ ["0"])

/-- The pole exchange sends the ten selected signs to negative signs.
Only equal bits propagate the comparison to the following position. -/
private def checkAdded : IO Unit := do
  let images := [19, 18, 17, 16, 15, 28, 27, 26, 25, 24]
  let mut rows := ThetaSym.added
  let mut fresh := R3.afterR3
  let mut guard : Clause := []
  unless fresh == 103131 && rows.length == 28 do
    throw (IO.userError "unexpected symmetry start or length")
  for j in images, i in [1:11] do
    let x : Lit := ⟨i, true⟩
    let y : Lit := ⟨j, false⟩
    let test :: tail := rows | throw (IO.userError s!"missing comparison {i}")
    unless test == guard ++ [x.neg, y] do
      throw (IO.userError s!"comparison {i} does not test sign {i} against -{j}")
    rows := tail
    if i < 10 then
      let z : Lit := ⟨fresh, true⟩
      let left :: right :: rest := rows | throw (IO.userError s!"missing gate {fresh}")
      unless left == guard ++ [x.neg, y.neg, z] && right == guard ++ [x, y, z] do
        throw (IO.userError s!"incorrect equality implications at gate {fresh}")
      guard := [z.neg]
      rows := rest
      fresh := fresh + 1
  unless rows.isEmpty && fresh == 103140 && ThetaSym.afterSym == fresh do
    throw (IO.userError "unexpected final symmetry cursor or extra comparisons")
  IO.println "Verified 10 sign comparisons and 9 equality gates in the final 28 clauses."

private def checkDatabase (db : FastClauseDB) (clauses : CNF) : IO Unit := do
  unless clauses.length == 484781 && db.size == 484782 && db[0]! == none do
    throw (IO.userError "incorrect database size or initial slot")
  let mut used := Array.replicate ThetaSym.afterSym false
  for c in clauses, i in [1:db.size] do
    unless db[i]! == some c do
      throw (IO.userError s!"clause {i} differs from Lean output {render c}")
    for l in c do
      unless 0 < l.var && l.var < used.size do
        throw (IO.userError s!"out-of-range variable {l.var} in clause {i}")
      used := used.set! l.var true
  for v in [1:used.size] do
    unless used[v]! do throw (IO.userError s!"unused variable {v}")
  unless R3.layout db ThetaSym.added do
    throw (IO.userError "R3.layout rejected the symmetry suffix")
  unless ThetaSym.layout db [] do
    throw (IO.userError "ThetaSym.layout rejected the complete database")
  IO.println "Both layouts passed. Matched 484781 clauses and every variable from 1 to 103139."

private def reject (label : String) (db : FastClauseDB) (rest : CNF := []) : IO Unit := do
  if ThetaSym.layout db rest then throw (IO.userError s!"ThetaSym.layout accepted {label}")
  IO.println s!"Rejected {label}."

private def mutations (db : FastClauseDB) : IO Unit := do
  let first := db.size - ThetaSym.added.length
  let last := db.size - 1
  reject "a nonempty initial slot" (db.set! 0 (some []))
  reject "a missing final clause" db.pop
  reject "an extra final clause" (db.push db[last]!)
  reject "a nonempty suffix of the complete database" db [[]]
  reject "swapped R-III and symmetry clauses" (db.swapIfInBounds (first-1) first)
  reject "reversed equality implications" (db.swapIfInBounds (first+1) (first+2))
  let some head := db[first]! | throw (IO.userError "missing first symmetry clause")
  reject "swapped literals in the first comparison" (db.set! first (some head.reverse))
  for i in [first-1, first, first+1, last] do
    let some c := db[i]! | throw (IO.userError s!"missing clause {i}")
    let some l := c.getLast? | throw (IO.userError s!"empty clause {i}")
    reject s!"a sign flip in clause {i}" (db.set! i (some (c.dropLast ++ [l.neg])))
  let some (z :: tail) := db[last]! | throw (IO.userError "missing final guard")
  reject "a flipped final guard" (db.set! last (some (z.neg :: tail)))
  -- Match the altered clause in the suffix as well, so R3.layout has to
  -- detect the reuse of an earlier auxiliary independently of row equality.
  let changed : Clause := { z with var := R3.afterR3 - 1 } :: tail
  let shared := db.set! last (some changed)
  reject "an R-III blocker reused as a symmetry guard" shared
  if R3.layout shared (ThetaSym.added.dropLast ++ [changed]) then
    throw (IO.userError "R3.layout accepted a shared auxiliary")
  IO.println "R3.layout independently rejected the shared auxiliary."

def main (args : List String) : IO Unit := do
  let path :: output := args | throw (IO.userError "expected original.cnf [output.cnf]")
  unless output.length ≤ 1 do throw (IO.userError "expected at most one output path")
  let bytes ← IO.FS.readBinFile path
  let header := "p cnf 103139 484781\n".toUTF8
  unless bytes.extract 0 header.size == header do
    throw (IO.userError "unexpected archive DIMACS header")
  let (db, maxVar, count) ← IO.ofExcept (parseDimacsCnfFast bytes)
  unless maxVar == 103139 && count == 484781 do
    throw (IO.userError "unexpected variable or clause count")
  checkAdded
  let clauses := ThetaSym.fullPrefix
  checkDatabase db clauses
  mutations db
  if let [dest] := output then
    IO.FS.withFile dest .write fun h => do
      h.putStrLn s!"p cnf {ThetaSym.afterSym-1} {clauses.length}"
      for c in clauses do h.putStrLn (render c)
    IO.println s!"Wrote {dest}."

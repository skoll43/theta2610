import KEncoding

/-!
Compare the CNF of Concrete.theta_archived_prefix directly with the first
324141 DIMACS clauses. No trace, renumbering or reordering is used here.
-/

open Db666 Db666.D2Geometry

private def render (c : Clause) : String :=
  String.intercalate " " ((c.map fun l =>
    (if l.pol then "" else "-") ++ toString l.var) ++ ["0"])

def main (args : List String) : IO Unit := do
  let cnf :: output := args
    | throw (IO.userError "expected original.cnf [prefix.cnf]")
  unless output.length ≤ 1 do throw (IO.userError "expected at most one output path")
  let src ← IO.FS.lines cnf
  unless src[0]? == some "p cnf 103139 484781" && src.size == 484782 do
    throw (IO.userError "unexpected Θ(2,6,10) DIMACS header or length")
  let clauses := archivedPrefix
  unless clauses.length == 324141 do throw (IO.userError "unexpected prefix length")
  let mut last := 0
  for clause in clauses, i in [1:324142] do
    unless src[i]? == some (render clause) do
      throw (IO.userError s!"prefix mismatch at original clause {i}")
    for lit in clause do last := max last lit.var
  unless last == 63592 do throw (IO.userError "unexpected maximum variable")
  unless prefixNext false (PairFamily.archivedCuts false) == last + 1 do
    throw (IO.userError "unexpected next variable")
  if let [dest] := output then
    IO.FS.withFile dest .write fun h => do
      h.putStrLn s!"p cnf {last} {clauses.length}"
      for clause in clauses do h.putStrLn (render clause)
  IO.println "Matched 324141 consecutive clauses of order + K + D2. Maximum variable 63592. Next 63593."

import KTheta

/-!
Compare the exact CNF in Concrete.theta_archived_k1_d2 to the corresponding
subsequence of the original DIMACS. Read the start of each K cut from the
checked trace. Star comparisons precede all K2 queries of the same cut.
-/

open Db666 Db666.Theta2610Encoder Db666.D2Geometry Db666.KCompare

private def render (c : Clause) : String :=
  String.intercalate " " ((c.map fun l =>
    (if l.pol then "" else "-") ++ toString l.var) ++ ["0"])

private def selected (trace : Array String) : IO (Array Nat) := do
  let mut rows := (List.range 15288).toArray
  let mut cut := 0
  let mut stars := 0
  for line in trace do
    if line.startsWith "cut 1 " then break
    if line.startsWith "cut " then
      let ["cut", "0", edge, _, _, base, offset] := line.splitOn " "
        | throw (IO.userError "invalid first-orientation cut header")
      let some n := offset.toNat? | throw (IO.userError "invalid first clause")
      unless edge.toNat? == some cut && cut < 18 do throw (IO.userError "cut order mismatch")
      let e : Edge := Fin.ofNat 18 cut
      unless base.toNat? == some (starBase e) && n > rows.back! do
        throw (IO.userError "overlapping cuts or incorrect variable cursor")
      let size := (starCut false e (starID false e)).length
      for j in [n:n+size] do rows := rows.push j
      cut := cut + 1
    if line.startsWith "star " then stars := stars + 1
  unless cut == 18 && stars == 30 && rows.size == 15288 + 579 && rows.back! < 249455 do
    throw (IO.userError "incomplete K1 projection")
  for i in [249455:324141] do rows := rows.push i
  return rows

def main (args : List String) : IO Unit := do
  let trace :: cnf :: output := args
    | throw (IO.userError "expected k-ports.txt original.cnf [projection.cnf]")
  unless output.length ≤ 1 do throw (IO.userError "only one optional output file is supported")
  let rows ← selected (← IO.FS.lines trace)
  let src ← IO.FS.lines cnf
  unless src[0]? == some "p cnf 103139 484781" && src.size == 484782 do
    throw (IO.userError "unexpected Θ(2,6,10) DIMACS header or length")
  let projection := orderCNF ++ starRows false ++ Concrete.archivedPairs
  unless rows.size == 90553 && projection.length == rows.size do
    throw (IO.userError "unexpected projection length")
  let mut last := 0
  for clause in projection, offset in rows do
    unless src[offset+1]? == some (render clause) do
      throw (IO.userError s!"projection mismatch at original clause {offset+1}")
    for lit in clause do last := max last lit.var
  unless last == 63592 do throw (IO.userError "unexpected maximum variable")
  if let [dest] := output then
    IO.FS.withFile dest .write fun h => do
      h.putStrLn s!"p cnf {last} {rows.size}"
      for clause in projection do h.putStrLn (render clause)
  IO.println "Matched 90553 ordered clauses of order + K1 + D2. Maximum variable 63592."

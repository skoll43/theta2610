import TCore

/-!
Replay the enriched Θ(2,6,10) cut archive against the parity graphs computed
by Lean. The cycle hints only select candidate steps. The entire resulting
list is checked by `verifyAllTCuts` before any DIMACS output is opened.

Run with `lean --run tests/CheckTCutBatch.lean INPUT.txt OUTPUT.dimacs [COMBINED.cnf [PROOFS]]`
after decompressing the archive. The output contains only clause lines.
-/

namespace Db666.TCutBatch

open ThetaT

private abbrev Adj := Array (List (Nat × List TriTerm))

private def index (g : TriGraph) : Adj := Id.run do
  let size := g.foldl (fun n e => max n (max e.u e.v + 1)) 0
  let mut a : Adj := Array.replicate size []
  for e in g do
    a := a.modify e.u ((e.v, e.terms) :: ·)
    a := a.modify e.v ((e.u, e.terms) :: ·)
  return a

private def tau (s : Shape) : String :=
  s!"tau=({s.u.val};{s.a.val},{s.b.val};{s.r.val})"

private def literal (s : String) : Option Lit := do
  let z ← s.toInt?
  guard (0 < z.natAbs && z.natAbs ≤ 1938)
  return ⟨z.natAbs, decide (0 < z)⟩

private def steps (a : Adj) (cl : Clause) (nodes : List Nat)
    (bits : List Char) : Except String (List CycleStep) := do
  let first :: rest := nodes | throw "missing first node"
  unless rest.length == bits.length && !bits.isEmpty do throw "wrong number of steps"
  let mut src := first
  let mut rev := []
  for dst in rest, bit in bits do
    unless bit == '0' || bit == '1' do throw "invalid bit"
    let b := bit == '1'
    let some adj := a[src]? | throw s!"no node {src}"
    let some (_, terms) := adj.find? fun p => p.1 == dst && evalEdgePartial cl p.2 == some b
      | throw s!"no matching edge {src}->{dst} with bit {bit}"
    rev := (⟨src, dst, terms, b⟩ : CycleStep) :: rev
    src := dst
  unless src == first do throw "cycle is open"
  return rev.reverse

private def parse (tags : Array String) (adj : Array Adj) (line : String) :
    Except String TCutWitness := do
  let [header, data] := line.trimAscii.toString.splitOn " clause=[" | throw "missing clause"
  let (tri, tag, len, hops) ← match header.splitOn " " with
    | ["CUT", tri, tag, len, hops]
    | ["CUT", tri, tag, "src=partial", len, hops] => pure (tri, tag, len, hops)
    | _ => throw "unexpected fields"
  let some id := (tri.dropPrefix? "tri=").bind (·.toNat?) | throw "invalid triangle"
  unless tags[id]? == some tag do throw "triangle label mismatch"
  let some a := adj[id]? | throw "unknown triangle"
  let [lits, cycle] := data.splitOn "] cycle_nodes=[" | throw "missing nodes"
  let [ns, last] := cycle.splitOn "] bits=[" | throw "missing bits"
  let some bs := last.dropSuffix? "]" | throw "malformed bits"
  let some cl := (lits.splitOn " ").mapM literal | throw "invalid primary literal"
  unless len == s!"len={cl.length}" do throw "clause length mismatch"
  let some nodes := (ns.splitOn "->").mapM String.toNat? | throw "invalid node"
  let bits := bs.toString.toList
  unless hops == s!"hops={bits.length}" do throw "hop count mismatch"
  return ⟨id, cl, ← steps a cl nodes bits⟩

private def count := 119449

private def readBatch (src : System.FilePath) : IO (List TCutWitness) := do
  let tags := (shapes.map tau).toArray
  let adj := (graphs.map index).toArray
  IO.eprintln s!"Indexed {adj.size} Lean parity graphs"
  IO.FS.withFile src .read fun h => do
    let mut rev := []
    for i in [:count] do
      let line ← h.getLine
      if line.isEmpty then throw (IO.userError s!"expected {count} cuts, found {i}")
      match parse tags adj line with
      | .ok w => rev := w :: rev
      | .error msg => throw (IO.userError s!"line {i + 1}: {msg}")
    unless (← h.getLine).isEmpty do throw (IO.userError s!"more than {count} cuts")
    return rev.reverse

private def dimacs (c : Clause) : String :=
  c.foldl (fun acc l => acc ++ (if l.pol then "" else "-") ++ toString l.var ++ " ") "" ++ "0"

private def loadStep (file : System.FilePath) (next : Nat) : IO LratStep := do
  let data := (← IO.FS.readFile file).trimAscii.toString
  let some (id :: 0 :: rest) := (data.splitOn " ").mapM String.toNat?
    | throw (IO.userError s!"invalid one-step LRAT line in {file}")
  unless id == next && rest.getLast? == some 0 && !rest.dropLast.contains 0 do
    throw (IO.userError s!"bad ID or missing delimiter in {file}")
  return .addRup id [] rest.dropLast

private def replayUnits (db : FastClauseDB) (dir : System.FilePath) : IO Unit := do
  let mut proofs : Array (List LratStep) := Array.replicate 293 []
  let mut indices := []
  for (i,c) in theta2610IndexedLeaves293 do
    let path := dir / s!"leaf_{i}.lrat"
    if ← path.pathExists then
      let step ← loadStep path (db.size + c.length)
      proofs := proofs.set! i [step]
      indices := i :: indices
  unless !indices.isEmpty do throw (IO.userError "no unit proofs supplied")
  let rem := pending db (fun i => proofs[i]!)
  unless rem == ThetaT.Core.left do throw (IO.userError "kernel and full database disagree")
  let ids := rem.map Prod.fst
  for i in indices do
    if ids.contains i then throw (IO.userError s!"rejected unit proof for leaf {i}")
  unless indices.length + rem.length == 293 do throw (IO.userError "inconsistent results")
  IO.println s!"One-step proofs accepted for {indices.length} leaves. Pending {rem.length}."
  IO.println s!"Pending indices in tree order {ids}"

private def compareDatabase (ws : List TCutWitness) (path : System.FilePath)
    (dir : Option System.FilePath) : IO Unit := do
  let (db, n, m) ← IO.ofExcept (parseDimacsCnfFast (← IO.FS.readBinFile path))
  unless n == theta2610BaseCnfVars && m == theta2610BaseCnfClauses do
    throw (IO.userError "unexpected combined header")
  let expected := generated ws
  unless db == expected && ThetaSym.pairPresent expected do
    throw (IO.userError "generated database mismatch or missing blocking pair")
  IO.println s!"Matched all {m} clauses against ThetaT.generated, including the initial empty slot."
  unless ThetaT.Core.present expected do throw (IO.userError "compact table mismatch")
  IO.println "Matched all 75 core clauses with their original database indices."
  if let some d := dir then replayUnits expected d

def run (src dst : System.FilePath) (extras : List String) : IO Unit := do
  if src == dst then throw (IO.userError "input and output must differ")
  let ws ← readBatch src
  IO.eprintln s!"Checking {count} witnesses"
  unless verifyAllTCuts ThetaT.graphs ws do
    let i := ws.findIdx fun w => !(verifyOneWitness ThetaT.graphs w)
    throw (IO.userError s!"verifyAllTCuts failed at line {i + 1}")
  match extras with
  | [] => pure ()
  | [path] => compareDatabase ws path none
  | [path,dir] => compareDatabase ws path (some dir)
  | _ => throw (IO.userError "expected at most two additional arguments")
  IO.FS.withFile dst .write fun out => do
    for w in ws do out.putStrLn (dimacs w.clause)
    out.flush
  IO.println s!"Verified {count} cuts and wrote {dst}"

end Db666.TCutBatch

def main (args : List String) : IO Unit := do
  let src :: dst :: more := args | throw (IO.userError "usage: CheckTCutBatch INPUT.txt OUTPUT.dimacs [COMBINED.cnf [PROOFS]]")
  Db666.TCutBatch.run src dst more

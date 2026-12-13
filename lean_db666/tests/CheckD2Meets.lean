import D2MeetBlocks
import D2MeetInputs

/-!
Replay the ordered meets_chord(g, f) calls captured by check_d2_meets.py.
The actual allocator can skip IDs between lookups because the surrounding
code also emits other gates. No variable can be reused on a fresh lookup.
Each cut has its own cache. Only the first theta pass is archived.
Supply the meets trace followed by the chord trace from check_d2_fields.py.
For each archived block, verify the layout and the ordered subsequence
of chord and query clauses. Other families of clauses are skipped.
-/

open Db666 Db666.D2Geometry Db666.D2Incidence Db666.Theta2610Encoder
open Db666.D2ThetaRotation (incident)

private abbrev ThetaCut := Cut theta2610SimpleGraph

private def render (l : Lit) : String :=
  (if l.pol then "" else "-") ++ toString l.var

private def token : KSignedSum.Bit → String
  | .const b => if b then "T" else "F"
  | .lit l => render l

private def modeName : D2Chord.Mode → String
  | .v1v2 _ => "v1v2"
  | .v1Tail => "v1_tail"
  | .v1Head => "v1_head"
  | .v2Tail => "v2_tail"
  | .v2Head => "v2_head"
  | .mid => "mid"

private def operands (p : MeetInput) : List Lit :=
  match p.q.mode with
  | .v1v2 _ => []
  | .v1Tail => [p.d]
  | .v1Head => [p.c]
  | .v2Head => [p.a]
  | .v2Tail => [p.b]
  | .mid => [p.a,p.c]

private def row (g f : Nat) (mode : D2Chord.Mode) (hit : Bool) (n : Nat)
    (result : KSignedSum.Bit) (orders : List Lit) (cnf : CNF) : List String :=
  ["meet", toString g, toString f, modeName mode, toString hit.toNat, toString n, token result] ++
    orders.map render ++ List.replicate (2 - orders.length) "-" ++ cnf.flatten.map render

-- Enumerate by hub and by increasing incident edges, matching the Python driver.
private def thetaCuts : IO (List ThetaCut) := do
  let edge : Edge → Fin 17 × Fin 17 := theta2610SimpleGraph.endpoints
  let mut cuts := []
  for u in List.finRange 17 do
    for e in incident u do
      for f in incident u do
        if e < f then
          let x := if (edge e).1 == u then (edge e).2 else (edge e).1
          let y := if (edge f).1 == u then (edge f).2 else (edge f).1
          if h : e ≠ f ∧ (edge e = (u,x) ∨ edge e = (x,u)) ∧
              (edge f = (u,y) ∨ edge f = (y,u)) then
            cuts := (⟨e,f,u,x,y,h.1,h.2.1,h.2.2⟩ : ThetaCut) :: cuts
          else throw (IO.userError s!"invalid theta cut {u} {e} {f}")
  return cuts.reverse

-- Every independent chord pair makes both directed calls. In the optional
-- pass g ranges over all incidences at exterior vertices, including hub legs.
private def keys (k : ThetaCut) (legs : Bool) : List (Edge × Edge) := Id.run do
  let fs := (ChordInput.forCut k).map ChordInput.f
  let mut calls := []
  for f in fs do
    for g in fs do
      if f < g && theta2610SimpleGraph.mustCross f g then
        calls := (f,g) :: (g,f) :: calls
  if legs then
    for f in fs do
      for z in List.finRange 17 do
        if z != k.u && z != k.v1 && z != k.v2 then
          for g in incident z do
            if theta2610SimpleGraph.mustCross f g then calls := (g,f) :: calls
  return calls.reverse

private def verify (cache : MeetCache) (p : MeetInput) (lower : Nat)
    (fields : List String) : Except String (Nat × MeetStep) := do
  let some n := fields[5]?.bind String.toNat? | throw "missing first free variable"
  unless lower ≤ n do throw s!"variable {n} precedes the next free ID {lower}"
  let hit := (cache p.key).isSome
  let step := MeetCache.step cache p n
  let orders := if hit then [] else operands p
  let expected := row p.g.val p.q.f.val p.q.mode hit n step.out orders step.cnf
  unless fields == expected do throw s!"expected {String.intercalate " " expected}"
  let fresh := !hit && decide (p.q.mode = .mid)
  unless step.next == n + fresh.toNat && step.cnf.length == 4 * fresh.toNat &&
      step.cnf.all (fun c => c.length == 3) do throw "wrong allocation or clause shape"
  return (n, step)

private def negativeControls (cache : MeetCache) (p : MeetInput) (lower : Nat)
    (fields : List String) : IO Unit := do
  let swap := (fields.set 1 fields[2]!).set 2 fields[1]!
  let reversed := (fields.set 7 fields[8]!).set 8 fields[7]!
  for (label, bad) in [("key", swap), ("mode", fields.set 3 "v1_head"),
      ("reused ID", fields.set 5 (toString (lower-1))), ("hit", fields.set 4 "1"),
      ("order", reversed), ("result", fields.set 6 ("-" ++ fields[6]!)),
      ("clause", fields.set 9 fields[7]!)] do
    if (verify cache p lower bad).isOk then throw (IO.userError s!"mutation accepted: {label}")

private def chordFirst (chords : Array String) (i : Nat) (k : ThetaCut) : IO Nat := do
  let fields := (chords[i * 17]?.getD "").splitOn " "
  let header := s!"cut theta 0 {k.u} {k.e1} {k.e2} {k.v1} {k.v2}"
  unless fields.dropLast == header.splitOn " " do
    throw (IO.userError s!"chord row {i*17+1}: expected {header} and first ID")
  let some first := fields.getLast?.bind String.toNat?
    | throw (IO.userError s!"missing first ID for {header}")
  return first

-- A field row contains two XOR triples of operands followed, in each
-- case, by twelve clause literals. Query rows have nine fixed columns.
private def checkBlocks (blocks : List MeetBlock) (chords meets : Array String) : IO Unit := do
  let mut cursor := 0
  let mut total := 0
  for b in blocks, i in [:blocks.length] do
    let fields := (chords.extract (17*i+1) (17*i+17)).toList.flatMap fun line =>
      let gates := (line.splitOn " ").drop 11
      ((gates.drop 3).take 12) ++ gates.drop 18
    let stop := cursor + 1 + b.calls.length
    let queries := (meets.extract (cursor+1) stop).toList.flatMap fun line =>
      (line.splitOn " ").drop 9
    let clauses := b.cnf
    unless clauses.flatten.map render == fields ++ queries do
      throw (IO.userError s!"clause mismatch in archived block {i+1} starting at ID {b.first}")
    total := total + clauses.length
    cursor := stop
  unless blocks.length == 21 && total == 16304 do
    throw (IO.userError s!"unexpected archived totals: {blocks.length} blocks, {total} clauses")
  unless MeetBlock.check blocks do throw (IO.userError "invalid archived block layout")
  IO.println s!"MeetBlock.check passed for {blocks.length} archived blocks and {total} clauses."

private def theta (input : Array String) (start : Nat) (cuts : List ThetaCut)
    (archived : Option (Array String)) : IO Nat := do
  let legs := archived.isNone
  let label := if legs then "legs" else "archived"
  let mut cursor := start
  let mut hits := 0
  let mut gates := 0
  let mut hub := 0
  let mut lower := 1939
  let mut blocks : List MeetBlock := []
  for k in cuts, i in [:cuts.length] do
    let header := s!"cut {label} {k.u} {k.e1} {k.e2} {k.v1} {k.v2}"
    unless input[cursor]? == some header do
      throw (IO.userError s!"row {cursor+1}: expected {header}")
    cursor := cursor + 1
    let mut cache := MeetCache.empty
    let mut history : MeetCache.Calls := []
    for (g,f) in keys k legs do
      let some p := MeetInput.ofEdges k g f
        | throw (IO.userError s!"invalid directed query {g} {f} at {header}")
      let fields := (input[cursor]?.getD "").splitOn " "
      let hit := (cache p.key).isSome
      match verify cache p lower fields with
      | .error msg => throw (IO.userError s!"row {cursor+1}: {msg}")
      | .ok (n,step) =>
        if !legs then history := (p,n) :: history
        if !legs && gates == 0 && !step.cnf.isEmpty then negativeControls cache p lower fields
        if hit && hits == 0 then
          for bad in [fields.set 6 "F", fields.set 4 "0", fields.set 7 "1"] do
            if (verify cache p lower bad).isOk then throw (IO.userError "cache mutation accepted")
        hits := hits + hit.toNat
        gates := gates + (!step.cnf.isEmpty).toNat
        hub := hub + ((incident k.u).contains g).toNat
        lower := step.next
        cache := step.cache
      cursor := cursor + 1
    if let some chords := archived then
      let first ← chordFirst chords i k
      blocks := ⟨k, first, history.reverse⟩ :: blocks
  let calls := cursor - start - cuts.length
  let expected := if legs then (11900,7664,3584,84) else (4152,0,3512,0)
  unless cuts.length == 21 && (calls,hits,gates,hub) == expected do
    throw (IO.userError s!"unexpected {label} coverage {(calls,hits,gates,hub)}")
  IO.println s!"{label}: {calls} calls, {hits} hits, {hub} hub queries, {gates} XORs, {4*gates} clauses."
  if let some chords := archived then checkBlocks blocks.reverse chords input
  return cursor

-- C3 plus the disjoint edge 3 has three signs (IDs 1..3), then
-- ord(3,0,1), ord(3,0,2), ord(3,1,2). The two orders used here are
-- ord(3,0,1) and ord(3,2,1). Reversing the cut exchanges their roles.
private def triangles (input : Array String) (start : Nat) : IO Nat := do
  let mut cursor := start
  for forward in [true, false] do
    let (e1,e2,v1,v2) := if forward then (0,2,1,2) else (2,0,2,1)
    let header := s!"cut C3 0 {e1} {e2} {v1} {v2}"
    let n := if forward then 9 else 17
    let z : Lit := ⟨n,true⟩
    let a : Lit := if forward then ⟨4,true⟩ else ⟨6,false⟩
    let c : Lit := if forward then ⟨6,false⟩ else ⟨4,true⟩
    let m := D2Chord.Mode.v1v2 forward
    let yes := meetBit m a a.neg c c.neg z
    let mid := meetBit .mid a a.neg c c.neg z
    let rows := [row 3 1 m false n yes [] (meetCNF m a c z),
      row 1 3 .mid false n mid [a,c] (meetCNF .mid a c z),
      row 3 1 m true (n+3) yes [] [], row 3 1 m true (n+4) yes [] []]
    for expected in header :: rows.map (String.intercalate " ") do
      unless input[cursor]? == some expected do
        throw (IO.userError s!"row {cursor+1}: expected {expected}")
      cursor := cursor + 1
  return cursor

def main (args : List String) : IO Unit := do
  let [path, chordPath] := args | throw (IO.userError "expected meets.txt and chords.txt")
  let input ← IO.FS.lines path
  let chords ← IO.FS.lines chordPath
  let cuts ← thetaCuts
  let i ← theta input 0 cuts (some chords)
  let j ← theta input i cuts none
  let endRow ← triangles input j
  unless endRow == input.size do throw (IO.userError "unexpected trailing rows")
  IO.println "C3 plus one disjoint edge: 8 calls, 4 hits, 2 XORs. Rejected 10 theta mutations."

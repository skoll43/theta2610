import KStarBatch
import KIds
import Std.Data.HashMap.Basic

/-!
Replay the actual star and arc queries for every cut, in their original order.
The trace supplies only the sizes of skipped K2 tails. Every comparison,
star and arc is reconstructed, including the ordered clauses and fresh IDs.
-/

open Db666 Db666.Theta2610Encoder Db666.KCompare
open Db666.KPortOrder (Signal collect flip inArc)
open Db666.D2ThetaRotation (incident)

private def render (l : Lit) : String :=
  (if l.pol then "" else "-") ++ toString l.var

private def token : Signal → String
  | .inl b => if b then "T" else "F"
  | .inr l => render l

private def dimacs (clause : Clause) : String :=
  String.intercalate " " (clause.map render ++ ["0"])

private abbrev Owner := Edge × Label × Label

private structure Scan where
  input : Array String
  row : Nat
  first : Nat := 1939
  offset : Nat := 15288
  cache : Std.HashMap (Label × Label) (Nat × Signal) := {}
  -- Unlike the per-cut cache, these maps span a complete orientation.
  gateIDs : Std.HashMap Owner Nat := {}
  gateKeys : Std.HashMap Nat Owner := {}
  starIDs : Std.HashMap Owner Nat := {}
  starRows : Array String := #[]
  calls : Nat := 0
  swaps : Nat := 0
  hits : Nat := 0
  gates : Nat := 0
  stars : Nat := 0
  arcs : Nat := 0
  clauses : Nat := 0

private abbrev Replay := StateT Scan (Except String)

private def fresh (owner : Owner) (id : Nat) : Replay Unit := do
  unless 1939 ≤ id ∧ id < 49771 do throw s!"comparison ID {id} outside K"
  let s ← get
  if s.gateIDs.contains owner || s.gateKeys.contains id then
    throw s!"duplicate comparison key or ID {id}"
  set {s with gateIDs := s.gateIDs.insert owner id, gateKeys := s.gateKeys.insert id owner}

private def expect (line : String) : Replay Unit := do
  let s ← get
  unless s.input[s.row]? == some line do throw s!"row {s.row+1}: expected {line}"
  set { s with row := s.row + 1 }

private def chunk (header : String) (cnf : CNF) (ids : Nat) : Replay Unit := do
  let s ← get
  expect s!"{header} {s.first} {s.offset} {cnf.length}"
  for clause in cnf do expect (dimacs clause)
  modify fun st => { st with
    first := st.first + ids, offset := st.offset + cnf.length, clauses := st.clauses + cnf.length }

private def query (mirror : Bool) (r : Edge) (p q : Label) : Replay Signal := do
  let s ← get
  let k := key p q
  let reverse := swapped p q
  unless k == (if reverse then (q,p) else (p,q)) do throw "inconsistent cache key"
  let hit := s.cache[k]?
  let (v, cnf) ← match hit with
    | some (first, saved) => do
      let v := if reverse then flip saved else saved
      unless v == (KCompare.prec mirror r p q first).1 do
        throw s!"row {s.row+1}: cached result changed"
      pure (v, [])
    | none => do
      let out := KCompare.prec mirror r p q s.first
      let saved := if reverse then flip out.1 else out.1
      set {s with cache := s.cache.insert k (s.first, saved)}
      pure out
  let gate := (!cnf.isEmpty).toNat
  let owner := (r,k)
  if gate == 1 then fresh owner s.first
  let st ← get
  match st.gateIDs[owner]?, v with
  | some id, .inr l =>
    unless l.var == id && l.pol == !reverse && st.gateKeys[id]? == some owner do
      throw s!"row {s.row+1}: wrong comparison ID or polarity"
  | some _, .inl _ => throw "constant for a comparison gate"
  | none, .inr l => unless l.var < 1939 do throw "unregistered comparison ID"
  | none, .inl _ => pure ()
  let fields := s!"prec {p.1} {p.2} {q.1} {q.2} {reverse.toNat} {hit.isSome.toNat}"
  chunk s!"{fields} {token v}" cnf gate
  modify fun st => { st with
    calls := st.calls + 1, swaps := st.swaps + reverse.toNat,
    hits := st.hits + hit.isSome.toNat, gates := st.gates + gate }
  return v

private def triple (mirror : Bool) (r : Edge) (p q x : Label) :
    Replay (Signal × Signal × Signal × String) := do
  let a ← query mirror r p q
  let b ← query mirror r q x
  let c ← query mirror r x p
  return (a, b, c, s!"{token a} {token b} {token c} {(collect a b c).1.toNat}")

-- Both poles have degree three, so one triple accounts for the whole
-- parity block at an exterior pole. The other vertices have no such block.
private def star (mirror : Bool) (r : Edge) (z : Fin 17) : Replay Unit := do
  let parity := fun (s : Scan) => k1 mirror r z (fun k => (s.cache[k]?.map Prod.fst).getD 0)
  if let [p, x, q] := legs mirror z then
    if KStar.offCut theta2610SimpleGraph r z then
      let (a, b, c, vals) ← triple mirror r p q x
      let cnf := parity (← get)
      unless cnf == KStar.triple a b c do throw s!"inconsistent star {r} {z}"
      chunk s!"star {z} {p.1} {x.1} {q.1} {vals}" cnf 0
      modify fun st => { st with stars := st.stars + 1 }
      return
  unless (parity (← get)).isEmpty do throw s!"unexpected star {r} {z}"

private def arc (mirror : Bool) (r : Edge) (x p q : Label) : Replay Unit := do
  let (a, b, c, vals) ← triple mirror r p q x
  let (result, cnf) := inArc (← get).first a b c
  let header := s!"arc {x.1} {x.2} {p.1} {p.2} {q.1} {q.2} {vals} {token result}"
  chunk header cnf ((collect a b c).2.length - 1)
  modify fun st => { st with arcs := st.arcs + 1 }

private def skipTail : Replay Unit := do
  let s ← get
  let some line := s.input[s.row]? | throw "missing K2 tail"
  let ["tail", ids, count] := line.splitOn " " | throw s!"expected tail on row {s.row+1}"
  let some n := ids.toNat? | throw "invalid K2 ID count"
  let some m := count.toNat? | throw "invalid K2 clause count"
  set { s with first := s.first + n, offset := s.offset + m, row := s.row + 1 }

private def pairs (z : Fin 17) : List (Label × Label) :=
  let es := incident z
  es.flatMap fun e => es.filterMap fun f => if e < f then some ((e,z),(f,z)) else none

private def cut (mirror : Bool) (r : Edge) : Replay Unit := do
  let s ← get
  set {s with cache := {}}
  expect s!"cut {mirror.toNat} {r} {tail r} {head r} {s.first} {s.offset}"
  for z in List.finRange 17 do star mirror r z
  -- Extract the actual DIMACS lines before the first K2 pair of this cut.
  -- These include comparator definitions in front of each parity block.
  let t ← get
  let rows := (t.input.extract (s.row + 1) t.row).filter fun line =>
    !line.startsWith "prec " && !line.startsWith "star "
  let keys := starKeys mirror r
  unless starBase r == s.first && s.first + keys.length == t.first do
    throw s!"wrong K1 allocation interval for cut {r}"
  let mut ids := t.starIDs
  for id in [s.first:t.first] do
    let some (e,k) := t.gateKeys[id]? | throw s!"missing K1 key for ID {id}"
    unless e == r && keys[id - s.first]? == some k && starID mirror r k == id do
      throw s!"wrong K1 assignment for ID {id}"
    ids := ids.insert (r,k) id
  set {t with starIDs := ids, starRows := t.starRows ++ rows}
  let vs := (List.finRange 17).filter (KStar.offCut theta2610SimpleGraph r)
  for z in vs do
    for w in vs do
      if z < w then
        for (p,q) in pairs z do
          for (x,y) in pairs w do
            arc mirror r x p q
            arc mirror r y p q
            skipTail
  let st ← get
  expect s!"end {st.first} {st.offset}"

-- Rerun the real checker with one altered token in each copy of the
-- first cut. Include a hit, a reversed call, a gate, a parity and an arc.
private def negatives (input : Array String) : IO Unit := do
  let changes := [(1,1,"2"), (1,8,"1940"), (2,7,"-1939"), (3,0,"5"), (5,2,"187"),
                  (9,5,"0"), (9,7,"-14"), (10,3,"7"), (10,8,"0"), (11,0,"5"),
                  (15,6,"0"), (16,7,"F"), (18,11,"-5"), (29,0,"-5"), (37,1,"12")]
  for (i,j,replacement) in changes do
    let words := input[i]!.splitOn " "
    if words[j]! == replacement then throw (IO.userError "ineffective mutation")
    let line := String.intercalate " " (words.set j replacement)
    let bad := input.set! i line
    if ((cut false 0).run {input := bad, row := 0}).isOk then
      throw (IO.userError s!"accepted mutation at row {i+1}, column {j+1}")
  let first : Owner := (0, (7,1), (17,1))
  let other : Owner := (2, (7,1), (17,1))
  for (owner,id) in [(other,1938), (other,49771), (other,1939), (first,1940)] do
    let check := fresh first 1939 *> fresh owner id
    if (check.run {input := #[], row := 0}).isOk then
      throw (IO.userError s!"accepted bad comparison allocation {id}")
  IO.println s!"Rejected {changes.length} trace mutations and 4 invalid comparison allocations."

def main (args : List String) : IO Unit := do
  let [path] := args | throw (IO.userError "expected a trace from check_k_ports.py")
  let input ← IO.FS.lines path
  let mut cursor := 0
  let mut original := #[]
  let mut assigned : Std.HashMap Owner Nat := {}
  for mirror in [false,true] do
    let scan : Replay Unit := do
      for r in List.finRange 18 do cut mirror r
    match scan.run {input, row := cursor} with
    | .error msg => throw (IO.userError msg)
    | .ok (_, s) =>
      unless s.first == 49771 && s.offset == 249455 && s.calls == 16758 && s.swaps == 6753 &&
          s.hits == 8034 && s.gates == 7211 && s.gateIDs.size == 7211 && s.gateKeys.size == 7211 &&
          s.stars == 30 && s.arcs == 5556 &&
          s.clauses == 82885 do throw (IO.userError "unexpected K coverage")
      cursor := s.row
      let batch := starBatch mirror (starID mirror)
      unless s.starIDs.size == 78 && s.starRows.size == 579 &&
          s.starRows == (batch.map dimacs).toArray do
        throw (IO.userError s!"mirror={mirror}: K1 projection differs from starBatch")
      IO.println s!"mirror={mirror}: 18 cuts, {s.calls} prec requests, {s.swaps} reversals, {s.hits} hits."
      IO.println s!"{s.gateKeys.size} distinct comparison IDs in [1939,49771), one per cut and canonical key."
      IO.println s!"{s.stars} K1 stars, {s.arcs} in_arc calls. Matched {s.clauses} clauses including prec."
      IO.println s!"Matched starBatch with {s.starIDs.size} K1 gate IDs and {batch.length} clauses."
      if !mirror then
        original := s.starRows
        assigned := s.starIDs
      else
        let mut changed := 0
        for (k,id) in s.starIDs do
          let some old := assigned[k]? | throw (IO.userError "unexpected reflected K1 key")
          if old != id then changed := changed + 1
        let mut diff := 0
        for a in original, b in s.starRows do
          if a != b then diff := diff + 1
        unless changed == 48 && diff == 399 do throw (IO.userError "unexpected K1 reflection")
        IO.println s!"Reflection changed {changed} ID assignments and {diff} ordered K1 clauses."
  unless cursor == input.size do throw (IO.userError "unexpected trailing rows")
  negatives input

import D2SecondPairs
import D2FirstPairs
import D2SecondLeg

/-!
Supply the second-arm trace, then the first-arm and membership traces.
Only the archived pair loop combines the three families. Check the
optional leg pass separately, then a reflected rotation with the cut
edges exchanged. Synthetic hits stay outside the archived blocks.
-/

open Db666 Db666.D2Geometry Db666.D2Incidence Db666.Theta2610Encoder
open Db666.D2ThetaRotation (incident)

private abbrev ThetaCut := Cut theta2610SimpleGraph

private def render (l : Lit) : String :=
  (if l.pol then "" else "-") ++ toString l.var

private def field (l : Option Lit) : String := (l.map render).getD "-"

private def token : KSignedSum.Bit → String
  | .const b => if b then "T" else "F"
  | .lit l => render l

private def thetaCuts (mirror : Bool) : IO (List ThetaCut) := do
  let edge : Edge → Fin 17 × Fin 17 := theta2610SimpleGraph.endpoints
  let mut cuts := []
  for u in List.finRange 17 do
    for e in incident u do
      for f in incident u do
        if e < f then
          let (e,f) := if mirror then (f,e) else (e,f)
          let x := if (edge e).1 == u then (edge e).2 else (edge e).1
          let y := if (edge f).1 == u then (edge f).2 else (edge f).1
          if h : e ≠ f ∧ (edge e = (u,x) ∨ edge e = (x,u)) ∧
              (edge f = (u,y) ∨ edge f = (y,u)) then
            cuts := (⟨e,f,u,x,y,h.1,h.2.1,h.2.2⟩ : ThetaCut) :: cuts
          else throw (IO.userError s!"invalid theta cut {u} {e} {f}")
  return cuts.reverse

private structure Entry where
  kind : String
  p : SecondCall
  vertex : Option (Fin 17) := none
  guard : Clause := []

-- Compute the second bank of each chord once, then query in the order
-- of the Python pair loop and the exterior vertex/incident edge loop.
private def entries (cut : ThetaCut) (first : Nat) (legs : Bool) : List Entry := Id.run do
  let qs := ChordInput.forCut cut
  let banks := (ChordInput.alloc qs first).map fun (q,n) => (q.f, (q.bits n).t2)
  let mut rows : List Entry := []
  for (f,a) in banks do
    for (g,b) in banks do
      if f < g then rows := {kind := "pair", p := ⟨f,a,g,b⟩} :: rows
  if legs then
    let queries := (List.finRange 17).flatMap fun z =>
      qs.filterMap fun q => SecondLeg.ofVertex q z
    for (f,a) in banks do
      for leg in queries do
        let p : SecondCall := ⟨f, a, leg.q.f, some leg.bank⟩
        rows := ⟨"leg", p, some leg.z, leg.guard⟩ :: rows
  let ordered := rows.reverse
  match ordered.find? (fun r => r.p.gated) with
  | none => return ordered
  | some r => return ordered ++ [{r with kind := "repeat"}]

private def verify (mirror : Bool) (cut : ThetaCut) (cache : SecondCache) (lower : Nat)
    (r : Entry) (fields : List String) : Except String (Nat × SecondStep) := do
  let some n := fields[11]?.bind String.toNat? | throw "missing next ID"
  unless lower ≤ n do throw s!"variable {n} precedes next free ID {lower}"
  let p := r.p
  let old := cache p
  let hit := old.isSome
  let fresh := p.gated && !hit
  let step := SecondCache.step cache cut (secondIndex mirror cut) p n
  unless hit == (r.kind == "repeat") && step.effective == old.getD n &&
      step.next == n + fresh.toNat && step.cnf.length == 6 * fresh.toNat do
    throw "inconsistent cache or allocation"
  unless r.guard.length ≤ 1 do throw "expected at most one guard literal"
  let expected := ["arc", r.kind, toString p.f.val, toString p.g.val,
    (r.vertex.map (fun v => toString v.val)).getD "-", field r.guard.head?,
    if p.a.isSome then "e2" else "v2", field p.a, if p.b.isSome then "e2" else "v2",
    field p.b, toString hit.toNat, toString n, token step.out, if fresh then render (p.ord cut) else "-"]
    ++ step.cnf.flatten.map render
  unless fields == expected do throw s!"expected {String.intercalate " " expected}"
  return (n, step)

private def controls (cut : ThetaCut) (cache : SecondCache) (lower : Nat)
    (r : Entry) (fields : List String) (bad : List (Nat × String)) : IO Unit := do
  for (index,value) in bad do
    if (verify false cut cache lower r (fields.set index value)).isOk then
      throw (IO.userError s!"accepted mutation in {r.kind} field {index}")

-- Previous trace inputs concern the same ordered pairs, in lockstep
-- with this one. The encoder reserves the first-arm gate immediately
-- before the second, then makes both meet queries on independent pairs.
private def readBase (one meets : Array String) (arcRow meetRow : Nat)
    (cut : ThetaCut) (first stop : Nat) (calls : SecondCache.Calls) : IO FirstBlock := do
  let header := s!"cut archived {cut.u} {cut.e1} {cut.e2} {cut.v1} {cut.v2}"
  unless one[arcRow]? == some s!"{header} {first}" && meets[meetRow]? == some header do
    throw (IO.userError s!"inconsistent headers for {header}")
  let mut i := arcRow + 1
  let mut j := meetRow + 1
  let mut lower := first + ChordInput.usage (ChordInput.forCut cut)
  let mut queries : MeetCache.Calls := []
  let mut history : FirstCache.Calls := []
  let base : FirstBlock := ⟨⟨cut,first,[]⟩,[]⟩
  let pairs := base.pairs
  unless pairs.length == calls.length do throw (IO.userError "different pair counts")
  for p in pairs, (r,n) in calls do
    let xs := (one[i]?.getD "").splitOn " "
    let some k := xs[11]?.bind String.toNat?
      | throw (IO.userError s!"arc1 row {i+1}: missing ID")
    unless lower ≤ k && k + p.gated.toNat == n && p.f == r.f && p.g == r.g do
      throw (IO.userError s!"arc1 row {i+1}: overlapping IDs or mismatched edge pair")
    let expected := ["arc","pair",toString p.f.val,toString p.g.val,"-","-",
      if p.a.isSome then "e1" else "v1", field p.a, if p.b.isSome then "e1" else "v1",
      field p.b,"0",toString k,token (p.bit cut (firstIndex false cut) k),
      if p.gated then render (p.ord cut) else "-"]
    unless xs.take 14 == expected && xs.length == 14 + 22 * p.gated.toNat do
      throw (IO.userError s!"arc1 row {i+1}: expected {expected}")
    history := (p,k) :: history
    lower := n + r.gated.toNat
    i := i + 1
    if theta2610SimpleGraph.mustCross r.f r.g then
      for (g,f) in [(r.g,r.f), (r.f,r.g)] do
        let some q := MeetInput.ofEdges cut g f
          | throw (IO.userError s!"invalid meet key {g} {f}")
        let ys := (meets[j]?.getD "").splitOn " "
        let (mode,a,b) := match q.q.mode with
          | .v1v2 _ => ("v1v2", "-", "-")
          | .v1Tail => ("v1_tail", render q.d, "-")
          | .v1Head => ("v1_head", render q.c, "-")
          | .v2Tail => ("v2_tail", render q.b, "-")
          | .v2Head => ("v2_head", render q.a, "-")
          | .mid => ("mid", render q.a, render q.c)
        let expected := ["meet", toString g.val, toString f.val, mode, "0",
          toString lower, token (q.bit lower), a, b]
        unless ys.take 9 == expected && ys.length == (if q.q.mode = .mid then 21 else 9) do
          throw (IO.userError s!"meet row {j+1}: expected {expected}")
        queries := (q,lower) :: queries
        lower := q.next lower
        j := j + 1
  let last := (one[i]?.getD "").splitOn " "
  unless lower ≤ stop && last[1]? == some "repeat" && last[11]? == some (toString stop) do
    throw (IO.userError s!"inconsistent end of cut at {header}")
  return ⟨⟨cut, first, queries.reverse⟩,history.reverse⟩

private def bodies (input : Array String) (start count width : Nat) : List String :=
  (input.extract (start+1) (start+1+count)).toList.flatMap fun line =>
    (line.splitOn " ").drop width

-- SecondBlock groups clauses by family. Compare each family's trace in
-- source order after the field prefix checked separately by CheckD2Meets.
private def checkBlocks (blocks : List SecondBlock) (two one meets : Array String) : IO Unit := do
  let mut arcRow := 0
  let mut meetRow := 0
  let mut total := 0
  let mut secondCount := 0
  let mut pairs := 0
  for b in blocks do
    let base := b.base.base
    unless b.base.fullPairs && b.fullPairs && b.base.pairKeys == b.pairKeys do
      throw (IO.userError s!"mismatched or repeated chord pairs at ID {base.first}")
    let meetLits := bodies meets meetRow base.calls.length 9
    let firstLits := bodies one arcRow b.base.calls.length 14
    let secondLits := bodies two arcRow b.calls.length 14
    let whole := b.cnf false
    let afterChords := whole.drop (4 * ChordInput.usage base.inputs)
    let second := 6 * b.calls.countP (fun x => x.1.gated)
    unless afterChords.flatten.map render == meetLits ++ firstLits ++ secondLits &&
        afterChords.length == meetLits.length / 3 + 6 * (firstLits.length / 22) + second do
      throw (IO.userError s!"clause mismatch in SecondBlock at ID {base.first}")
    pairs := pairs + b.calls.length
    total := total + whole.length
    secondCount := secondCount + second
    arcRow := arcRow + 2 + b.calls.length  -- header and synthetic repeat
    meetRow := meetRow + 1 + base.calls.length
  unless blocks.length == 21 && pairs == 2430 && meetRow == 4173 && total == 41252 &&
      secondCount == 12474 do
    throw (IO.userError s!"unexpected totals: {blocks.length}, {pairs}, {meetRow}, {total}, {secondCount}")
  unless SecondBlock.check false blocks do throw (IO.userError "invalid SecondBlock layout")
  IO.println s!"SecondBlock.check passed for {blocks.length} blocks, {total} clauses, {secondCount} second-arm clauses."
  IO.println s!"Both fullPairs checks confirmed the same {pairs} pairs, in order and without duplicates."

private def replay (input : Array String) (start : Nat) (label : String)
    (aux : Option (Array String × Array String)) : IO Nat := do
  let legs := label == "legs"
  let mirror := label == "reverse"
  let cuts ← thetaCuts mirror
  let mut cursor := start
  let mut lower := 49771  -- first fresh variable after the order and K prefix
  let mut gates := 0
  let mut repeats := 0
  let mut guarded := 0
  let mut guardedGates := 0
  let mut same := 0
  let mut blocks : List SecondBlock := []
  let mut meetRow := 0
  for cut in cuts do
    let header := s!"cut {label} {cut.u} {cut.e1} {cut.e2} {cut.v1} {cut.v2} {lower}"
    unless input[cursor]? == some header do
      throw (IO.userError s!"row {cursor+1}: expected {header}")
    let arcRow := cursor
    cursor := cursor + 1
    let first := lower
    lower := first + ChordInput.usage (ChordInput.forCut cut)
    let mut cache := SecondCache.empty
    let mut history : SecondCache.Calls := []
    for r in entries cut first legs do
      let fields := (input[cursor]?.getD "").splitOn " "
      match verify mirror cut cache lower r fields with
      | .error msg => throw (IO.userError s!"row {cursor+1}: {msg}")
      | .ok (n,step) =>
        if aux.isSome && r.kind == "pair" then history := (r.p,n) :: history
        let fresh := !step.cnf.isEmpty
        if aux.isSome && gates == 0 && fresh then
          controls cut cache lower r fields [(2,fields[3]!), (6,"v2"), (7,"-"), (9,"-"),
            (10,"1"), (11,toString (lower-1)), (12,"F"), (13,render (r.p.ord cut).neg),
            (14,fields[9]!)]
        if aux.isSome && r.kind == "repeat" && repeats == 0 then
          controls cut cache lower r fields [(10,"0"), (12,fields[11]!)]
        if legs && !r.guard.isEmpty && guarded == 0 then
          controls cut cache lower r fields [(4,"-"), (5,"-")]
        if legs && r.p.f == r.p.g && same == 0 then
          controls cut cache lower r fields [(12,fields[7]!)]
        gates := gates + fresh.toNat
        repeats := repeats + (r.kind == "repeat").toNat
        guarded := guarded + (!r.guard.isEmpty).toNat
        guardedGates := guardedGates + (!r.guard.isEmpty && fresh).toNat
        same := same + (r.p.f == r.p.g).toNat
        lower := step.next
        cache := step.cache
      cursor := cursor + 1
    if let some (one,meets) := aux then
      let calls := history.reverse
      let base ← readBase one meets arcRow meetRow cut first lower calls
      meetRow := meetRow + 1 + base.base.calls.length
      blocks := ⟨base,calls⟩ :: blocks
  let calls := cursor - start - cuts.length - repeats
  let expected := if legs then (11676,10069,8868,7664,588) else (2430,2079,0,0,0)
  unless cuts.length == 21 && repeats == 21 && (calls,gates,guarded,guardedGates,same) == expected do
    throw (IO.userError s!"unexpected {label} coverage {(calls,gates,guarded,guardedGates,same)}")
  IO.println s!"{label}: {calls} calls, {same} same-edge, {gates} gates, {6*gates} clauses, {repeats} extra hits."
  if let some (one,meets) := aux then checkBlocks blocks.reverse input one meets
  return cursor

def main (args : List String) : IO Unit := do
  let [path, onePath, meetPath] := args | throw (IO.userError "expected arc2.txt, arc1.txt and meets.txt")
  let input ← IO.FS.lines path
  let one ← IO.FS.lines onePath
  let meets ← IO.FS.lines meetPath
  let cursor ← replay input 0 "archived" (some (one,meets))
  let nextRow ← replay input cursor "legs" none
  let stop ← replay input nextRow "reverse" none
  unless stop == input.size do throw (IO.userError "unexpected trailing rows")
  IO.println "Matched 8868 guarded queries with 7664 unconditional definitions. Rejected 14 mutations."

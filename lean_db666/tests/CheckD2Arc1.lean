import D2FirstPairs
import D2FirstLeg

/-!
Supply the traces from check_d2_arc1.py and check_d2_meets.py, in that
order. Only the archived pass combines both traces into FirstBlocks.
The second pass adds chord-leg equations. After each cut, the extractor
reuses the first cached key in a synthetic call excluded from the blocks.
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

private structure Entry where
  kind : String
  p : FirstCall
  vertex : Option (Fin 17) := none
  guard : Clause := []

-- Compute the first bank of each chord once, then query in the order
-- of the Python pair loop and the exterior vertex/incident edge loop.
private def entries (cut : ThetaCut) (first : Nat) (legs : Bool) : List Entry := Id.run do
  let qs := ChordInput.forCut cut
  let banks := (ChordInput.alloc qs first).map fun (q,n) => (q.f, (q.bits n).t1)
  let mut rows : List Entry := []
  for (f,a) in banks do
    for (g,b) in banks do
      if f < g then rows := {kind := "pair", p := ⟨f,a,g,b⟩} :: rows
  if legs then
    let queries := (List.finRange 17).flatMap fun z =>
      qs.filterMap fun q => FirstLeg.ofVertex q z
    for (f,a) in banks do
      for leg in queries do
        let p : FirstCall := ⟨f, a, leg.q.f, some leg.bank⟩
        rows := ⟨"leg", p, some leg.z, leg.guard⟩ :: rows
  let ordered := rows.reverse
  match ordered.find? (fun r => r.p.gated) with
  | none => return ordered
  | some r => return ordered ++ [{r with kind := "repeat"}]

private def verify (cut : ThetaCut) (cache : FirstCache) (lower : Nat)
    (r : Entry) (fields : List String) : Except String (Nat × FirstStep) := do
  let some n := fields[11]?.bind String.toNat? | throw "missing next ID"
  unless lower ≤ n do throw s!"variable {n} precedes next free ID {lower}"
  let p := r.p
  let old := cache p
  let hit := old.isSome
  let fresh := p.gated && !hit
  let step := FirstCache.step cache cut (firstIndex false cut) p n
  unless hit == (r.kind == "repeat") && step.effective == old.getD n &&
      step.next == n + fresh.toNat && step.cnf.length == 6 * fresh.toNat do
    throw "inconsistent cache or allocation"
  unless r.guard.length ≤ 1 do throw "expected at most one guard literal"
  let expected := ["arc", r.kind, toString p.f.val, toString p.g.val,
    (r.vertex.map (fun v => toString v.val)).getD "-", field r.guard.head?,
    if p.a.isSome then "e1" else "v1", field p.a, if p.b.isSome then "e1" else "v1",
    field p.b, toString hit.toNat, toString n, token step.out, if fresh then render (p.ord cut) else "-"]
    ++ step.cnf.flatten.map render
  unless fields == expected do throw s!"expected {String.intercalate " " expected}"
  return (n, step)

private def controls (cut : ThetaCut) (cache : FirstCache) (lower : Nat)
    (r : Entry) (fields : List String) (bad : List (Nat × String)) : IO Unit := do
  for (index,value) in bad do
    if (verify cut cache lower r (fields.set index value)).isOk then
      throw (IO.userError s!"accepted mutation in {r.kind} field {index}")

-- The archived pair loop makes both directed queries after the first-arm
-- test, but only on independent edges. The next pair starts after both.
private def readBase (meets : Array String) (start : Nat) (cut : ThetaCut) (first stop : Nat)
    (calls : FirstCache.Calls) : IO MeetBlock := do
  let header := s!"cut archived {cut.u} {cut.e1} {cut.e2} {cut.v1} {cut.v2}"
  unless meets[start]? == some header do
    throw (IO.userError s!"meet row {start+1}: expected {header}")
  let mut cursor := start + 1
  let mut lower := first + ChordInput.usage (ChordInput.forCut cut)
  let mut history : MeetCache.Calls := []
  for (r,n) in calls do
    unless lower ≤ n do throw (IO.userError s!"overlapping allocations at first-arm ID {n}")
    lower := n + r.gated.toNat
    if theta2610SimpleGraph.mustCross r.f r.g then
      for (g,f) in [(r.g,r.f), (r.f,r.g)] do
        let some p := MeetInput.ofEdges cut g f
          | throw (IO.userError s!"invalid meet key {g} {f}")
        let fields := (meets[cursor]?.getD "").splitOn " "
        let some m := fields[5]?.bind String.toNat?
          | throw (IO.userError s!"meet row {cursor+1}: missing ID")
        let (mode,a,b) := match p.q.mode with
          | .v1v2 _ => ("v1v2", "-", "-")
          | .v1Tail => ("v1_tail", render p.d, "-")
          | .v1Head => ("v1_head", render p.c, "-")
          | .v2Tail => ("v2_tail", render p.b, "-")
          | .v2Head => ("v2_head", render p.a, "-")
          | .mid => ("mid", render p.a, render p.c)
        let expected := ["meet", toString g.val, toString f.val, mode, "0",
          toString m, token (p.bit m), a, b]
        unless lower ≤ m && fields.take 9 == expected &&
            fields.length == (if p.q.mode = .mid then 21 else 9) do
          throw (IO.userError s!"meet row {cursor+1}: expected {expected} with ID ≥ {lower}")
        history := (p,m) :: history
        lower := p.next m
        cursor := cursor + 1
  unless lower ≤ stop do throw (IO.userError s!"meet query extends beyond {header}")
  return ⟨cut, first, history.reverse⟩

-- FirstBlock groups the chord, meet and first-arm clauses by family.
-- CheckD2Meets compares the chord prefix with the separate field trace.
-- Compare both remaining families here in their original internal order.
private def checkBlocks (blocks : List FirstBlock) (arcs meets : Array String) : IO Unit := do
  let mut arcRow := 0
  let mut meetRow := 0
  let mut total := 0
  let mut arcCount := 0
  let mut pairs := 0
  for b in blocks do
    unless b.fullPairs do
      throw (IO.userError s!"incomplete or repeated chord pairs at ID {b.base.first}")
    pairs := pairs + b.calls.length
    let arcEnd := arcRow + 1 + b.calls.length
    let meetEnd := meetRow + 1 + b.base.calls.length
    let arcLits := (arcs.extract (arcRow+1) arcEnd).toList.flatMap fun line =>
      (line.splitOn " ").drop 14
    let meetLits := (meets.extract (meetRow+1) meetEnd).toList.flatMap fun line =>
      (line.splitOn " ").drop 9
    let whole := b.cnf false
    let afterChords := whole.drop (4 * ChordInput.usage b.base.inputs)
    let firstArm := 6 * b.calls.countP (fun x => x.1.gated)
    unless afterChords.flatten.map render == meetLits ++ arcLits &&
        afterChords.length == meetLits.length / 3 + firstArm do
      throw (IO.userError s!"clause mismatch in FirstBlock starting at ID {b.base.first}")
    total := total + whole.length
    arcCount := arcCount + firstArm
    arcRow := arcEnd + 1  -- omit synthetic repeat
    meetRow := meetEnd
  unless blocks.length == 21 && pairs == 2430 && meetRow == 4173 && total == 28778 && arcCount == 12474 do
    throw (IO.userError s!"unexpected block totals: {blocks.length}, {pairs}, {meetRow}, {total}, {arcCount}")
  unless FirstBlock.check false blocks do throw (IO.userError "invalid FirstBlock layout")
  IO.println s!"FirstBlock.check passed for {blocks.length} blocks, {total} clauses, {arcCount} first-arm clauses."
  IO.println s!"FirstBlock.fullPairs confirmed complete coverage of {pairs} chord pairs without duplicates."

private def replay (input : Array String) (start : Nat) (cuts : List ThetaCut)
    (archived : Option (Array String)) : IO Nat := do
  let legs := archived.isNone
  let label := if legs then "legs" else "archived"
  let mut cursor := start
  let mut lower := 49771  -- first fresh variable after the order and K prefix
  let mut gates := 0
  let mut repeats := 0
  let mut guarded := 0
  let mut guardedGates := 0
  let mut same := 0
  let mut blocks : List FirstBlock := []
  let mut meetRow := 0
  for cut in cuts do
    let header := s!"cut {label} {cut.u} {cut.e1} {cut.e2} {cut.v1} {cut.v2} {lower}"
    unless input[cursor]? == some header do
      throw (IO.userError s!"row {cursor+1}: expected {header}")
    cursor := cursor + 1
    let first := lower
    lower := first + ChordInput.usage (ChordInput.forCut cut)
    let mut cache := FirstCache.empty
    let mut history : FirstCache.Calls := []
    for r in entries cut first legs do
      let fields := (input[cursor]?.getD "").splitOn " "
      match verify cut cache lower r fields with
      | .error msg => throw (IO.userError s!"row {cursor+1}: {msg}")
      | .ok (n,step) =>
        if !legs && r.kind == "pair" then history := (r.p,n) :: history
        let fresh := !step.cnf.isEmpty
        if !legs && gates == 0 && fresh then
          controls cut cache lower r fields [(2,fields[3]!), (6,"v1"), (7,"-"), (9,"-"),
            (10,"1"), (11,toString (lower-1)), (12,"F"), (13,"-"), (14,fields[7]!)]
        if !legs && r.kind == "repeat" && repeats == 0 then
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
    if let some meets := archived then
      let calls := history.reverse
      let base ← readBase meets meetRow cut first lower calls
      meetRow := meetRow + 1 + base.calls.length
      blocks := ⟨base,calls⟩ :: blocks
  let calls := cursor - start - cuts.length - repeats
  let expected := if legs then (11676,10069,8868,7664,588) else (2430,2079,0,0,0)
  unless cuts.length == 21 && repeats == 21 && (calls,gates,guarded,guardedGates,same) == expected do
    throw (IO.userError s!"unexpected {label} coverage {(calls,gates,guarded,guardedGates,same)}")
  IO.println s!"{label}: {calls} calls, {same} same-edge, {gates} gates, {6*gates} clauses, {repeats} extra hits."
  if let some meets := archived then checkBlocks blocks.reverse input meets
  return cursor

def main (args : List String) : IO Unit := do
  let [path, meetPath] := args | throw (IO.userError "expected arc1.txt and meets.txt")
  let input ← IO.FS.lines path
  let meets ← IO.FS.lines meetPath
  let cuts ← thetaCuts
  let cursor ← replay input 0 cuts (some meets)
  let stop ← replay input cursor cuts none
  unless stop == input.size do throw (IO.userError "unexpected trailing rows")
  IO.println "Matched 8868 guarded queries with 7664 unconditional definitions. Rejected 14 mutations."

import D2ChordEncoding

/-!
Compare the very definitions in ChordTable.read_iff against the encoder.
Use each cut's actual first variable. Other gates separate successive
cuts in the archived prefix. Run after CheckD2Fields, which checks the
ordered headers, the hub legs and the C3 controls independently.
-/
open Db666 Db666.D2Geometry Db666.D2Incidence Db666.D2Geometry.ChordInput

private def readFin (n : Nat) (s : String) : IO (Fin n) := do
  let some k := s.toNat? | throw (IO.userError s!"bad index {s}")
  if h : k < n then return ⟨k,h⟩
  else throw (IO.userError s!"index {k} out of range")

private def readCut (row : String) : IO (Cut theta2610SimpleGraph × Nat) := do
  let ["cut", "theta", _, u, e, f, x, y, z] := row.splitOn " "
    | throw (IO.userError s!"bad cut {row}")
  let u ← readFin 17 u
  let x ← readFin 17 x
  let y ← readFin 17 y
  let e ← readFin 18 e
  let f ← readFin 18 f
  let some first := z.toNat? | throw (IO.userError s!"bad ID {z}")
  let edge : Fin 18 → Fin 17 × Fin 17 := theta2610SimpleGraph.endpoints
  if h : e ≠ f ∧ (edge e = (u,x) ∨ edge e = (x,u)) ∧
      (edge f = (u,y) ∨ edge f = (y,u)) ∧ 1939 ≤ first then
    return (⟨e,f,u,x,y,h.1,h.2.1,h.2.2.1⟩,first)
  else throw (IO.userError s!"invalid cut {row}")

private def token (l : Lit) : String :=
  (if l.pol then "" else "-") ++ toString l.var

private def field (b : Option Lit) : String := (b.map token).getD "-"

private def direction : KSignedSum.Bit → String
  | .lit l => token l
  | .const b => if b then "T" else "F"

private def modeName : D2Chord.Mode → String
  | .v1v2 _ => "v1v2"
  | .v1Tail => "v1_tail"
  | .v1Head => "v1_head"
  | .v2Head => "v2_head"
  | .v2Tail => "v2_tail"
  | .mid => "mid"

private def renderRow (q : ChordInput) (n : Nat) : String :=
  let b := q.bits n
  let introFields := ["chord", toString q.f.val, modeName q.mode,
    if b.t1.isSome then "e1" else "v1", if b.t2.isSome then "e2" else "v2",
    field b.t1, field b.t2, direction b.delta, if b.t1.isSome then token q.s₁ else "-",
    if b.t2.isSome then token q.s₂ else "-", if q.mode = .mid then token q.ord else "-"]
  let cnf := q.cnf n
  let extra := if q.mode = .mid then
      [token q.ord,token q.s₁,toString n] ++ ((cnf.take 4).flatten.map token) ++
      [token q.ord,token q.s₂,toString (n+1)] ++ ((cnf.drop 4).flatten.map token)
    else []
  String.intercalate " " (introFields ++ extra)

def main (args : List String) : IO Unit := do
  let [path] := args | throw (IO.userError "expected the trace of check_d2_fields.py")
  let input ← IO.FS.lines path
  let mut chords := 0
  let mut vars := 0
  let mut clauses := 0
  for i in [:84] do
    let header := input[17*i]?.getD ""
    let (c,first) ← readCut header
    let qs := forCut c
    let rows := (input.extract (17*i+1) (17*i+17)).toList.filter (·.startsWith "chord ")
    let allocated := alloc qs first
    unless allocated.map (fun x => renderRow x.1 x.2) == rows do
      throw (IO.userError s!"literal mismatch in {header}")
    let actual := rows.flatMap fun row =>
      let gates := (row.splitOn " ").drop 11
      ((gates.drop 3).take 12) ++ gates.drop 18
    let batch := batchCNF qs first
    unless batch.flatten.map token == actual do
      throw (IO.userError s!"clause mismatch in {header}")
    chords := chords + qs.length
    vars := vars + usage qs
    clauses := clauses + batch.length
    if i == 20 then
      unless chords == 330 && vars == 564 && clauses == 2256 do
        throw (IO.userError "archived totals differ")
      IO.println s!"Archived 21 cuts: {chords} chords, {vars} new IDs, {clauses} clauses."
  unless chords == 1320 && vars == 2256 && clauses == 9024 do
    throw (IO.userError "orientation totals differ")
  IO.println s!"All 84 theta cuts: {chords} chords, {vars} new IDs, {clauses} clauses."
